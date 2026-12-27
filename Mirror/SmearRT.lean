module

public import Mirror.GaussianRay
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Analytic imaginary-time shift of the Gaussian-filtered insertion as an absolutely convergent integral of unitary real-time translates. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped ComplexConjugate
open MeasureTheory
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {H : Sq I} {A B : CM I} {s : ℝ}

variable (h : H.IsSymm)
def readMode (i j : I) : CM I →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun B => spectrum h B i j
    map_add' := by intro B C; simp [spectrum,Matrix.mul_add,Matrix.add_mul]
    map_smul' := by intro b B; simp [spectrum] }

theorem shift_diag (u : ℝ) (X : Sq I) (i j : I) :
    fourier h (evolve H u X) i j =
      Real.exp (u*(level h j-level h i)) * fourier h X i j := by
  rw [evolve,fourier_mul,fourier_mul,fourier_heat,fourier_heat,mul_diagonal,diagonal_mul,
    mul_right_comm,← Real.exp_add]
  congr 2
  ring

def swept (H : Sq I) (a u : ℝ) (X : Sq I) (s : ℝ) :=
  ray (u/(2*a)) s • tau H (2*a*s) (liftR X)

include h in
theorem swept_norm [Nonempty I] (a u : ℝ) (X : Sq I) (s : ℝ) :
    ‖swept H a u X s‖ = Real.exp ((u/(2*a))^2) * bell s * ‖X‖ := by
  rw [swept,norm_smul,ray_norm,tau_norm h,lift_exact]

include h in
theorem swept_int [Nonempty I] (a u : ℝ) (X : Sq I) : Integrable (swept H a u X) := by
  have hc : Continuous (swept H a u X) :=
    (ray_cont _).smul ((tau_cont H (liftR X)).comp (continuous_const.mul continuous_id))
  exact ((bell_int.const_mul (Real.exp ((u/(2*a))^2))).mul_const ‖X‖).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun s => (swept_norm h a u X s).le)

theorem gaussian_shift [Nonempty I] {a : ℝ} (ha : 0 < a) (u : ℝ) (X : Sq I) :
    liftR (evolve H u (smooth h a X)) = ∫ s, swept H a u X s := by
  apply spec_inj h
  ext i j
  change _ = readMode h i j _
  rw [← ContinuousLinearMap.integral_comp_comm _ (swept_int h a u X),spec_real,liftR_apply,
    shift_diag,smooth_diag]
  have ht (s : ℝ) : readMode h i j (swept H a u X s) =
      ray (u/(2*a)) s * Complex.exp (↑((2*a*s)*(-(level h j-level h i)))*Complex.I) *
        (fourier h X i j:ℂ) := by
    rw [swept,map_smul,smul_eq_mul,neg_sub,mul_assoc (ray _ _)]
    congr 1
    exact spec_tau h (2*a*s) X i j
  simp only [ht]
  rw [integral_mul_const,ray_eval _ _ _ ha]
  simp only [Complex.ofReal_mul,mul_assoc]

end HHM.RT
