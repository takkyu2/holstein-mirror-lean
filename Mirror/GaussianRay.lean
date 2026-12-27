module

public import Mirror.GaussianBound
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Scalar kernel for the Gaussian multiplier with a signed imaginary-time shift. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped ComplexConjugate
open MeasureTheory Real
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {H : Sq I} {A B : CM I} {s : ℝ}

def bell (s : ℝ) := (√π)⁻¹ * Real.exp (-s^2)
def ray (c s : ℝ) : ℂ :=
  (↑(√π):ℂ)⁻¹ * Complex.exp (-1 * ((s:ℂ) + ↑(-c) * Complex.I)^2)

theorem bell_nonneg (s : ℝ) : 0 ≤ bell s := by unfold bell; positivity

theorem bell_int : Integrable bell := by
  simpa only [bell,neg_one_mul] using!
    (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)).const_mul (√π)⁻¹

theorem bell_one : (∫ s, bell s) = 1 := by
  unfold bell
  rw [integral_const_mul,show (∫ s : ℝ, Real.exp (-s^2)) = √π by
    simpa only [neg_one_mul,div_one] using integral_gaussian 1,inv_mul_cancel₀ (by positivity)]

theorem ray_cont (c : ℝ) : Continuous (ray c) := by unfold ray; fun_prop

theorem ray_norm (c s : ℝ) : ‖ray c s‖ = Real.exp (c^2) * bell s := by
  rw [ray,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ √π),
    GaussianFourier.norm_cexp_neg_mul_sq_add_mul_I,bell,mul_left_comm,← Real.exp_add]
  simp; ring_nf; simp

theorem ray_one (c : ℝ) : (∫ s, ray c s) = 1 := by
  unfold ray
  rw [integral_const_mul,GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I
    (by simp : 0 < (1:ℂ).re),div_one]
  have hh : (↑π:ℂ) ^ (1/2:ℂ) = ↑(√π) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow Real.pi_pos.le]; push_cast; rfl
  rw [hh,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity))]

theorem ray_change (a u d s : ℝ) (ha : 0 < a) :
    ray (u/(2*a)) s * Complex.exp (↑((2*a*s)*(-d))*Complex.I) =
    ↑(Real.exp (u*d) * blur a d) * ray (u/(2*a)-a*d) s := by
  rw [ray,ray,blur,← Real.exp_add,Complex.ofReal_exp,mul_left_comm (Complex.exp _),
    mul_assoc,← Complex.exp_add,← Complex.exp_add]
  congr 2
  push_cast
  have hn := Complex.ofReal_ne_zero.mpr ha.ne'
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem ray_eval (a u d : ℝ) (ha : 0 < a) :
    (∫ s, ray (u/(2*a)) s * Complex.exp (↑((2*a*s)*(-d))*Complex.I)) =
      ↑(Real.exp (u*d) * blur a d) := by
  simp only [ray_change a u d _ ha,integral_const_mul,ray_one,mul_one]

end HHM.RT
