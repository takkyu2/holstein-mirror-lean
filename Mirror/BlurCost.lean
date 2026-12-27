module

public import Mirror.SlowRT
public import Mirror.Travel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A finite Gaussian moment absorbs exponential propagation. No bound on the single-site generator enters. -/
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

def moment (a : ℝ) := ∫ s, 3 * bell s * Real.exp |2*a*s|

theorem moment_nonneg (a : ℝ) : 0 ≤ moment a :=
  integral_nonneg fun s => mul_nonneg (mul_nonneg (by norm_num) (bell_nonneg s)) (Real.exp_pos _).le

theorem moment_int (a : ℝ) : Integrable fun s => 3 * bell s * Real.exp |2*a*s| := by
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).const_mul
    (3*(√π)⁻¹*Real.exp (2*a^2))).mono' (by unfold bell; fun_prop) ?_
  apply Eventually.of_forall
  intro s
  have hb := bell_nonneg s
  rw [Real.norm_of_nonneg (show 0 ≤ 3 * bell s * Real.exp |2*a*s| by positivity),bell]
  rw [← mul_assoc 3, mul_assoc (3 * _),← Real.exp_add,mul_assoc (3 * _),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp,← le_sub_iff_add_le',abs_le]
  constructor <;> nlinarith only [sq_nonneg (s-2*a),sq_nonneg (s+2*a)]

variable [Nonempty I] (h : H.IsSymm) {a u c : ℝ}

theorem smear_diff (ha : 0 < a) (hu : |u| ≤ 2*a)
    (X Y : Sq I) (L M : CM I →L[ℂ] CM I)
    (he : ∀ v, ‖L (tau H v (liftR X)) - M (tau H v (liftR Y))‖ ≤ c * Real.exp |v|) :
    ‖L (liftR (evolve H u (smooth h a X))) - M (liftR (evolve H u (smooth h a Y)))‖ ≤
      moment a * c := by
  rw [gaussian_shift h ha,gaussian_shift h ha,
    ← L.integral_comp_comm (swept_int h a u X),← M.integral_comp_comm (swept_int h a u Y),
    ← integral_sub (L.integrable_comp (swept_int h a u X)) (M.integrable_comp (swept_int h a u Y)),
    moment,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((moment_int a).mul_const c)
  apply Eventually.of_forall
  intro s
  simp only [swept,map_smul,← smul_sub,norm_smul,ray_norm]
  rw [mul_assoc 3 (bell s),mul_assoc 3,mul_assoc (bell s),mul_comm (Real.exp |2*a*s|),
    ← mul_assoc 3]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (exp_strip ha hu) (bell_nonneg s))
    (he _) (norm_nonneg _) (mul_nonneg (by norm_num) (bell_nonneg s))

include h in
theorem wave_distance (X : Sq I) (s : ℝ) :
    ‖tau H s (liftR X) - liftR X‖ ≤ ‖lie H X‖ * |s| := by
  have ht := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (tau_der H x (liftR X)).hasDerivWithinAt)
    (C:=‖lie H X‖) (by intro x _; rw [tau_norm h,gen_comm,← lift_lie,norm_smul,
      Complex.norm_I,one_mul,lift_exact]) convex_univ (Set.mem_univ 0) (Set.mem_univ s)
  simpa only [tau_zero,sub_zero,Real.norm_eq_abs] using ht

end HHM.RT
