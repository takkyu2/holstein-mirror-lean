module

public import Mirror.SmearRT
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The filter is a contraction at zero shift and stays bounded in a strip of width proportional to the averaging time. -/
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

variable [Nonempty I] (h : H.IsSymm) {a : ℝ}

theorem shift_bound (ha : 0 < a) (u : ℝ) (X : Sq I) :
    ‖evolve H u (smooth h a X)‖ ≤ Real.exp ((u/(2*a))^2) * ‖X‖ := by
  rw [← lift_exact,gaussian_shift h ha]
  refine (norm_integral_le_of_norm_le
    ((bell_int.const_mul (Real.exp ((u/(2*a))^2))).mul_const ‖X‖)
    (Eventually.of_forall fun s => (swept_norm h a u X s).le)).trans_eq ?_
  rw [integral_mul_const,integral_const_mul,bell_one,mul_one]

theorem smooth_norm (ha : 0 < a) (X : Sq I) : ‖smooth h a X‖ ≤ ‖X‖ := by
  simpa only [evolve,heat_zero,neg_zero,one_mul,mul_one,zero_div,zero_pow (by decide : 2 ≠ 0),
    Real.exp_zero] using shift_bound h ha 0 X

theorem exp_strip (ha : 0 < a) {u : ℝ} (hu : |u| ≤ 2*a) :
    Real.exp ((u/(2*a))^2) ≤ 3 := by
  have ht : |u/(2*a)| ≤ 1 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*a)]
    exact div_le_one_of_le₀ hu (by positivity)
  apply le_trans (Real.exp_le_exp.mpr (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) ht : (u/(2*a))^2 ≤ 1))
  linarith only [Real.exp_one_lt_d9]

theorem strip_bound (ha : 0 < a) {u : ℝ} (hu : |u| ≤ 2*a) (X : Sq I) :
    ‖evolve H u (smooth h a X)‖ ≤ 3 * ‖X‖ :=
  (shift_bound h ha u X).trans (mul_le_mul_of_nonneg_right (exp_strip ha hu) (norm_nonneg _))

end HHM.RT
