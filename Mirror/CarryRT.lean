module

public import Mirror.Distant
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Moving a skew contraction from one argument of the real-time response to the other. -/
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

variable [Nonempty I] {M X Y : Sq I} {δ W η β : ℝ}

omit [DecidableEq I] [Nonempty I] in
theorem carry_eq (U V M T : CM I) : comm V (U*T) - comm (M*V) U =
    comm V (U*(T-M)) + (V*comm U M + comm V M * U) := by
  simp only [comm,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]; abel

theorem carry_norm (h : H.IsSymm) (hM : Anchor H M δ)
    (hX : Follows X M W δ) (hY : Follows Y M W δ) (s : ℝ) :
    ‖comm (liftR Y) (tau H s (liftR (X*M))) - comm (liftR (M*Y)) (tau H s (liftR X))‖ ≤
      (2+4*|s|) * W^2 * δ := by
  rw [liftR_mul,liftR_mul,tau_mul,carry_eq]
  have h1 : ‖liftR Y‖ ≤ W := (lift_exact _).le.trans hY.bound
  have h2 : ‖tau H s (liftR X)‖ ≤ W := by rw [tau_norm h,lift_exact]; exact hX.bound
  have hw := hX.nonneg
  have hd := hM.nonneg
  have h3 : ‖comm (liftR Y) (liftR M)‖ ≤ W*δ := by rw [← lift_lie,lift_exact]; exact hY.cross
  refine (norm_add_le ..).trans (le_trans (add_le_add
    ((comm_bound ..).trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num))
      ((norm_mul_le ..).trans (mul_le_mul h2 (hM.moves h s) (norm_nonneg _) hw))
      (norm_nonneg _) (by positivity)))
    ((norm_add_le ..).trans (add_le_add
      ((norm_mul_le ..).trans (mul_le_mul h1 (hX.dynamic hM h s) (norm_nonneg _) hw))
      ((norm_mul_le ..).trans (mul_le_mul h3 h2 (norm_nonneg _) (by positivity)))))) ?_)
  exact le_of_eq (by ring)

theorem carry_line (h : H.IsSymm) (hM : Anchor H M δ)
    (hX : Follows X M W δ) (hY : Follows Y M W δ) (β s : ℝ) :
    |line H β s (X*M) Y + line H β s X (Y*M)| ≤ (2+4*|s|) * W^2 * δ := by
  have hh := (mean_im h β _).trans (carry_norm h hM hX (hY.tr hM) s)
  rw [mean_sub,Complex.sub_im] at hh
  have ht : comm (liftR (Y*M)ᵀ) (tau H s (liftR X)) =
      (-1:ℂ) • comm (liftR (M * Yᵀ)) (tau H s (liftR X)) := by
    rw [transpose_mul,hM.tr,Matrix.neg_mul,lift_neg,neg_one_smul]
    simp only [comm,Matrix.neg_mul,Matrix.mul_neg,neg_sub]; abel
  rw [line,line,ht,mean_smul,neg_one_mul,Complex.neg_im,← sub_eq_add_neg]
  exact hh

end HHM.RT
