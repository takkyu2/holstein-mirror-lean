module

public import Mirror.Distant
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The local charge of a filtered product equals that of the original density times the shifted anchor, up to controlled errors. -/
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

variable {a u e : ℝ}
theorem product_time (h : H.IsSymm) (hM : Anchor H M δ) (hX : ‖X‖ ≤ W)
    (hY : Follows Y M 1 δ) (P : Sq I)
    (he : ∀ v, ‖comm (tau H v (liftR X)) (liftR Y) - liftR P‖ ≤ e*Real.exp |v|)
    (s : ℝ) :
    ‖comm (tau H s (liftR (X*M))) (liftR Y) - liftR P * tau H s (liftR M)‖ ≤
      (e+W*(2*δ))*Real.exp |s| := by
  have ht (U V : CM I) : comm (U*V) (liftR Y) - liftR P * V =
      (comm U (liftR Y) - liftR P)*V + U*comm V (liftR Y) := by
    simp only [comm,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]; abel
  have hw := (norm_nonneg _).trans hX
  rw [liftR_mul,tau_mul,ht,add_mul,mul_assoc W]
  apply (norm_add_le ..).trans
  apply add_le_add
  · refine (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (he s))
    rw [tau_norm h,lift_exact]; exact hM.bound
  refine (norm_mul_le ..).trans (mul_le_mul ?_ (hY.local_bound hM h s) (norm_nonneg _) hw)
  rw [tau_norm h,lift_exact]; exact hX

theorem product_shift (h : H.IsSymm) (ha : 0 < a) (hu : |u| ≤ 2*a)
    (hM : Anchor H M δ) (hX : ‖X‖ ≤ W) (hY : Follows Y M 1 δ) (P : Sq I)
    (he : ∀ v, ‖comm (tau H v (liftR X)) (liftR Y) - liftR P‖ ≤ e*Real.exp |v|) :
    ‖lie (evolve H u (smooth h a (X*M))) Y - P * evolve H u (smooth h a M)‖ ≤
      moment a * (e+W*(2*δ)) :=
  smear_lie h ha hu (X*M) M Y P (product_time h hM hX hY P he)

theorem anchor_shift (h : H.IsSymm) (ha : 0 < a) (hu : |u| ≤ 2*a)
    (hM : Anchor H M δ) (hY : Follows Y M 1 δ) :
    ‖lie (evolve H u (smooth h a M)) Y‖ ≤ moment a * (2*δ) :=
  smear_one h ha hu M Y (hY.local_bound hM h)

end HHM.RT
