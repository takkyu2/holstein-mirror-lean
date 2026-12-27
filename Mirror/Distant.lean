module

public import Mirror.BlurLie
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Bookkeeping for a slowly varying skew contraction and observables that approximately commute with it. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped ComplexConjugate
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {H : Sq I} {A B : CM I} {s : ℝ}

variable {M X Y : Sq I} {δ W : ℝ}

structure Anchor (H M : Sq I) (δ : ℝ) : Prop where
  tr : Mᵀ = -M
  bound : ‖M‖ ≤ 1
  speed : ‖lie H M‖ ≤ δ

structure Follows (X M : Sq I) (W δ : ℝ) : Prop where
  bound : ‖X‖ ≤ W
  cross : ‖lie X M‖ ≤ W*δ

theorem Anchor.nonneg (hM : Anchor H M δ) : 0 ≤ δ :=
  (norm_nonneg _).trans hM.speed

theorem Follows.nonneg (hX : Follows X M W δ) : 0 ≤ W :=
  (norm_nonneg _).trans hX.bound

theorem Follows.next (hX : Follows X M W δ) (hM : Anchor H M δ) :
    Follows (X*M) M W δ where
  bound := (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hM.bound).trans hX.bound)
  cross := by
    rw [show lie (X*M) M = lie X M * M by
      simp only [lie,Matrix.sub_mul,Matrix.mul_assoc]]
    exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hM.bound).trans hX.cross)

theorem Follows.tr (hX : Follows X M W δ) (hM : Anchor H M δ) :
    Follows Xᵀ M W δ where
  bound := (norm_tr _).le.trans hX.bound
  cross := by
    have he := hX.cross
    rw [← norm_tr,lie_tr,hM.tr,neg_lie,norm_neg,norm_neg] at he
    exact he

variable [Nonempty I]
theorem Anchor.moves (hM : Anchor H M δ) (h : H.IsSymm) (s : ℝ) :
    ‖tau H s (liftR M) - liftR M‖ ≤ δ * |s| :=
  (wave_distance h M s).trans (mul_le_mul_of_nonneg_right hM.speed (abs_nonneg _))

theorem Follows.dynamic (hX : Follows X M W δ) (hM : Anchor H M δ) (h : H.IsSymm) (s : ℝ) :
    ‖comm (tau H s (liftR X)) (liftR M)‖ ≤ W*δ + 2*W*(δ*|s|) := by
  let U := tau H s (liftR X)
  have he : comm U (liftR M) = tau H s (liftR (lie X M)) -
      comm U (tau H s (liftR M) - liftR M) := by
    simp only [U,lift_lie,comm,tau_sub,tau_mul,Matrix.mul_sub,Matrix.sub_mul]; abel
  change ‖comm U _‖ ≤ _
  rw [he]
  apply (norm_sub_le ..).trans
  apply add_le_add
  · rw [tau_norm h,lift_exact]; exact hX.cross
  refine (comm_bound ..).trans (mul_le_mul ?_ (hM.moves h s) (norm_nonneg _) ?_)
  · rw [show ‖U‖ = ‖X‖ by unfold U; rw [tau_norm h,lift_exact]]
    exact mul_le_mul_of_nonneg_left hX.bound (by norm_num)
  exact mul_nonneg (by norm_num) hX.nonneg

theorem Follows.local_bound (hX : Follows X M 1 δ) (hM : Anchor H M δ)
    (h : H.IsSymm) (s : ℝ) :
    ‖comm (tau H s (liftR M)) (liftR X)‖ ≤ 2*δ * Real.exp |s| := by
  rw [← tau_norm h (-s),comm,tau_sub,tau_mul,tau_mul,tau_neg,
    ← comm,comm_swap,norm_neg]
  refine (hX.dynamic hM h (-s)).trans ?_
  rw [abs_neg]
  nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp |s|) hM.nonneg,hM.nonneg]

end HHM.RT
