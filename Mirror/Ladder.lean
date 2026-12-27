module

public import Mirror.SpinNumber
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Physical spin raising and lowering. The two spin channels share the same displaced hopping, including the triangular edges. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open scoped Kronecker
namespace HHM.Strand
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}

def turn (K : ℕ) (i : I) (b : Bool) := tile i (pick b) (pick (!b)) (1 : Sq (Ph K))
def ladder (I : Type) [DecidableEq I] [Fintype I] (K : ℕ) (b : Bool) :=
  ∑ i : I, turn K i b

theorem turn_tr (K : ℕ) (i : I) (b : Bool) : (turn K i b)ᵀ = turn K i (!b) := by
  simp only [turn,tile_tr,transpose_one,Bool.not_not]

theorem turn_hop (K : ℕ) (i : I) (b : Bool) :
    turn K i b = hop order (i,b) (i,!b) ⊗ₖ (1 : Sq (Baths I K)) := by
  rw [turn,tile_eq,loc_one,hop]
  cases b <;> norm_num [pick,c_up,c_dn,transpose_add,transpose_sub,e_tr,Matrix.add_mul,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_add,e_mul]

theorem turn_far {x y : I} (h : x ≠ y) (b : Bool) :
    Skip x (turn K y b) := by
  rw [turn_hop]
  exact off_tensor (fun _ _ => Wedge.off_commute _ (outside h _) (outside h _) _)
    (fun _ => Commute.one_left _)

theorem turn_site (K : ℕ) (i : I) (b : Bool) (ω : ℝ) : Commute (turn K i b) (siteHam K ω i) := by
  rw [turn,siteHam]
  apply Commute.add_right ((tile_osc ..).symm.smul_right _)
  cases b <;> norm_num [pick,Commute,SemiconjBy,odd_eq,Matrix.add_mul,Matrix.mul_add,tile_mul]

theorem ladder_tr (I : Type) [Fintype I] [DecidableEq I] (K : ℕ) (b : Bool) :
    (ladder I K b)ᵀ = ladder I K (!b) := by simp only [ladder,transpose_sum,turn_tr]

theorem lift_leg (i : I) (b q : Bool) (K : ℕ) (r : ℝ) :
    lie (ladder I K b) (createW K r i q) =
      if q = b then 0 else createW K r i b := by
  rw [ladder,lie_one i _ (fun _ hj => (turn_far hj.symm b).make r q)]
  cases b <;> cases q <;> norm_num [turn,pick,lie,c_up_eq,c_dn_eq,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_sub,Matrix.sub_mul,tile_mul]

theorem sink_leg (i : I) (b q : Bool) (K : ℕ) (r : ℝ) :
    lie (ladder I K b) (createW K r i q)ᵀ =
      if q = b then -(createW K r i (!b))ᵀ else 0 := by
  have hh := congrArg Matrix.transpose (lift_leg i (!b) q K r)
  rw [lie_tr,ladder_tr,Bool.not_not] at hh
  cases b <;> cases q <;> simp_all <;> exact neg_eq_iff_eq_neg.mp hh

theorem spin_move (x y : I) (b : Bool) (K : ℕ) (r : ℝ) :
    Commute (ladder I K b) (move K r x y) := by
  apply sub_eq_zero.mp
  change lie _ _ = _
  rw [move,lie_last,Fintype.sum_bool]
  cases b <;> simp [lie_mul,lift_leg,sink_leg]

variable {E : Type} [Fintype E] (G : System I E K)

theorem invariant (t : ℝ) (b : Bool) : Commute (ladder I K b) (G.ham t) := by
  apply Commute.add_right
  · apply Commute.sum_right
    intro y _
    apply Commute.sum_left
    intro x _
    by_cases h : y = x
    · subst y; exact turn_site ..
    exact (turn_far h _).site _
  apply Commute.smul_right
  apply Commute.sum_right
  intro e _
  exact ((spin_move ..).add_right (spin_move ..)).smul_right _

def sz (K : ℕ) (i : I) := mark K (i,false) - mark K (i,true)

theorem signed_diag (K : ℕ) :
    (∑ i : I, sz K i) = diagonal (singleSpin (I:=I) (K:=K)) := by
  ext v u
  by_cases h : v = u
  · subst u
    rw [diagonal_apply_eq,spin_sites,Matrix.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    by_cases hu : (i,false) ∈ v.1 <;> by_cases hd : (i,true) ∈ v.1 <;>
      norm_num [flag_mem,localSpin,sz,mark,pin,hu,hd]
  simp [Matrix.sum_apply,sz,mark,pin,h]

theorem bracket_ladder (K : ℕ) :
    lie (ladder I K false) (ladder I K true) = diagonal singleSpin := by
  rw [← signed_diag,ladder,ladder,lie_last]
  refine sum_congr rfl fun i _ => ?_
  have hh (j : I) (h : j ≠ i) : Commute (turn K j false) (turn K i true) :=
    turn_far h.symm false _ _ _
  rw [lie_one i _ hh]
  norm_num [sz,turn,pick,lie,mark_tile,tile_mul]

theorem shift_ladder (K : ℕ) (b : Bool) :
    lie (diagonal singleSpin) (ladder I K b) =
      (if b then (-2:ℝ) else 2) • ladder I K b := by
  rw [← signed_diag,ladder,lie_last,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hh (j : I) (h : j ≠ i) : Commute (sz K j) (turn K i b) :=
    (mark_far h.symm false _ _ _).sub_left (mark_far h.symm true _ _ _)
  rw [lie_one i _ hh]
  cases b <;> norm_num [sz,turn,pick,lie,mark_tile,tile_mul,Matrix.sub_mul,
    Matrix.mul_sub] <;> module

end HHM.Strand
