module

public import Mirror.TrialLower
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Mixed gradient overlaps are small relative to the squared norm of the longitudinal gradient. The estimates are uniform in translation. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open Plaquette.Crystal HHM.Ground
namespace HHM.RT.Rod
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d R W : ℕ}

theorem overlap_flip (f g : Grid n d → ℝ) (z : Grid n d) :
    overlapAt f g z = overlapAt g f (-z) := by
  exact Fintype.sum_equiv (Equiv.addLeft z) _ _ fun x => by
    change _ = g (-z+(z+x))*f (z+x)
    rw [neg_add_cancel_left,mul_comm]

theorem overlap_l1 (f g : Grid n d → ℝ) (z : Grid n d) {L : ℝ}
    (hf : ∀ x, |f x| ≤ L) :
    |overlapAt f g z| ≤ L * ∑ x, |g x| := by
  rw [overlapAt,Finset.mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _))

theorem overlap_zero (f : Grid n d → ℝ) :
    overlapAt f f 0 = squareSum f := by simp only [overlapAt,zero_add,squareSum,sq]

theorem gradient_max (j i : Fin n) (x : Grid n d) (R W : ℕ) :
    |grad (trial j d R W) i x| ≤ 2*R :=
  (abs_sub ..).trans ((add_le_add (trial_size ..) (trial_size ..)).trans_eq (two_mul _).symm)

def normalized (j i k : Fin n) (d R W : ℕ) (z : Grid n d) :=
  overlapAt (grad (trial j d R W) i) (grad (trial j d R W) k) z / scale n R W

namespace Wide
variable (h : Wide d R W) {i j k : Fin n}
include h

theorem main_bound (j : Fin n) (x : Grid n d) : |grad (trial j d R W) j x| ≤ 1 := by
  rw [trial,axis_grad,slab,cross_mask]
  split
  · rw [increment,diff_bipolar,crest_abs h.line]; exact strip_le ..
  norm_num

theorem norm_pos (n : ℕ) : 0 < scale n R W := by
  have hr := h.height
  have hw := h.width
  unfold scale breadth; positivity

theorem norm_main (j : Fin n) (z : Grid n d) : |normalized j j j d R W z| ≤ 1 := by
  rw [normalized,abs_div,abs_of_pos (h.norm_pos n),div_le_one (h.norm_pos n)]
  exact (overlap_l1 _ _ z (h.main_bound j)).trans_eq (by rw [one_mul,(longitudinal j h.line h.fits).1,scale])

theorem norm_other (hij : i ≠ j ∨ k ≠ j) (z : Grid n d) :
    |normalized j i k d R W z| ≤ 2/(R:ℝ) := by
  have hr : 0 < (R:ℝ) := by linarith only [h.height]
  rw [normalized,abs_div,abs_of_pos (h.norm_pos n),div_le_div_iff₀ (h.norm_pos n) hr]
  have hh (s t : Fin n) (ht : t ≠ j) (y : Grid n d) :
      |overlapAt (grad (trial j d R W) s) (grad (trial j d R W) t) y| ≤ 8*breadth n W :=
    (overlap_l1 _ _ y (fun x => gradient_max j s x R W)).trans
      (by linarith only [h.cross ht])
  have hv : |overlapAt (grad (trial j d R W) i) (grad (trial j d R W) k) z| ≤ 8*breadth n W := by
    rcases hij with hi|hk
    · rw [overlap_flip]; exact hh k i hi _
    exact hh i k hk _
  exact (mul_le_mul_of_nonneg_right hv hr.le).trans_eq (by unfold scale; ring)

theorem norm_all (j i k : Fin n) (z : Grid n d) : |normalized j i k d R W z| ≤ 2 := by
  by_cases hi : i = j ∧ k = j
  · rw [hi.1,hi.2]; exact (h.norm_main j z).trans (by norm_num)
  have hr : 0 < (R:ℝ) := by linarith only [h.height]
  rw [not_and_or] at hi
  exact (h.norm_other hi z).trans
    ((div_le_iff₀ hr).mpr (by linarith only [h.height]))

end Wide
end HHM.RT.Rod
