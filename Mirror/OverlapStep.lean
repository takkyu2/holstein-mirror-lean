module

public import Mirror.BoxOverlap
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The longitudinal normalized overlap changes by at most two over the length scale at each spatial step. -/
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

theorem grad_exchange (f : Grid n d → ℝ) (i j : Fin n) :
    grad (grad f i) j = grad (grad f j) i := by
  have hh (x : Grid n d) : step i (step j x) = step j (step i x) := by
    rw [← to_step,← to_step,← to_step,← to_step]; abel
  funext x
  unfold grad; rw [hh x]; abel

theorem grad_l1 (f : Grid n d → ℝ) (i : Fin n) :
    (∑ x, |grad f i x|) ≤ 2*∑ x, |f x| := by
  have he : (∑ x, |f (step i x)|) = ∑ x, |f x| :=
    Equiv.sum_comp (advance i d) (fun x => |f x|)
  exact (sum_le_sum (s:=univ) fun x _ => abs_sub (f (step i x)) (f x)).trans_eq
    (by rw [sum_add_distrib,he,two_mul (∑ x, |f x|)])

theorem overlap_step (f : Grid n d → ℝ) (i : Fin n) (z : Grid n d)
    (hf : ∀ x, |f x| ≤ 1) :
    |overlapAt f f (z+red d (unit i))-overlapAt f f z| ≤ ∑ x, |grad f i x| := by
  have he : overlapAt f f (z+red d (unit i))-overlapAt f f z = overlapAt (grad f i) f z := by
    rw [overlapAt,overlapAt,overlapAt,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by rw [add_right_comm,to_step,grad,sub_mul]
  rw [he,overlap_flip]
  simpa only [one_mul] using overlap_l1 f (grad f i) (-z) hf

namespace Wide
variable (h : Wide d R W)
include h

theorem second (i j : Fin n) :
    (∑ x, |grad (grad (trial j d R W) j) i x|) ≤ 8*breadth n W := by
  by_cases he : i = j
  · subst i; exact longitudinal_change j h.line h.fits
  rw [grad_exchange]
  exact (grad_l1 _ _).trans (by linarith only [h.cross' he])

theorem normalized_step (j i : Fin n) (z : Grid n d) :
    |normalized j j j d R W (z + red d (unit i)) - normalized j j j d R W z| ≤ 2/(R:ℝ) := by
  have hr : 0 < (R:ℝ) := by linarith only [h.height]
  rw [normalized,normalized,← sub_div,abs_div,abs_of_pos (h.norm_pos n),
    div_le_div_iff₀ (h.norm_pos n) hr]
  exact (mul_le_mul_of_nonneg_right ((overlap_step _ _ _ (h.main_bound _)).trans (h.second _ _))
    hr.le).trans_eq (by unfold scale; ring)

end Wide
end HHM.RT.Rod
