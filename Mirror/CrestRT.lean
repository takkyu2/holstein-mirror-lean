module

public import Mirror.Bipolar
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact first difference, including its jump across the periodic seam. Its second difference has bounded total mass. -/
@[expose] public section
noncomputable section
open Finset Plaquette
open Plaquette.Crystal
namespace HHM.RT.Rod
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d R W : ℕ}

def crest (R : ℕ) (x : Cycle d) :=
  strip R x - strip R (x-(R:Cycle d)) -
    (strip R (x-((2*R:ℕ):Cycle d))-strip R (x-((3*R:ℕ):Cycle d)))

theorem diff_tent (R : ℕ) (x : Cycle d) :
    tent R (x+1) - tent R x = strip R (x+1)-strip R (x+1-(R:Cycle d)) := by
  have hi := slide_diff R (strip R) (x+1)
  rw [add_sub_cancel_right] at hi
  exact hi

theorem diff_bipolar (R : ℕ) (x : Cycle d) :
    bipolar R (x+1) - bipolar R x = crest R (x+1) := by
  let a : Cycle d := ((2*R:ℕ):Cycle d)
  rw [bipolar,bipolar,sub_sub_sub_comm,diff_tent,show x+1-a = x-a+1 by abel,diff_tent,crest]
  rw [show x-a+1 = x+1-a by abel,show x+1-a-R = x+1-((3*R:ℕ):Cycle d) by
    unfold a; push_cast; ring]

theorem crest_abs (h : 4*R ≤ 2*(d+1)) (x : Cycle d) :
    |crest R x| = strip (4*R) x := by
  rw [crest,strip_shift (by omega : R+R ≤ 2*(d+1)),
    strip_shift (by omega : 2*R+R ≤ 2*(d+1)),strip_shift (by omega : 3*R+R ≤ 2*(d+1))]
  unfold strip
  split_ifs <;> first | omega | norm_num

def slope (f : Cycle d → ℝ) := ∑ x, |f (x+1) - f x|

theorem slope_sub (f g : Cycle d → ℝ) :
    slope (fun x => f x-g x) ≤ slope f + slope g := by
  rw [slope,slope,slope,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

theorem slope_shift (f : Cycle d → ℝ) (z : Cycle d) : slope (fun x => f (x-z)) = slope f := by
  unfold slope
  exact Fintype.sum_equiv (Equiv.subRight z) _ _ fun x => by
    simp only [Equiv.subRight_apply,show x+1-z = x-z+1 by abel]

theorem crest_change (h : R ≤ 2*(d+1)) : slope (crest R (d:=d)) ≤ 8 := by
  unfold crest
  refine (slope_sub _ _).trans ((add_le_add (slope_sub _ _) (slope_sub _ _)).trans ?_)
  rw [slope_shift,slope_shift,slope_shift]
  have hh : slope (strip R (d:=d)) ≤ 2 := strip_change h
  linarith only [hh]

theorem crest_l1 (h : 4*R ≤ 2*(d+1)) : slope (bipolar R (d:=d)) = 4*R := by
  simp only [slope,diff_bipolar,crest_abs h]
  have he : (∑ x : Cycle d, strip (4*R) (x+1)) = ∑ x : Cycle d, strip (4*R) x :=
    Equiv.sum_comp (Equiv.addRight (1:Cycle d)) (strip (4*R))
  rw [he,strip_sum h]; push_cast; rfl

theorem crest_l2 (h : 4*R ≤ 2*(d+1)) :
    ∑ x : Cycle d, (bipolar R (x+1)-bipolar R x)^2 = 4*R := by
  rw [← crest_l1 h]
  unfold slope
  exact sum_congr rfl fun x _ => by
    rw [diff_bipolar,← sq_abs,crest_abs h,strip_sq]

end HHM.RT.Rod
