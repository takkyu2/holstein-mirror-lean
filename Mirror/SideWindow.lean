module

public import Mirror.CycleBar
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Values of the two adjacent rectangular intervals on the two halves of an actual bond reflection. -/
@[expose] public section
noncomputable section
open Finset Plaquette
open Plaquette.Crystal
namespace HHM.RT.Rod
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d R W : ℕ}

theorem forward_val (hw : W ≤ d+1) (i : Fin (d+1)) :
    (ahead (W:Cycle d) i).val = W+i.val := by
  rw [ahead,← Nat.cast_add,ZMod.val_natCast_of_lt (by omega)]

theorem backward_val (hw : W ≤ d+1) (i : Fin (d+1)) :
    (back (W:Cycle d) i).val = if i.val < W then W-(i.val+1) else 2*d+1-i.val+W := by
  split
  · next hi =>
    rw [back,sub_sub,add_comm (1:Cycle d),← Nat.cast_succ,← Nat.cast_sub hi,
      ZMod.val_natCast_of_lt (by omega)]
  · rw [back_alt,add_comm (W:Cycle d),← Nat.cast_add,ZMod.val_natCast_of_lt (by omega)]

theorem side_l (hw : W ≤ d+1) (i : Fin (d+1)) :
    strip W (ahead (W:Cycle d) i) = 0 := by
  rw [strip,forward_val hw,ite_eq_right (by omega)]

theorem side_r (hw : W ≤ d+1) (i : Fin (d+1)) :
    strip (2*W) (back (W:Cycle d) i) = strip W (back (W:Cycle d) i) := by
  rw [strip,strip,backward_val hw]
  split_ifs <;> first | omega | rfl

theorem side_eq (hw : W ≤ d+1) (i : Fin (d+1)) :
    strip (2*W) (ahead (W:Cycle d) i) = strip W (back (W:Cycle d) i) := by
  rw [strip,strip,forward_val hw,backward_val hw]
  split_ifs <;> first | omega | rfl

end HHM.RT.Rod
