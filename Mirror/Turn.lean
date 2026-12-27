module

public import Mirror.Wander
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A nearest-neighbor entry is a diagonal entry one step later. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace HHM.Walk
set_option maxHeartbeats 700000
open Plaquette Plaquette.Tensor Plaquette.Crystal
variable {d n k : ℕ}

theorem translate (n : ℕ) (x y z : Board d) :
    (P d ^ n) (x+z) (y+z) = (P d ^ n) x y := by
  have hs (a : Fin 2) (v : Board d) : step a (v+z) = step a v + z := by
    funext i; simp only [step,Pi.add_apply]; split <;> ring
  have hp (a : Fin 2) (v : Board d) : previous a (v+z) = previous a v + z := by
    funext i; simp only [previous,Pi.add_apply]; split <;> ring
  induction n generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ n ih => rw [walk_step,walk_step]; simp only [hs,hp,ih]

def flipAxes (x : Board d) : Board d := fun a => x (1-a)
theorem exchange (n : ℕ) (x y : Board d) :
    (P d ^ n) (flipAxes x) (flipAxes y) = (P d ^ n) x y := by
  have hs (a : Fin 2) (v : Board d) : step a (flipAxes v) = flipAxes (step (1-a) v) := by
    funext i; fin_cases a <;> fin_cases i <;> rfl
  have hp (a : Fin 2) (v : Board d) : previous a (flipAxes v) = flipAxes (previous (1-a) v) := by
    funext i; fin_cases a <;> fin_cases i <;> rfl
  induction n generalizing x with
  | zero =>
    have hinj : Function.Injective (flipAxes (d:=d)) := by
      intro x y h
      funext i; exact (by simpa [flipAxes] using congrFun h (1-i))
    simp [Matrix.one_apply,hinj.eq_iff]
  | succ n ih =>
    rw [walk_step,walk_step]
    simp only [hs,hp,ih,sub_zero,sub_self]
    ring

theorem walk_sym (n : ℕ) (x y : Board d) : (P d ^ n) y x = (P d ^ n) x y := by
  change (P d ^ n)ᵀ x y = _
  rw [transpose_pow,P_tr]

theorem adjacent (n : ℕ) (x : Board d) (a : Fin 2) :
    (P d ^ n) x (step a x) = (P d ^ (n+1)) x x := by
  have hh (x : Board d) (a : Fin 2) :
      (P d ^ n) (step a x) x = (P d ^ n) (step a 0) 0 := by
    have he : step a x = step a 0 + x := by
      funext i; simp only [step,Pi.add_apply,Pi.zero_apply]; split <;> ring
    simpa only [zero_add,← he] using translate n (step a 0) 0 x
  have ht (a : Fin 2) : (P d ^ n) (previous a x) x = (P d ^ n) (step a 0) 0 := by
    rw [walk_sym]
    simpa only [step_previous] using hh (previous a x) a
  have he : (P d ^ n) (step 1 0) 0 = (P d ^ n) (step 0 0) 0 := by
    have hx : flipAxes (step 0 (0:Board d)) = step 1 0 := by funext i; fin_cases i <;> rfl
    simpa only [hx,show flipAxes (0:Board d) = 0 from rfl] using exchange n (step 0 (0:Board d)) 0
  rw [walk_sym n,walk_step]
  fin_cases a <;> simp only [hh,ht,he] <;> norm_num <;> ring_nf
  exact he

end HHM.Walk
