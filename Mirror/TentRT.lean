module

public import Mirror.CycleBar
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A triangular pulse formed by convolution on the cycle. Its weight is quadratic and its squared norm is cubic in the width. -/
@[expose] public section
noncomputable section
open Finset Plaquette
open Plaquette.Crystal
namespace HHM.RT.Rod
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d R W : ℕ}

def tent (R : ℕ) (x : Cycle d) := slide R (strip R) x

theorem tent_nonneg (R : ℕ) (x : Cycle d) : 0 ≤ tent R x := by
  unfold tent slide
  exact sum_nonneg fun _ _ => strip_nonneg ..

theorem tent_top (R : ℕ) (x : Cycle d) : tent R x ≤ R := by
  unfold tent slide
  refine (sum_le_sum (s:=range R) fun i _ => strip_le R (x-(i:Cycle d))).trans ?_
  simp

theorem tent_integer (R : ℕ) (x : Cycle d) : ∃ k : ℕ, tent R x = k := by
  unfold tent slide strip
  refine ⟨((range R).filter fun i : ℕ => (x-(i:Cycle d)).val < R).card,?_⟩
  rw [← sum_filter]; simp

theorem tent_sum (hr : R ≤ 2*(d+1)) : (∑ x : Cycle d, tent R x) = (R:ℝ)^2 := by
  unfold tent
  rw [slide_sum,strip_sum hr,sq]

theorem tent_stop (hr : 2*R ≤ 2*(d+1)) {x : Cycle d} (hx : 2*R ≤ x.val) : tent R x = 0 := by
  unfold tent slide
  refine sum_eq_zero fun i hi => ?_
  rw [mem_range] at hi
  rw [strip_shift (R:=R) (k:=i) (by omega),ite_eq_right (by omega)]

theorem tent_squares (hr : 2*R ≤ 2*(d+1)) :
    (R:ℝ)^3 ≤ 2 * ∑ x : Cycle d, tent R x ^2 := by
  have hp (x : Cycle d) : strip (2*R) x * tent R x = tent R x := by
    unfold strip
    split
    · rw [one_mul]
    · next he => rw [tent_stop hr (not_lt.mp he),mul_zero]
  have he := sum_mul_sq_le_sq_mul_sq univ (strip (2*R) (d:=d)) (tent R)
  simp only [hp,strip_sq,tent_sum (by omega : R ≤ 2*(d+1)),strip_sum hr,Nat.cast_mul,Nat.cast_ofNat] at he
  by_cases hz : R = 0
  · rw [hz,Nat.cast_zero,zero_pow (by decide : 3 ≠ 0)]; positivity
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (R:ℝ))
  linarith only [he]

theorem tent_upper (hr : R ≤ 2*(d+1)) :
    (∑ x : Cycle d, tent R x ^2) ≤ (R:ℝ)^3 := by
  calc
    _ ≤ ∑ x : Cycle d, (R:ℝ)*tent R x := sum_le_sum fun i _ => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (tent_top ..) (tent_nonneg ..)
    _ = _ := by rw [← Finset.mul_sum,tent_sum hr]; ring

end HHM.RT.Rod
