module

public import Mirror.TentRT
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two translated tents with opposite signs, zero sum and disjoint supports. -/
@[expose] public section
noncomputable section
open Finset Plaquette
open Plaquette.Crystal
namespace HHM.RT.Rod
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d R W : ℕ}

def bipolar (R : ℕ) (x : Cycle d) :=
  tent R x - tent R (x-((2*R:ℕ):Cycle d))

theorem cast_shift {k t : ℕ} (h : k+t ≤ 2*(d+1)) (x : Cycle d)
    (hx : (x-(k:Cycle d)).val < t) : k ≤ x.val ∧ x.val < k+t := by
  have he := strip_shift h x
  rw [strip,ite_eq_left hx] at he
  split at he
  · assumption
  norm_num at he

theorem bipolar_support (h : 4*R ≤ 2*(d+1)) {x : Cycle d} (hx : bipolar R x ≠ 0) :
    x.val < 4*R := by
  by_contra! hn
  have hc : 2*R ≤ (x-((2*R:ℕ):Cycle d)).val := by
    by_contra! hm
    have ht := cast_shift (k:=2*R) (t:=2*R) (by omega) x hm
    omega
  exact hx (by rw [bipolar,tent_stop (by omega) (by omega),tent_stop (by omega) hc,sub_zero])

theorem bipolar_abs (h : 4*R ≤ 2*(d+1)) (x : Cycle d) :
    |bipolar R x| = tent R x + tent R (x-((2*R:ℕ):Cycle d)) := by
  by_cases hx : 2*R ≤ x.val
  · rw [bipolar,tent_stop (by omega) hx,zero_sub,abs_neg,abs_of_nonneg (tent_nonneg ..),zero_add]
  have hc : 2*R ≤ (x-((2*R:ℕ):Cycle d)).val := by
    by_contra! hm
    exact hx (cast_shift (k:=2*R) (t:=2*R) (by omega) x hm).1
  rw [bipolar,tent_stop (by omega) hc,sub_zero,abs_of_nonneg (tent_nonneg ..),add_zero]

theorem bipolar_sq (h : 4*R ≤ 2*(d+1)) (x : Cycle d) :
    bipolar R x ^ 2 = tent R x ^ 2 + tent R (x-((2*R:ℕ):Cycle d)) ^ 2 := by
  have he := congrArg (· ^ 2) (bipolar_abs h x)
  rw [sq_abs,bipolar] at he
  rw [bipolar]
  linarith only [he]

theorem bipolar_size (R : ℕ) (x : Cycle d) : |bipolar R x| ≤ R := by
  unfold bipolar
  exact abs_le.mpr ⟨by linarith only [tent_nonneg R x,tent_top R (x-((2*R:ℕ):Cycle d))],
    by linarith only [tent_top R x,tent_nonneg R (x-((2*R:ℕ):Cycle d))]⟩

theorem tent_step (R : ℕ) (x : Cycle d) : tent R x ≤ tent R x ^ 2 := by
  obtain ⟨k,hk⟩ := tent_integer R x
  rw [hk]
  rcases k with _|k
  · norm_num
  exact le_self_pow₀ (by exact_mod_cast Nat.succ_pos k) (by decide)

theorem bipolar_step (h : 4*R ≤ 2*(d+1)) (x : Cycle d) : |bipolar R x| ≤ bipolar R x ^ 2 := by
  rw [bipolar_abs h,bipolar_sq h]
  exact add_le_add (tent_step ..) (tent_step ..)

theorem bipolar_sum (h : 4*R ≤ 2*(d+1)) :
    (∑ x : Cycle d, |bipolar R x|) = 2*(R:ℝ)^2 := by
  have he : (∑ x : Cycle d, tent R (x-((2*R:ℕ):Cycle d))) = ∑ x : Cycle d, tent R x :=
    Equiv.sum_comp (Equiv.subRight ((2*R:ℕ):Cycle d)) (tent R)
  simp only [bipolar_abs h,sum_add_distrib,he,tent_sum (by omega : R ≤ 2*(d+1))]
  rw [two_mul]

theorem bipolar_squares (h : 4*R ≤ 2*(d+1)) :
    (R:ℝ)^3 ≤ ∑ x : Cycle d, bipolar R x ^ 2 := by
  have he : (∑ x : Cycle d, tent R (x-((2*R:ℕ):Cycle d))^2) = ∑ x : Cycle d, tent R x^2 :=
    Equiv.sum_comp (Equiv.subRight ((2*R:ℕ):Cycle d)) (fun x => tent R x^2)
  simp only [bipolar_sq h,sum_add_distrib,he,← two_mul]
  exact tent_squares (by omega)

end HHM.RT.Rod
