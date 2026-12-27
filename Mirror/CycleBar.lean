module

public import Plaquette.Dirichlet
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Consecutive sites on the actual periodic chain. All summation formulae retain the bond through the origin. -/
@[expose] public section
noncomputable section
open Finset Plaquette
open Plaquette.Crystal
namespace HHM.RT.Rod
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d R W : ℕ}

def strip (R : ℕ) (x : Cycle d) : ℝ := if x.val < R then 1 else 0

def slide (R : ℕ) (f : Cycle d → ℝ) (x : Cycle d) := ∑ k ∈ range R, f (x-k)

theorem strip_nonneg (R : ℕ) (x : Cycle d) : 0 ≤ strip R x := by unfold strip; split <;> norm_num
theorem strip_le (R : ℕ) (x : Cycle d) : strip R x ≤ 1 := by unfold strip; split <;> norm_num
theorem strip_sq (R : ℕ) (x : Cycle d) : strip R x ^ 2 = strip R x := by
  unfold strip; split <;> norm_num
theorem strip_abs (R : ℕ) (x : Cycle d) : |strip R x| = strip R x := abs_of_nonneg (strip_nonneg ..)

theorem slide_sum (R : ℕ) (f : Cycle d → ℝ) :
    ∑ x, slide R f x = R * ∑ x, f x := by
  unfold slide
  rw [sum_comm]
  have hv (k : ℕ) : (∑ x, f (x-k)) = ∑ x, f x := Equiv.sum_comp (Equiv.subRight (k:Cycle d)) f
  simp only [hv,sum_const,card_range,nsmul_eq_mul]

theorem slide_diff (R : ℕ) (f : Cycle d → ℝ) (x : Cycle d) :
    slide R f x - slide R f (x-1) = f x - f (x-R) := by
  rw [slide,slide,← sum_sub_distrib]
  simpa only [Nat.cast_succ,Nat.cast_zero,sub_zero,← sub_sub,sub_right_comm _ _ (1:Cycle d)]
    using sum_range_sub' (fun i => f (x-i)) R

theorem strip_atom (h : R ≤ 2*(d+1)) (x : Cycle d) :
    strip R x = slide R (atomAt 0) x := by
  have he (i : ℕ) (hi : i ∈ range R) :
      atomAt 0 (x-i) = if i = x.val then 1 else 0 := by
    simp only [atomAt,eq_comm (a:=(0:Cycle d)),sub_eq_zero]
    split
    · next hx => rw [hx,ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le h),ite_eq_left rfl]
    · next hx =>
      rw [ite_eq_right (show i ≠ x.val by
        intro ht; rw [ht,ZMod.natCast_zmod_val] at hx; exact hx rfl)]
  rw [slide,sum_congr rfl he,sum_ite_eq']
  simp only [mem_range,strip]

theorem strip_sum (h : R ≤ 2*(d+1)) : (∑ x : Cycle d, strip R x) = R := by
  simp only [strip_atom h,slide_sum,atomAt,sum_ite_eq,mem_univ,ite_true,mul_one]

theorem strip_shift {k : ℕ} (h : k + R ≤ 2*(d+1)) (x : Cycle d) :
    strip R (x-(k:Cycle d)) = if k ≤ x.val ∧ x.val < k+R then 1 else 0 := by
  unfold strip
  congr 1
  apply propext
  constructor
  · intro hx
    have hk : (k:Cycle d).val = k := ZMod.val_natCast_of_lt (by omega)
    have hh := ZMod.val_add_of_lt (a:=x-(k:Cycle d)) (b:=(k:Cycle d)) (by omega)
    rw [sub_add_cancel] at hh
    omega
  intro hx
  have hk : (k:Cycle d).val = k := ZMod.val_natCast_of_lt (by omega)
  rw [ZMod.val_sub (by omega)]
  omega

theorem strip_change (h : R ≤ 2*(d+1)) :
    ∑ x : Cycle d, |strip R (x+1)-strip R x| ≤ 2 := by
  have ht (x : Cycle d) : |strip R (x+1)-strip R x| ≤ atomAt 0 (x+1) + atomAt 0 (x+1-R) := by
    have he := slide_diff R (atomAt 0) (x+1)
    rw [add_sub_cancel_right] at he
    rw [strip_atom h,strip_atom h,he]
    unfold atomAt; split <;> split <;> norm_num
  apply (sum_le_sum fun x _ => ht x).trans
  have hx : (∑ x : Cycle d, atomAt 0 (x+1)) = ∑ x : Cycle d, atomAt 0 x :=
    Equiv.sum_comp (Equiv.addRight (1:Cycle d)) (atomAt 0)
  rw [sum_add_distrib,hx]
  have hh : (∑ x : Cycle d, atomAt 0 (x+1-R)) = ∑ x : Cycle d, atomAt 0 x :=
    Equiv.sum_comp ((Equiv.addRight 1).trans (Equiv.subRight (R:Cycle d))) (atomAt 0)
  rw [hh]; norm_num [atomAt]

end HHM.RT.Rod
