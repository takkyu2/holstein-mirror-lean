module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite sections of the binomial series. We use only its first N+1 coefficients and keep the exact sign of the boundary term. -/
@[expose] public section
noncomputable section
open Finset
namespace HHM.Walk
set_option maxHeartbeats 700000

def cf (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (n+p)*cf p n/(n+1)

theorem cf_zero (p : ℝ) : cf p 0 = 1 := rfl
theorem cf_succ (p : ℝ) (n : ℕ) : (n+1:ℝ)*cf p (n+1) = (n+p)*cf p n := by
  rw [cf,mul_div_cancel₀ _ (by positivity : (n+1:ℝ) ≠ 0)]

theorem cf_nn {p : ℝ} (h : 0 ≤ p) (n : ℕ) : 0 ≤ cf p n := by
  induction n with
  | zero => norm_num [cf]
  | succ n ih => rw [cf]; positivity

theorem cf_le {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1) (n : ℕ) : cf p (n+1) ≤ cf p n := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n+1:ℝ))
  rw [cf_succ]
  exact mul_le_mul_of_nonneg_right (by linarith) (cf_nn h n)

theorem cf_one (n : ℕ) : cf 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cf,ih,mul_one,div_self (by positivity)]

theorem cf_half (n : ℕ) : cf (1/2) n = (n.centralBinom : ℝ)/4^n := by
  induction n with
  | zero => norm_num [cf]
  | succ n ih =>
    have hh := congrArg Nat.cast (α:=ℕ) (β:=ℝ) (Nat.succ_mul_centralBinom_succ n)
    push_cast at hh
    rw [cf,ih,pow_succ]
    field_simp
    linarith

def convolution (a b : ℕ → ℝ) (n : ℕ) := ∑ i ∈ antidiagonal n, a i.1 * b i.2

theorem convolution_cf (p q : ℝ) (n : ℕ) :
    convolution (cf p) (cf q) n = cf (p+q) n := by
  induction n with
  | zero => simp [convolution,cf_zero]
  | succ n ih =>
    apply mul_left_cancel₀ (by positivity : (n+1:ℝ) ≠ 0)
    rw [cf_succ,← ih,convolution,convolution,Finset.mul_sum,Finset.mul_sum]
    have he (i : ℕ × ℕ) (hi : i ∈ antidiagonal (n+1)) :
        ((n:ℝ)+1)*(cf p i.1 * cf q i.2) =
        (i.1:ℝ)*cf p i.1 * cf q i.2 + cf p i.1 * ((i.2:ℝ)*cf q i.2) := by
      have hi' : (i.1:ℝ)+i.2 = n+1 := by exact_mod_cast mem_antidiagonal.mp hi
      rw [← hi']; ring
    rw [sum_congr rfl he,sum_add_distrib,Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ' (f:=fun i => cf p i.1 * ((i.2:ℝ)*cf q i.2))]
    simp only [Nat.cast_zero,zero_mul,mul_zero,zero_add,Nat.cast_succ,cf_succ,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi' : (i.1:ℝ)+i.2 = n := by exact_mod_cast mem_antidiagonal.mp hi
    rw [← hi']; ring

def cut (p : ℝ) (N n : ℕ) := if n ≤ N then cf p n else 0
def joint (p q : ℝ) (N n : ℕ) := convolution (cut p N) (cut q N) n

variable {p q : ℝ} {N n : ℕ}
theorem cut_nn (hp : 0 ≤ p) (N n : ℕ) : 0 ≤ cut p N n := by
  unfold cut; split; exact cf_nn hp n; exact le_rfl

theorem cut_le (hp : 0 ≤ p) (hp' : p ≤ 1) (N n : ℕ) :
    cut p N (n+1) ≤ cut p N n := by
  by_cases he : n+1 ≤ N
  · simpa [cut,he,show n ≤ N by omega] using cf_le hp hp' n
  · simpa only [cut,ite_eq_right he] using cut_nn hp N n

theorem joint_nn (hp : 0 ≤ p) (hq : 0 ≤ q) (N n : ℕ) :
    0 ≤ joint p q N n := by
  unfold joint convolution
  apply sum_nonneg
  exact fun _ _ => mul_nonneg (cut_nn hp ..) (cut_nn hq ..)

theorem joint_eq (p q : ℝ) (h : n ≤ N) : joint p q N n = cf (p+q) n := by
  rw [← convolution_cf]
  unfold joint convolution
  apply sum_congr rfl
  intro i hi
  have := mem_antidiagonal.mp hi
  simp [cut,show i.1 ≤ N by omega,show i.2 ≤ N by omega]

theorem joint_le (hp : 0 ≤ p) (hq : 0 ≤ q) (N n : ℕ) : joint p q N n ≤ cf (p+q) n := by
  have hs (a : ℝ) (ha : 0 ≤ a) (i : ℕ) : cut a N i ≤ cf a i := by
    unfold cut; split; exact le_rfl; exact cf_nn ha _
  rw [← convolution_cf]
  unfold joint convolution
  exact sum_le_sum fun _ _ => mul_le_mul (hs p hp _) (hs q hq _) (cut_nn hq ..) (cf_nn hp _)

theorem joint_drop (hp : 0 ≤ p) (hu : p ≤ 1) (hq : 0 ≤ q) (h : N ≤ n) :
    joint p q N (n+1) ≤ joint p q N n := by
  rw [joint,convolution,Finset.Nat.sum_antidiagonal_succ,
    show cut q N (n+1) = 0 by simp [cut,show ¬n+1 ≤ N by omega],mul_zero,zero_add]
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (cut_le hp hu _ _) (cut_nn hq ..)

theorem joint_zero (p q : ℝ) (h : 2*N < n) : joint p q N n = 0 := by
  unfold joint convolution
  apply sum_eq_zero
  intro i hi
  have := mem_antidiagonal.mp hi
  unfold cut
  split_ifs <;> first | omega | ring

theorem joint_diff (N n : ℕ) :
    joint (3/4) (3/4) N (n+1) - joint (3/4) (3/4) N n ≤ cf (1/2) (n+1) := by
  rcases le_or_gt N n with h|h
  · exact (sub_nonpos.mpr (joint_drop (by norm_num) (by norm_num) (by norm_num) h)).trans
      (cf_nn (by norm_num) _)
  have hi (k : ℕ) : cf (3/2) k = ((2:ℝ)*k+1)*cf (1/2) k := by
    induction k with
    | zero => norm_num [cf]
    | succ k ih =>
      rw [cf,cf,ih,Nat.cast_succ]; ring
  rw [joint_eq _ _ h,joint_eq _ _ h.le,show (3:ℝ)/4+3/4=3/2 by norm_num,hi,hi,
    Nat.cast_succ]
  linarith only [cf_succ (1/2) n]

end HHM.Walk
