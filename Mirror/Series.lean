module

public import Mirror.Fraction
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A pair of uniform bounds for the half-power Green function and its nearest-neighbor entry. The proof of the tail uses a rational majorant. -/
@[expose] public section
noncomputable section
open Finset Real
namespace HHM.Walk
set_option maxHeartbeats 700000

theorem central (n : ℕ) : (3*(n:ℝ)+1)*cf (1/2) n ^ 2 ≤ 1 := by
  induction n with
  | zero => norm_num [cf]
  | succ n ih =>
    rw [cf,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),Nat.cast_succ]
    have hh := mul_le_mul_of_nonneg_left ih (sq_nonneg ((n:ℝ)+1))
    nlinarith only [hh,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg (cf (1/2) n))]

def tail (n : ℕ) := 0.32 / √(n:ℝ)

theorem cost {k n : ℕ} (hn : 5 ≤ n) (hk : 2*n ≤ k+1) :
    cf (1/2) k * cf (1/2) n ^ 2 ≤ tail n - tail (n+1) := by
  have hl : (5:ℝ) ≤ n := by exact_mod_cast hn
  have ht : (2:ℝ)*n ≤ k+1 := by exact_mod_cast hk
  have hp : (0:ℝ) < n := by linarith
  have hs : 0 < √(n:ℝ) := by positivity
  have hi : 0 < √((n:ℝ)+1) := by positivity
  have h1 := sq_sqrt hp.le
  have h2 := sq_sqrt (by positivity : 0 ≤ (n:ℝ)+1)
  have h3 : √(n:ℝ) ≤ √((n:ℝ)+1) := sqrt_le_sqrt (by linarith)
  have he : 2*((n:ℝ)+1)*√(n:ℝ)*cf (1/2) k ≤ 0.32*(3*(n:ℝ)+1) := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ = 4*((n:ℝ)+1)^2*n*cf (1/2) k ^ 2 := by rw [mul_pow,mul_pow,h1]; ring
      _ ≤ (0.32*(3*(n:ℝ)+1))^2 * ((3*(k:ℝ)+1)*cf (1/2) k^2) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h := mul_le_mul_of_nonneg_left ht (sq_nonneg (0.32*(3*(n:ℝ)+1)))
        have hy : (0:ℝ) ≤ n-5 := by linarith
        linarith only [h,hy,sq_nonneg ((n:ℝ)-5),pow_nonneg hy 3]
      _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) (central k)
  have hg := mul_le_mul he (central n) (by have := cf_nn (by norm_num : (0:ℝ) ≤ 1/2) k; positivity)
    (by positivity)
  have hq : √(n:ℝ)*√((n:ℝ)+1)*(√(n:ℝ)+√((n:ℝ)+1)) ≤ 2*((n:ℝ)+1)*√(n:ℝ) := by
    have ht' := mul_le_mul_of_nonneg_left h3 (mul_pos hs hi).le
    linarith only [ht',congrArg (fun x => √(n:ℝ)*x) h2]
  have hh : √(n:ℝ)*√((n:ℝ)+1)*(√(n:ℝ)+√((n:ℝ)+1)) *
      (cf (1/2) k * cf (1/2) n ^ 2) ≤ 0.32 := by
    refine (mul_le_mul_of_nonneg_right hq
      (mul_nonneg (cf_nn (by norm_num) _) (sq_nonneg _))).trans ?_
    exact le_of_mul_le_mul_left (by linarith only [hg]) (by positivity : 0 < 3*(n:ℝ)+1)
  unfold tail
  rw [Nat.cast_succ]
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hs hi) (add_pos hs hi))
  refine hh.trans_eq ?_
  field_simp
  linarith only [h1,h2]

def evenFee (n : ℕ) := cf (1/2) (2*n) * cf (1/2) n ^ 2
def oddFee (n : ℕ) := cf (1/2) (2*n+1) * cf (1/2) (n+1) ^ 2

theorem bound_fee {a : ℕ → ℝ} {b : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hi : (∑ n ∈ range 5, a n) + 0.144 ≤ b)
    (ht : ∀ n, 5 ≤ n → a n ≤ tail n - tail (n+1)) (N : ℕ) :
    ∑ n ∈ range N, a n ≤ b := by
  rcases le_total N 5 with h|h
  · exact (sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => ha _).trans (by linarith)
  have hh : (∑ n ∈ range N, a n) + tail N ≤ b := by
    induction N, h using Nat.le_induction with
    | base =>
      have : tail 5 ≤ 0.144 := by
        rw [tail,div_le_iff₀ (by positivity)]
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow,sq_sqrt (by positivity)]
        norm_num
      linarith
    | succ n h ih => rw [sum_range_succ]; linarith only [ih,ht n h]
  have h0 : 0 ≤ tail N := by unfold tail; positivity
  linarith only [hh,h0]

theorem even_sum (N : ℕ) : ∑ n ∈ range N, evenFee n ≤ 1.32 := by
  apply bound_fee
  · exact fun n => mul_nonneg (cf_nn (by norm_num) (2*n)) (sq_nonneg _)
  · norm_num [sum_range_succ,evenFee,cf]
  · exact fun n hn => cost hn (by omega)

theorem odd_sum (N : ℕ) : ∑ n ∈ range N, oddFee n ≤ 0.41 := by
  apply bound_fee
  · exact fun _ => mul_nonneg (cf_nn (by norm_num) _) (sq_nonneg _)
  · norm_num [sum_range_succ,oddFee,cf]
  · intro n hn
    have h := cf_le (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) n
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cf_nn (by norm_num) _) h 2)
      (cf_nn (by norm_num : (0:ℝ) ≤ 1/2) (2*n+1))).trans (cost hn (by omega))

end HHM.Walk
