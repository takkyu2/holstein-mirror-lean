module

public import Mirror.Wander
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Convolution and first differences of truncated random-walk kernels. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace HHM.Walk
set_option maxHeartbeats 700000
open Plaquette Plaquette.Tensor Plaquette.Crystal
variable {d n k : ℕ}

variable {N : ℕ}

def pol (d b : ℕ) (a : ℕ → ℝ) : Sq (Board d) :=
  ∑ i ∈ range b, a i • (P d ^ i)

def ker (d N : ℕ) (p : ℝ) := pol d (N+1) (cut p N)

theorem pol_tr (d b : ℕ) (a : ℕ → ℝ) : (pol d b a)ᵀ = pol d b a := by
  simp only [pol,transpose_sum,transpose_smul,transpose_pow,P_tr]

theorem ker_tr (d N : ℕ) (p : ℝ) : (ker d N p)ᵀ = ker d N p := pol_tr ..

theorem commute_P (d N : ℕ) (p : ℝ) : Commute (ker d N p) (P d) := by
  unfold ker pol
  exact Commute.sum_left _ _ _ fun i _ => ((Commute.refl (P d)).pow_left i).smul_left (cut p N i)

theorem truncated (p q : ℝ) (N k : ℕ) :
    joint p q N k =
      ∑ i ∈ range (N+1), ∑ j ∈ range (N+1),
        if k = i+j then cut p N i * cut q N j else 0 := by
  rw [joint,convolution,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => cut p N i * cut q N j)]
  let s (i : ℕ) := ∑ j ∈ range (N+1),
    if k = i+j then cut p N i * cut q N j else 0
  have he (i : ℕ) (hi : i ∈ range (k+1)) : cut p N i * cut q N (k-i) = s i := by
    have : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    unfold s
    by_cases ht : k-i ≤ N
    · rw [sum_eq_single_of_mem (k-i) (mem_range.mpr (by omega)),
        ite_eq_left (by omega : k = i + (k-i))]
      intro j _ hj
      rw [ite_eq_right (by omega : ¬k=i+j)]
    · rw [show cut q N (k-i) = 0 by simp [cut,ht],mul_zero]
      exact (sum_eq_zero fun j hj => ite_eq_right (by have := mem_range.mp hj; omega)).symm
  rw [sum_congr rfl he]
  change ∑ i ∈ range (k+1), s i = ∑ i ∈ range (N+1), s i
  rcases le_total k N with h|h
  · refine sum_subset (range_mono (by omega)) ?_
    intro i _ hi
    rw [mem_range] at hi
    exact sum_eq_zero fun _ _ => ite_eq_right (by omega)
  · refine (sum_subset (range_mono (by omega)) ?_).symm
    intro i _ hi
    rw [mem_range] at hi
    simp [s,cut,show ¬i ≤ N by omega]

theorem ker_mul (d N : ℕ) (p q : ℝ) :
    ker d N p * ker d N q = pol d (2*N+1) (joint p q N) := by
  simp only [ker,pol,truncated,Finset.sum_smul,Finset.mul_sum,Finset.sum_mul,
    Matrix.smul_mul,Matrix.mul_smul,← pow_add,smul_smul]
  rw [sum_comm]
  simp only [mul_comm (cut q N _) (cut p N _)]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hi
  have := mem_range.mp hj
  rw [sum_eq_single_of_mem (i+j) (mem_range.mpr (by omega)),ite_eq_left rfl]
  intro k _ hk; rw [ite_eq_right hk,zero_smul]

theorem pol_diff (a : ℕ → ℝ) (d b : ℕ) (ha : a 0 = 1) (hb : a (b+1) = 0) :
    (1-P d)*pol d (b+1) a =
      1 + ∑ i ∈ range (b+1), (a (i+1)-a i) • (P d ^ (i+1)) := by
  have he : pol d (b+1) a = 1 + ∑ i ∈ range (b+1), a (i+1) • (P d ^ (i+1)) := by
    rw [pol,sum_range_succ',ha,pow_zero,one_smul,sum_range_succ,hb,zero_smul,add_zero,add_comm]
  rw [sub_mul,one_mul]
  conv_lhs => lhs; rw [he]
  simp only [pol,Finset.mul_sum,Matrix.mul_smul,← pow_succ',sub_smul,sum_sub_distrib,add_sub_assoc]

end HHM.Walk
