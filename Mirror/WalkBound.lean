module

public import Mirror.Turn
public import Mirror.PathCount
public import Mirror.PolynomialWalk
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Diagonal and single step entries of the smearing weights, with no thermodynamic limit. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace HHM.Walk
set_option maxHeartbeats 700000
open Plaquette Plaquette.Tensor Plaquette.Crystal
variable {d n k : ℕ}

variable {N : ℕ}
theorem pair_range (a : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (2*N), a i = ∑ i ∈ range N, (a (2*i) + a (2*i+1)) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih,add_assoc]

theorem diagonal (x : Board d) (hd : 2*N+2 ≤ d) :
    pol d (2*N+2) (cf (1/2)) x x ≤ 1.32 := by
  simp only [pol,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,← Nat.mul_succ 2 N,pair_range]
  refine le_trans (sum_le_sum ?_) (even_sum (N+1))
  intro i hi
  have hh := mem_range.mp hi
  rw [origin_even x (by omega),origin_odd x (by omega),mul_zero,add_zero,evenFee]

theorem neighbor (x : Board d) (a : Fin 2) (hd : 2*N+2 ≤ d) :
    pol d (2*N+2) (cf (1/2)) x (step a x) ≤ 0.41 := by
  simp only [pol,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,← Nat.mul_succ 2 N,pair_range,adjacent]
  refine le_trans (sum_le_sum ?_) (odd_sum (N+1))
  intro i hi
  have hh := mem_range.mp hi
  rw [origin_odd x (by omega),show 2*i+1+1 = 2*(i+1) by omega,origin_even x (by omega),
    mul_zero,zero_add,oddFee]

def slow (d N : ℕ) := ker d N (1/4)
def pot (d N : ℕ) := ker d N (3/4)
def fast (d N : ℕ) := (1-P d) * pot d N

theorem slow_tr (d N : ℕ) : (slow d N)ᵀ = slow d N := ker_tr ..

theorem fast_tr (d N : ℕ) : (fast d N)ᵀ = fast d N := by
  rw [fast,pot,transpose_mul,transpose_sub,transpose_one,P_tr,ker_tr,mul_sub,sub_mul,
    mul_one,one_mul,(commute_P ..).eq]

theorem slow_upper (x y : Board d) (N : ℕ) :
    (slow d N * slow d N) x y ≤ pol d (2*N+2) (cf (1/2)) x y := by
  rw [slow,ker_mul]
  simp only [pol,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [sum_range_succ (n:=2*N+1)]
  refine le_add_of_le_of_nonneg (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_
    (walk_nn ..)) (mul_nonneg (cf_nn (by norm_num) _) (walk_nn ..))
  rw [← show (1:ℝ)/4+1/4=1/2 by norm_num]
  exact joint_le (by norm_num) (by norm_num) _ _

theorem fast_upper (x : Board d) (N : ℕ) :
    (fast d N * pot d N) x x ≤ pol d (2*N+2) (cf (1/2)) x x := by
  have ha : joint (3/4) (3/4) N 0 = 1 := by rw [joint_eq _ _ (Nat.zero_le _),cf_zero]
  rw [fast,pot,mul_assoc,ker_mul,pol_diff _ _ _ ha (joint_zero _ _ (by omega)),pol,
    sum_range_succ' (n:=2*N+1)]
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,cf_zero,pow_zero,
    one_apply_eq,one_mul]
  rw [add_comm]
  exact add_le_add_left (sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (joint_diff ..)
    (walk_nn ..)) _

theorem potential (x : Board d) (N : ℕ) :
    lap (fun y => pot d N x y/4) = fast d N x := by
  rw [lap_row,show (pot d N)ᵀ = pot d N from ker_tr ..,← fast,fast_tr]

theorem fast_cost (x : Board d) (hd : 2*N+2 ≤ d) :
    dir (fun y => pot d N x y/4) (fun y => pot d N x y/4) ≤ 0.33 := by
  rw [← lap_apply,potential]
  have he := (fast_upper x N).trans (diagonal x hd)
  have hs (y : Board d) : pot d N y x = pot d N x y := by
    change (pot d N)ᵀ x y = _
    rw [pot,ker_tr]
  rw [Matrix.mul_apply] at he
  simp only [hs] at he
  simp only [← mul_div_assoc,← Finset.sum_div]
  linarith only [he]

end HHM.Walk
