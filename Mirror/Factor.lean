module

public import Mirror.High
public import Plaquette.Entropy
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact trace factorization for a detached oscillator with its
electronic states. The error estimate uses the geometric tail, not its rank. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

open Time
variable {x : I} {R : Sq (States I K)}

def dim (K : ℕ) : ℝ := 4 * (K+1)
theorem dim_pos (K : ℕ) : 0 < dim K := by unfold dim; positivity

theorem skip_trace (h : Skip x R) (i j : Fin 4) (n m : Ph K) :
    (R * u x i j n m).trace =
      if i = j ∧ n = m then (R * u x 0 0 (0:Ph K) 0).trace else 0 := by
  have he : u x i j n m = u x i 0 n 0 * u x 0 j 0 m := by simp [u_mul]
  have hc : Commute R (u x 0 j 0 m) := h ..
  conv_lhs => rw [he,← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,hc.symm.eq,
    Matrix.mul_assoc,u_mul]
  simp only [@eq_comm _ j i,@eq_comm _ m n]
  split <;> simp

theorem dim_trace (h : Skip x R) :
    dim K * (R * u x 0 0 (0:Ph K) 0).trace = R.trace := by
  conv_rhs => rw [← mul_one R,← u_sum x K]
  simp only [Finset.mul_sum,trace_sum]
  have he : (∑ _i : Fin 4, ∑ _n : Ph K, (R * u x 0 0 (0:Ph K) 0).trace) =
      dim K * (R * u x 0 0 (0:Ph K) 0).trace := by
    simp [dim,mul_assoc]
  rw [← he]
  exact sum_congr rfl fun i _ => sum_congr rfl fun n _ => by
    rw [skip_trace h i i n n,ite_eq_left ⟨rfl,rfl⟩]

theorem skip_weight (h : Skip x R) (i : Fin 4) (n : Ph K) :
    (R * u x i i n n).trace = R.trace / dim K := by
  rw [skip_trace h,ite_eq_left ⟨rfl,rfl⟩,eq_div_iff (dim_pos K).ne',mul_comm]
  exact dim_trace h

def part (K : ℕ) (ω t : ℝ) := ∑ i, ∑ n : Ph K, Real.exp (-t * energy ω i n)

theorem part_eq (K : ℕ) (ω t : ℝ) :
    part K ω t = 2 + ∑ i, ∑ n : Ph K, leak ω t i n := by
  have he (i : Fin 4) (n : Ph K) : Real.exp (-t * energy ω i n) =
      (if (i=0 ∨ i=3) ∧ n=0 then 1 else 0) + leak ω t i n := by
    by_cases h : (i=0 ∨ i=3) ∧ n=0
    · rcases h with ⟨hi,rfl⟩
      simp [energy,fee,hi,leak,hot]
    simp [h,leak,hot]
  rw [part]
  simp only [he,sum_add_distrib]
  congr 1
  have ha : (univ.filter (fun n : Ph K => n = 0)) = {0} := by ext n; simp
  norm_num [Fin.sum_univ_succ,ha]

theorem part_lower (K : ℕ) (ω t : ℝ) : 2 ≤ part K ω t := by
  rw [part_eq]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => sum_nonneg fun n _ => leak_pos ω t i n)

theorem part_upper (K : ℕ) {ω t : ℝ} (hw : 1 ≤ ω) (ht : 512 ≤ t) :
    part K ω t ≤ Real.exp 1 := by
  rw [part_eq]
  have hh := leak_sum hw ht K
  norm_num at hh
  linarith only [Real.exp_one_gt_d9,hh]

theorem detached_trace (h : Skip x R) (ω t : ℝ) :
    (R * heat (siteHam K ω x) t).trace = part K ω t * (R.trace / dim K) := by
  simp only [heat_spectral,Finset.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,
    skip_weight h,part,Finset.sum_mul]

theorem free_trace (h : Skip x R) (ω t a : ℝ) :
    partition (R + a • siteHam K ω x) t = part K ω (t*a) * (partition R t / dim K) := by
  have he : heat (a • siteHam K ω x) t = heat (siteHam K ω x) (t*a) := by
    rw [heat,heat,smul_smul,neg_mul]
  rw [partition,heat_shift ((h.site ω).smul_right a),he,detached_trace (h.warm _)]
  rfl

end HHM.System
