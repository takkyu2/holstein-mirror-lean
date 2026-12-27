module

public import Plaquette.TimeCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Disjoint support and the first two steps of the commutator expansion. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor NormedSpace


section
variable {κ α : Type} [Fintype κ] (A B C : Sq κ)

theorem lie_first (s : Finset α) (f : α → Sq κ) :
    lie (∑ i ∈ s, f i) A = ∑ i ∈ s, lie (f i) A := by
  simp only [lie,Matrix.sum_mul,Matrix.mul_sum,Finset.sum_sub_distrib]

theorem lie_last (s : Finset α) (f : α → Sq κ) :
    lie A (∑ i ∈ s, f i) = ∑ i ∈ s, lie A (f i) := by
  simp only [lie,Matrix.sum_mul,Matrix.mul_sum,Finset.sum_sub_distrib]

theorem lie_eq_zero {A B : Sq κ} (h : Commute A B) : lie A B = 0 := sub_eq_zero.mpr h.eq
theorem lie_sub : lie A (B-C) = lie A B - lie A C := by
  simp only [lie,mul_sub,sub_mul]
  abel

theorem lie_add : lie A (B+C) = lie A B + lie A C := by
  simp only [lie,mul_add,add_mul]
  abel

theorem lie_smul (r : ℝ) : lie A (r • B) = r • lie A B := by
  rw [lie,lie,Matrix.smul_mul,Matrix.mul_smul,smul_sub]

theorem lie_scale (r : ℝ) : lie (r • A) B = r • lie A B := by
  rw [lie,lie,Matrix.smul_mul,Matrix.mul_smul,smul_sub]

theorem lie_norm [DecidableEq κ] : ‖lie A B‖ ≤ 2*‖A‖*‖B‖ :=
  (minus_cap (norm_mul_le A B) (norm_mul_le B A)).trans_eq (by ring)
end

section
variable {κ : Type} [Fintype κ] (A B C : Sq κ)

theorem lie_flip : lie A B = -lie B A := by rw [lie,lie,neg_sub]

theorem lie_mul : lie A (B*C) = lie A B * C + B * lie A C := by
  simp only [lie,sub_mul,mul_sub,Matrix.mul_assoc]
  abel

theorem lie_tr : (lie A B)ᵀ = -lie Aᵀ Bᵀ := by
  rw [lie,lie,transpose_sub,transpose_mul,transpose_mul,neg_sub]

theorem lie_both : lie (A+B) C = lie A C + lie B C := by
  simp only [lie,add_mul,mul_add]
  abel

theorem lie_diff : lie (A-B) C = lie A C - lie B C := by
  simp only [lie,sub_mul,mul_sub]
  abel

theorem lie_deriv : lie A (lie B C) = lie (lie A B) C + lie B (lie A C) := by
  simp only [lie,sub_mul,mul_sub,Matrix.mul_assoc]
  abel

theorem lie_zero : lie A 0 = 0 := by simp [lie]
theorem zero_lie : lie 0 A = 0 := by simp [lie]

end

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem ward {K N : Sq κ} (h : Commute K N) (B : Sq κ) : Gibbs.avg K (lie N B) = 0 := by
  have he : Commute (exp K) N := h.exp_left
  have hz : (exp K * lie N B).trace = 0 := by
    rw [lie,mul_sub,trace_sub,← Matrix.mul_assoc,he.eq,Matrix.mul_assoc,trace_mul_comm,
      Matrix.mul_assoc,sub_self]
  change (exp K * lie N B).trace / _ = _
  rw [hz,zero_div]

theorem Lie_U1 {K N X Y Z W : Sq κ} (h : Commute K N)
    (hx : lie N X = (2:ℝ) • Y) (hw : lie N W = (2:ℝ) • Z) :
    Gibbs.avg K (X*Z) = -Gibbs.avg K (Y*W) := by
  have he := ward h (X*W)
  rw [lie_mul,hx,hw,Matrix.smul_mul,Matrix.mul_smul,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul] at he
  linarith only [he]

omit [DecidableEq κ] in
theorem lie_one {I : Type} [Fintype I] {f : I → Sq κ} (i : I) (B : Sq κ)
    (hc : ∀ j, j ≠ i → Commute (f j) B) :
    lie (∑ j, f j) B = lie (f i) B := by
  classical
  rw [lie_first]
  exact sum_eq_single_of_mem i (mem_univ i) fun j _ hj => lie_eq_zero (hc j hj)

omit [DecidableEq κ] in
theorem lie_neg (A B : Sq κ) : lie (-A) B = - lie A B := by
  rw [lie,lie,neg_mul,mul_neg,neg_sub_neg,neg_sub]

omit [DecidableEq κ] in
theorem neg_lie (A B : Sq κ) : lie A (-B) = - lie A B := by
  rw [lie,lie,neg_mul,mul_neg,neg_sub_neg,neg_sub]


end Lattice
end Plaquette
