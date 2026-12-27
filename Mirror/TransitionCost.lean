module

public import Mirror.DisjointLinks
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Local errors in the Gibbs cost of the corrected transition. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

namespace Transition
variable {G} {s : Finset I} {B : Sq (States I K)} (b : G.Transition s B)
include b

variable {μ : Sq (States I K) →ₗ[ℝ] ℝ} {u : ℝ}
    (h : Law μ) (hu : 0 ≤ u) (hc : G.Cold μ u)

theorem unit_rate (e f : E) :
    ‖Bᵀ * lie (G.T f) (lie (G.S e) B)‖ ≤ 2048 :=
  (product_le ((norm_tr _).le.trans b.short)
    (bracket_norm (G.T_norm f) (bracket_norm (G.S_norm e) b.short))).trans (by norm_num)

variable [DecidableEq E]
include h hu hc

theorem one_step (e : E) :
    |(∑ f ∈ G.touch (G.ends e ∪ s), μ (Bᵀ * lie (G.T f) (lie (G.S e) B))) -
      μ (Bᵀ * lie (G.W e) B)| ≤ 5000000*u := by
  have he : e ∈ G.touch (G.ends e ∪ s) := by simp
  have hi : |μ (Bᵀ * lie (G.T e) (lie (G.S e) B)) -
      μ (Bᵀ * lie (G.W e) B)| ≤ 2*(2*u)*2048 := by
    have ht := h.tail_replace (G.P_proj e) (Bᵀ * lie (G.T e) (lie (G.S e) B))
    rw [b.repeat_link] at ht
    exact ht.trans (mul_le_mul (mul_le_mul_of_nonneg_left (G.pair_cold h hu hc e)
      (by norm_num)) (b.unit_rate ..) (norm_nonneg _) (by positivity))
  have hd (f : E) (hf : f ≠ e) : |μ (Bᵀ * lie (G.T f) (lie (G.S e) B))| ≤ 2*u*2048 := by
    obtain ⟨i,hi⟩ := b.distinct_links hf
    have hl : Real.sqrt (μ (1-Atom.P i K)) ≤ u := Real.sqrt_le_iff.mpr ⟨hu,hc i⟩
    exact (h.tail_miss (Atom.P_proj ..) hi).trans (mul_le_mul (mul_le_mul_of_nonneg_left hl
      (by norm_num)) (b.unit_rate ..) (norm_nonneg _) (by positivity))
  rw [← add_sum_erase _ _ he,add_sub_right_comm]
  refine (abs_add_le _ _).trans ((add_le_add hi ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun f hf => hd f (mem_erase.mp hf).1))).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hs : (((G.touch (G.ends e ∪ s)).erase e).card:ℝ) ≤ 1024 := by
    have ht := card_union_le (G.ends e) s
    rw [G.ends_card] at ht
    have he' : ((G.touch (G.ends e ∪ s)).erase e).card ≤ (G.ends e ∪ s).card * 256 :=
      card_erase_le.trans (G.touch_cap _)
    exact_mod_cast (show ((G.touch (G.ends e ∪ s)).erase e).card ≤ 1024 by
      linarith only [b.small,ht,he'])
  linarith only [mul_le_mul_of_nonneg_right hs hu,hu]

theorem hop_error :
    |μ (Bᵀ * lie G.hopping (G.jerk B)) +
      (-(∑ e ∈ G.touch s, μ (Bᵀ * lie (G.W e) B)))| ≤ 10000000000000*u := by
  rw [b.correction_sum,← sub_eq_add_neg,Finset.mul_sum,map_sum,← sum_sub_distrib]
  simp only [Finset.mul_sum,map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => b.one_step h hu hc e).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  linarith only [hu,mul_le_mul_of_nonneg_right b.touch hu]

omit hu in
theorem first_error :
    |μ (Bᵀ * lie G.remainder B)| ≤ 6400000*u^2 := by
  have ht (e : E) : |μ (Bᵀ * lie (G.R e) B)| ≤ 2*u^2*96 := by
    refine (h.tail_self (G.P_proj e).compl (b.no_first e)).trans ?_
    refine mul_le_mul ?_ ((product_le ((norm_tr _).le.trans b.short)
      (bracket_norm (G.R_norm e) b.short)).trans (by norm_num : (1:ℝ)*(2*48*1) ≤ 96))
      (norm_nonneg _) (by positivity)
    exact (G.q_pair h e).trans ((add_le_add (hc _) (hc _)).trans_eq (two_mul _).symm)
  rw [b.local_remainder,Finset.mul_sum,map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => ht e).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  linarith only [sq_nonneg u,mul_le_mul_of_nonneg_right b.touch (sq_nonneg u)]

theorem mixed_error :
    |μ ((G.jerk B)ᵀ * lie G.remainder B)| ≤ 60000000000000*u := by
  have ht (e : E) : |μ ((G.jerk B)ᵀ * lie (G.R e) B)| ≤ 2*(2*u)*(60000*(2*48*1)) := by
    refine (h.tail_miss (G.P_proj e) (b.no_first_mixed e)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (G.pair_cold h hu hc e) (by norm_num))
      (product_le ((norm_tr _).le.trans b.jerk_size) (bracket_norm (G.R_norm e) b.short))
      (norm_nonneg _) (by positivity)
  rw [b.local_remainder,Finset.mul_sum,map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => ht e).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  linarith only [hu,mul_le_mul_of_nonneg_right b.touch hu]

end Transition
end HHM.System
