module

public import Mirror.TransitionCost
public import Mirror.Passivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Approximate local stability of the effective spin state, with a uniform perturbative error and a separate inverse-temperature term. -/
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

variable {ω g c δ β : ℝ} (hr : Resolved K G.ω G.r c δ) (hw : 1 ≤ G.ω)
    (hb : 1024 ≤ β) (hg : 0 ≤ g) (hi : g ≤ 10^(-50:ℤ)) (hc : 1 ≤ β*g^2)
include hr hw hb hg hi hc

theorem replacement (e : E) :
    |G.avg g β (Bᵀ * lie (G.W e) B) + G.avg g β (Bᵀ * lie (G.ideal c δ e) B)|
      ≤ 10^(-30:ℤ) := by
  rw [← map_add,← Matrix.mul_add,← lie_both]
  apply G.defect_cold e hw hb hg hi hc
  · exact (product_le ((norm_tr _).le.trans b.short)
      (bracket_norm (G.defect_norm hr e) b.short)).trans (by norm_num)
  have ht : lie (G.defect c δ e) B * G.P e = lie (G.defect c δ e * G.P e) B := by
    rw [lie,lie,sub_mul,Matrix.mul_assoc,(b.pair e).symm.eq,← Matrix.mul_assoc,
      Matrix.mul_assoc B]
  unfold defect at ht
  rw [Matrix.mul_assoc,ht]
  exact (product_le ((norm_tr _).le.trans b.short)
    (bracket_norm (G.defect_close hr e) b.short)).trans (by norm_num)

variable [DecidableEq E]

theorem restored :
    |G.avg g β ((G.adjust g B)ᵀ * lie (G.ham g) (G.adjust g B)) -
      g^2 * ∑ e, G.avg g β (Bᵀ * lie (G.ideal c δ e) B)| ≤ 10^(-23:ℤ)*g^2 := by
  let μ := G.avg g β
  have h := G.law g β
  have hq := G.cold hw hb hg hc
  have he : |μ ((G.adjust g B)ᵀ * lie (G.ham g) (G.adjust g B)) -
      g^2 * (-(∑ e ∈ G.touch s, μ (Bᵀ * lie (G.W e) B)))| ≤ 10^(-28:ℤ)*g^2 := by
    simp only [G.adjust_exact b.fixed,map_add,map_sub,map_smul,smul_eq_mul]
    apply price_sum hg hi (b.first_error h hq) (b.mixed_error h (by positivity) hq)
      (b.hop_error h (by positivity) hq)
    exact (h.bound _).trans ((product_le ((norm_tr _).le.trans b.jerk_size)
      b.hop_bound).trans (by norm_num))
  have hf : |(-(∑ e ∈ G.touch s, μ (Bᵀ * lie (G.W e) B))) -
      ∑ e, μ (Bᵀ * lie (G.ideal c δ e) B)| ≤ 10^(-24:ℤ) := by
    have ht : (∑ e ∈ G.touch s, μ (Bᵀ * lie (G.ideal c δ e) B)) =
        ∑ e, μ (Bᵀ * lie (G.ideal c δ e) B) :=
      sum_subset (subset_univ _) fun e _ h => by rw [b.local_ideal c δ h,mul_zero,map_zero]
    rw [← ht,sub_eq_add_neg,← neg_add,abs_neg,← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ =>
      b.replacement hr hw hb hg hi hc e).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    norm_num
    linarith only [b.touch]
  have hh := mul_le_mul_of_nonneg_left hf (sq_nonneg g)
  rw [← abs_of_nonneg (sq_nonneg g),← abs_mul,mul_sub,abs_of_nonneg (sq_nonneg g)] at hh
  refine (abs_sub_le _ _ _).trans ((add_le_add he hh).trans ?_)
  norm_num
  linarith only [sq_nonneg g]

theorem stability (hl : 10^17 ≤ β*(c*g^2)) :
    -(10^(-14:ℤ))*c ≤ ∑ e, G.avg g β (Bᵀ * lie (G.ideal c δ e) B) := by
  have hp := local_minimum (G.ham_sym g) β (b.adjust_norm hg hi)
  have he := mul_le_mul_of_nonneg_left (abs_le.mp (b.restored hr hw hb hg hi hc)).2
    (by linarith : 0 ≤ β)
  have hh := mul_le_mul_of_nonneg_right hr.lo (by linarith : 0 ≤ β*g^2)
  apply le_of_mul_le_mul_left _ (by linarith : 0 < β*g^2)
  change -4 ≤ β * G.avg g β _ at hp
  norm_num at he ⊢
  linarith only [hh,hl,he,hp]

end Transition
end HHM.System
