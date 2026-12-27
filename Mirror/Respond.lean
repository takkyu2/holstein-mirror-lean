module

public import Mirror.Virial
public import Mirror.Score
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The physical double commutator in terms of the limiting exchange.
Only edges touching the source contribute to the cutoff error. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

variable {c δ g β : ℝ} {s t : Finset I}

def response (c δ : ℝ) (s t : Finset I) (e : E) :=
  lie (G.pole t) (lie (G.ideal c δ e) (G.pole s))

theorem on_ideal (c δ : ℝ) (e : E) : G.On (G.ends e) (G.ideal c δ e) := by
  intro i hi
  rw [Net.at_end,not_or] at hi
  exact ((((off_Z hi.1).mul (off_Z hi.2)).sub (Skip.one _)).scale _ |>.sub
    ((((off_X hi.1).mul (off_X hi.2)).sub ((off_Y hi.1).mul (off_Y hi.2))).scale _)).scale _

theorem response_local (c δ : ℝ) (s t : Finset I) (e : E) :
    G.response c δ s t e =
      lie (G.pole (t ∩ G.ends e)) (lie (G.ideal c δ e) (G.pole (s ∩ G.ends e))) := by
  rw [response,((G.on_ideal c δ e).inner_pole s).pole_local,(G.on_ideal c δ e).local_pole s]

theorem response_on (c δ : ℝ) (s t : Finset I) {e : E} (he : e ∉ G.touch s) :
    G.response c δ s t e = 0 := by
  rw [Net.in_touch,not_or] at he
  have hh : s ∩ G.ends e = ∅ := by
    ext i
    simp only [mem_inter,Net.at_end,notMem_empty,iff_false]
    rintro ⟨hi,rfl|rfl⟩
    · exact he.1 hi
    exact he.2 hi
  rw [G.response_local,hh,show G.pole ∅ = 0 by rw [pole,sum_empty],lie_zero,lie_zero]

theorem bracket_right {A B P : Sq (States I K)} (h : Commute P A) :
    lie A B * P = lie A (B * P) := by
  rw [lie,lie,sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,h.symm.eq,Matrix.mul_assoc]

variable (hr : Resolved K G.ω G.r c δ) (hw : 1 ≤ G.ω)
    (hb : 1024 ≤ β) (hg : 0 ≤ g) (hi : g ≤ 10^(-50:ℤ)) (hc : 1 ≤ β*g^2)
include hr hw hb hg hi hc

theorem respond_one (s t : Finset I) (e : E) :
    |G.avg g β (G.coCost s t e) - G.avg g β (G.response c δ s t e)| ≤ 10^(-30:ℤ) := by
  rw [← map_sub,G.coCost_local,G.response_local,lie_flip (G.ideal _ _ e),neg_lie,
    sub_neg_eq_add,← lie_add,← lie_add]
  apply G.defect_cold e hw hb hg hi hc
  · exact (bracket_norm (G.shade_norm t e) (bracket_norm (G.shade_norm s e)
      (G.defect_norm hr e))).trans (by norm_num)
  rw [bracket_right (G.pair_pole e _),bracket_right (G.pair_pole e _)]
  exact (bracket_norm (G.shade_norm t e) (bracket_norm (G.shade_norm s e)
    (G.defect_close hr e))).trans (by norm_num)

variable [DecidableEq E]
theorem respond_sum (hs : s.card ≤ 64) (t : Finset I) :
    |(∑ e, G.avg g β (G.coCost s t e)) - ∑ e, G.avg g β (G.response c δ s t e)| ≤
      10^(-24:ℤ) := by
  have he : ∀ e ∈ univ, e ∉ G.touch s →
      G.avg g β (G.coCost s t e) - G.avg g β (G.response c δ s t e) = 0 := by
    intro e _ hh
    rw [G.coCost_on s t hh,G.response_on c δ s t hh,sub_self]
  rw [← sum_sub_distrib,← sum_subset (subset_univ _) he]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ =>
    G.respond_one hr hw hb hg hi hc s t e).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  norm_num
  linarith only [G.edge_cap hs]

theorem respond (hs : s.card ≤ 64) (ht : t.card ≤ 64) :
    |G.avg g β (lie (G.probe t g) (lie (G.ham g) (G.probe s g))) -
      g^2 * ∑ e, G.avg g β (G.response c δ s t e)| ≤ 10^(-20:ℤ)*g^2 := by
  have he := G.mixed_virial (G.law g β) hg hi (G.cold hw hb hg hc) hs ht
  have hd := G.respond_sum hr hw hb hg hi hc hs t
  have hh := mul_le_mul_of_nonneg_left hd (sq_nonneg g)
  rw [← abs_of_nonneg (sq_nonneg g),← abs_mul,mul_sub] at hh
  rw [abs_of_nonneg (sq_nonneg g)] at hh
  refine (abs_sub_le _ _ _).trans ((add_le_add he hh).trans ?_)
  norm_num
  linarith only [sq_nonneg g]

end HHM.System
