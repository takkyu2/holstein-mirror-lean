module

public import Mirror.Price
public import Mirror.Resolved
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The variational comparison expressed entirely in equal-time
correlations of the exact thermal state. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

def score (μ : Sq (States I K) →ₗ[ℝ] ℝ) (δ : ℝ) (i j : I) : ℝ :=
  1 + δ * μ (axisZ i K * axisZ j K) - 2 * μ (axisX i K * axisX j K)

variable {c δ g β : ℝ} (hr : Resolved K G.ω G.r c δ) (hw : 1 ≤ G.ω)
    (hb : 1024 ≤ β) (hg : 0 ≤ g) (hi : g ≤ 10^(-50:ℤ)) (hc : 1 ≤ β*g^2)
include hr hw hb hg hi hc

theorem score_each (e : E) :
    c * (G.weight e ^ 2 * score (G.avg g β) δ (G.left e) (G.right e)) ≤
      G.excess (G.avg g β) e + 10^(-28:ℤ) := by
  have hv := G.defect_cold e hw hb hg hi hc ((G.defect_norm hr e).trans (by norm_num))
    ((G.defect_close hr e).trans (by norm_num))
  have he : |G.weight e ^ 2 * (G.B + G.C - (c*δ+c))| ≤ 10^(-30:ℤ) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),add_sub_add_comm]
    refine (mul_le_mul (G.weight_sq e) ((abs_add_le _ _).trans (add_le_add hr.b hr.a))
      (abs_nonneg _) (by norm_num)).trans ?_
    norm_num
  rw [defect,map_add,ideal,map_smul,spin,map_sub,map_smul,map_smul,zz,plane,map_sub,map_sub,
    (G.law g β).one,G.equator,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hv
  rw [score,excess,G.equator]
  have h₁ := (abs_le.mp hv).2
  have h₂ := (abs_le.mp he).1
  norm_num at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem score_total [DecidableEq E] (hl : 100 ≤ β*(c*g^2)) :
    (∑ e, G.weight e ^ 2 * score (G.avg g β) δ (G.left e) (G.right e)) ≤
      0.0101 * Fintype.card I := by
  have ht := sum_le_sum (s:=univ) fun e _ => G.score_each hr hw hb hg hi hc e
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at ht
  have hp : 0 ≤ β := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < β*(c*g^2) by linarith)
  have he : (Fintype.card E:ℝ) * 10^(-28:ℤ) + 10^(-20:ℤ) * Fintype.card I ≤
      (0.00009*c)*Fintype.card I := by
    have hh := mul_le_mul_of_nonneg_right hr.lo
      (by positivity : 0 ≤ (Fintype.card I:ℝ))
    norm_num
    linarith only [hh,G.edge_count,Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]
  have hv := G.trial_energy hw hb hg hi hc
  norm_num at ht he hv ⊢
  have hz : 0 ≤ β*g^2 := by positivity
  linarith only [mul_le_mul_of_nonneg_left ht hz,mul_le_mul_of_nonneg_left he hz,hv,
    mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (Fintype.card I:ℝ))]

end HHM.System
