module

public import Mirror.Cold
public import Plaquette.ProbeCalc
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Restoration of the exact transfer coefficient. The error can be
applied to a link or to its double commutator with two local probes. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

open Filter Topology
structure Resolved (K : ℕ) (ω r c δ : ℝ) : Prop where
  lo : 1/20 ≤ c
  hi : c ≤ 1
  lower : 1 ≤ δ
  upper : δ ≤ 8
  b : |boxCoeff ω r r K - c*δ| ≤ 10^(-40:ℤ)
  a : |boxCoeff ω r (-r) K - c| ≤ 10^(-40:ℤ)

theorem resolve {ω r : ℝ} (hw : 0 ≤ ω) (hc : 1/20 ≤ transfer ω r)
    (hd : 1 ≤ ratio ω r) (hl : ratio ω r ≤ 8) :
    ∀ᶠ K in atTop, Resolved K ω r (transfer ω r) (ratio ω r) := by
  have ha := box_limit ω r r hw
  have hb := box_limit ω r (-r) hw
  have he : backtrack ω r = transfer ω r * ratio ω r := by
    rw [ratio,mul_div_cancel₀ _ (by linarith : transfer ω r ≠ 0)]
  change Tendsto _ _ (𝓝 (backtrack ω r)) at ha
  rw [he] at ha
  filter_upwards [Metric.tendsto_nhds.mp ha _ (by norm_num : (0:ℝ) < 10^(-40:ℤ)),
    Metric.tendsto_nhds.mp hb _ (by norm_num : (0:ℝ) < 10^(-40:ℤ))] with K hk hk'
  rw [Real.dist_eq] at hk hk'
  exact ⟨hc,coeff_upper (r:=r) (s:=-r) hw,hd,hl,hk.le,hk'.le⟩

def ideal (c δ : ℝ) (e : E) :=
  (G.weight e)^2 • spin K (G.left e) (G.right e) (c*δ) c
def defect (c δ : ℝ) (e : E) := G.W e + G.ideal c δ e

omit [Fintype I] in
theorem weight_sq (e : E) : G.weight e ^ 2 ≤ 16 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (G.price e) 2
  rwa [sq_abs,show (4:ℝ)^2=16 by norm_num] at he

variable {c δ g β : ℝ} (hr : Resolved K G.ω G.r c δ) (e : E)
include hr

theorem defect_norm : ‖G.defect c δ e‖ ≤ 600 := by
  have hw : ‖G.W e‖ ≤ 256 := (product_le (product_le (short (G.P_proj e)) (G.T_norm e))
    (G.X_norm e)).trans (by norm_num)
  have hs : ‖G.ideal c δ e‖ ≤ 16 * 18 := by
    rw [ideal,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    apply mul_le_mul (G.weight_sq e) _ (norm_nonneg _) (by norm_num)
    refine (spin_norm ..).trans ?_
    rw [abs_mul,abs_of_nonneg (by linarith [hr.lo] : 0 ≤ c),
      abs_of_nonneg (by linarith [hr.lower] : 0 ≤ δ)]
    linarith only [hr.hi,mul_le_mul hr.hi hr.upper (by linarith [hr.lower]) zero_le_one]
  exact (plus_cap hw hs).trans (by norm_num)

theorem defect_close : ‖G.defect c δ e * G.P e‖ ≤ 10^(-36:ℤ) := by
  have hw : G.W e * G.P e = G.W e := by rw [W,Matrix.mul_assoc,G.XP]
  have he : G.eff e - G.ideal c δ e =
      G.weight e ^ 2 • spin K (G.left e) (G.right e) (G.B-c*δ) (G.C-c) := by
    rw [eff,ideal,← smul_sub,spin,spin,spin]; module
  have ht : ‖G.eff e - G.ideal c δ e‖ ≤ 10^(-36:ℤ) := by
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul (G.weight_sq e) (spin_norm ..) (norm_nonneg _) (by norm_num)).trans ?_
    have hb := hr.b
    have ha := hr.a
    norm_num [B,C] at hb ha ⊢
    linarith only [hb,ha]
  have hx := product_le ht (short (G.P_proj e))
  rw [sub_mul,G.W_eff,mul_one,sub_eq_add_neg,← neg_add,norm_neg] at hx
  rw [defect,add_mul,hw]
  exact hx

omit hr in
theorem defect_cold (hw : 1 ≤ G.ω) (hb : 1024 ≤ β) (hg : 0 ≤ g)
    (hi : g ≤ 10^(-50:ℤ)) (hc : 1 ≤ β*g^2)
    {A : Sq (States I K)} (h1 : ‖A‖ ≤ 3000) (h2 : ‖A * G.P e‖ ≤ 10^(-35:ℤ)) :
    |G.avg g β A| ≤ 10^(-30:ℤ) := by
  have h := G.law g β
  have hh := G.pair_cold h (by positivity) (G.cold hw hb hg hc) e
  have he := ((h.tail_right (G.P_proj e).compl A).trans
    (mul_le_mul hh h1 (norm_nonneg _) (by positivity)))
  have ht := (abs_add_le _ _).trans (add_le_add he ((h.bound _).trans h2))
  rw [← map_add,mul_sub,mul_one,sub_add_cancel] at ht
  refine ht.trans ?_
  norm_num at hi ⊢
  linarith only [hi]

end HHM.System
