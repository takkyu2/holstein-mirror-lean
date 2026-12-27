module

public import Mirror.Star
public import Mirror.Score
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Equal-time correlations used in the energy and response bounds.
The constraints below are consequences of the thermal Hamiltonian. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

def xx (μ : Sq (States I K) →ₗ[ℝ] ℝ) (x y : I) := μ (axisX x K * axisX y K)
def zz (μ : Sq (States I K) →ₗ[ℝ] ℝ) (x y : I) := μ (axisZ x K * axisZ y K)
def err : ℝ := 10^(-10:ℤ)

structure Control (μ : Sq (States I K) →ₗ[ℝ] ℝ) : Prop extends Law μ where
  same : ∀ x y, xx μ x y = -μ (axisY x K * axisY y K)
  holes : ∀ i, μ (1-evenP K i) ≤ err

theorem control {g β : ℝ} (hw : 1 ≤ G.ω) (hb : 1024 ≤ β)
    (hg : 0 ≤ g) (hi : g ≤ 10^(-50:ℤ)) (hc : 1 ≤ β*g^2) :
    Control (G.avg g β) := by
  refine ⟨G.law g β,G.equator g β,fun i => ?_⟩
  refine (even_le (G.law g β) i).trans ((G.cold hw hb hg hc i).trans ?_)
  norm_num [err] at hi ⊢
  linarith only [pow_le_pow_left₀ hg hi 2]

variable {μ : Sq (States I K) →ₗ[ℝ] ℝ}
namespace Control
variable (h : Control μ)
include h

theorem xx_sym (x y : I) : xx μ x y = xx μ y x := by
  rw [xx,xx,← h.tr,transpose_mul,axis_sym,axis_sym]
theorem zz_sym (x y : I) : zz μ x y = zz μ y x := by
  rw [zz,zz,← h.tr,transpose_mul,Z_tr,Z_tr]

theorem xx_abs (x y : I) : |xx μ x y| ≤ 1 :=
  (h.bound _).trans ((product_le (axis_norm ..) (axis_norm ..)).trans (by norm_num))
theorem zz_abs (x y : I) : |zz μ x y| ≤ 1 :=
  (h.bound _).trans ((product_le (Z_norm ..) (Z_norm ..)).trans (by norm_num))
theorem score_abs {δ : ℝ} (hl : 1 ≤ δ) (hu : δ ≤ 8) (x y : I) :
    |score μ δ x y| ≤ 11 := by
  have hh := abs_le.mp (h.zz_abs x y)
  have he := abs_le.mp (h.xx_abs x y)
  have hd : 0 ≤ δ := by linarith
  change |1 + δ * zz μ x y - 2 * xx μ x y| ≤ _
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_left hh.1 hd],
    by linarith [mul_le_mul_of_nonneg_left hh.2 hd]⟩

theorem score_sym (δ : ℝ) (x y : I) : score μ δ x y = score μ δ y x := by
  change 1 + δ * zz μ x y - 2 * xx μ x y = _
  rw [h.xx_sym,h.zz_sym]; rfl

theorem even_lower (i : I) : 1 - err ≤ xx μ i i := by
  have hh := h.holes i
  rw [map_sub,h.one,even_XX] at hh
  rw [xx]; linarith

theorem bell_lower {x y : I} (hne : x ≠ y) :
    2 - 2*err - 2*μ (bell K x y) ≤ score μ 1 x y := by
  have he := h.toLaw.proj_union (even_proj K x) (even_proj K y) (even_comm hne)
  rw [map_sub,h.one] at he
  have hh := congrArg μ (bell_axis K x y)
  rw [map_smul,smul_eq_mul,map_add,map_sub,map_sub] at hh
  have hs := h.same x y
  rw [xx] at hs
  rw [score]
  linarith only [he,h.holes x,h.holes y,hh,hs]

theorem star {α : Type} [Fintype α] [DecidableEq α] (i : I) (j : α → I)
    (hj : Function.Injective j) (hne : ∀ a, i ≠ j a) :
    -2 - 2*err*Fintype.card α ≤ ∑ a, score μ 1 i (j a) := by
  refine le_trans ?_ (sum_le_sum fun a _ => h.bell_lower (hne a))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,← Finset.mul_sum]
  linarith only [bell_star h.toLaw i j hj hne]

end Control

theorem same_diagonal (μ : Sq (States I K) →ₗ[ℝ] ℝ) (i : I) : zz μ i i = xx μ i i := by
  rw [xx,zz,← even_XX,even_ZZ]

end HHM.System
