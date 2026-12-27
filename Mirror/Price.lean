module

public import Mirror.Trial
public import Mirror.Reference
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Compare against the rotated pure state using a weighted thermal
reference instead of the dimension of the truncated many-body space. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

variable {μ : Sq (States I K) →ₗ[ℝ] ℝ} {g β : ℝ}

theorem compare (h : Law μ) (hw : 1 ≤ G.ω) (hb : 1024 ≤ β) (hg : 0 ≤ g)
    (hi : g ≤ 10^(-18:ℤ)) (hc : 1 ≤ β*g^2) :
    β * G.avg g β (G.ham g) ≤ β * μ (G.ham g) + 1.001 * Fintype.card I := by
  have he := weighted_trial ((G.ham_sym g).smul (-β)) (G.initial_sym.smul (-(512:ℝ)))
    h (G.ref_trace hw)
  change μ ((-β) • G.ham g) ≤ G.avg g β _ + _ at he
  rw [map_sub,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at he
  linarith only [he,G.entropy_cost hw hb hg hi hc]

variable [DecidableEq E]

def excess (μ : Sq (States I K) →ₗ[ℝ] ℝ) (e : E) :=
  (G.weight e)^2 * (G.B + G.C) - μ (G.W e)

theorem trial_energy (hw : 1 ≤ G.ω) (hb : 1024 ≤ β) (hg : 0 ≤ g)
    (hi : g ≤ 10^(-50:ℤ)) (hc : 1 ≤ β*g^2) :
    β*g^2 * (∑ e, G.excess (G.avg g β) e) ≤
      1.001 * Fintype.card I + β*g^2 * (10^(-20:ℤ)*Fintype.card I) := by
  obtain ⟨ν,hν,ha⟩ := trial I K
  have ht : g ≤ 10^(-18:ℤ) := hi.trans (by norm_num)
  have hl := G.energy_lower (G.law g β) hw (G.cold hw hb hg hc) hg ht
  have hu := G.compare (hν.rotated G.rotation_skew g) hw hb hg ht hc
  have hx := G.energy_upper hν ha hg
  have he : (Fintype.card E:ℝ) * 16000000000000*g ≤ 10^(-20:ℤ)*Fintype.card I := by
    norm_num at hi ⊢
    have hp : 0 ≤ (Fintype.card I : ℝ) := by positivity
    linarith only [hp,mul_le_mul G.edge_count hi hg
      (by positivity : 0 ≤ (Fintype.card I:ℝ)*128)]
  have hp : 0 ≤ β := by linarith
  simp only [excess,sum_sub_distrib,← map_sum]
  change β*g^2 * (_ - G.avg g β G.gain) ≤ _
  norm_num at he ⊢
  linarith only [hu,mul_le_mul_of_nonneg_left hl hp,mul_le_mul_of_nonneg_left hx hp,
    mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ β*g^2)]

end HHM.System
