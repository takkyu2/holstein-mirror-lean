module

public import Mirror.Powers
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Taking arbitrarily high powers excludes every low energy eigenvector from every costlier occupation coordinate. No thermodynamic or mesh limit is needed. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open scoped Kronecker
namespace HHM.Strand
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}

open Filter Topology
variable {B : Type} [Fintype B] [DecidableEq B] {U : Sq B} {ψ : B → ℝ} {a b : ℝ}

theorem row_vanish (j : B) (ha : 0 ≤ a) (hb : a < b) (h : U *ᵥ ψ = b • ψ)
    (hp : ∀ n : ℕ, ‖single j j (1:ℝ) * U^n‖ ≤ a^n) : ψ j = 0 := by
  have hpos : 0 < b := ha.trans_lt hb
  have he (n : ℕ) : U^n *ᵥ ψ = b^n • ψ := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',pow_succ',← mulVec_mulVec,ih,mulVec_smul,h,smul_smul,mul_comm b]
  have hh (n : ℕ) : (ψ j)^2 ≤ ((a/b)^n)^2 * (ψ ⬝ᵥ ψ) := by
    have hc := (norm_form _ ψ).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hp n) 2) (quad_self ψ))
    have hs : single j j (1:ℝ) *ᵥ ψ = Pi.single j (ψ j) := by
      funext k
      by_cases h' : k = j
      · subst k; simp [Matrix.mulVec,dotProduct,Matrix.single_apply]
      simp [Matrix.mulVec,dotProduct,h',Ne.symm h']
    rw [← mulVec_mulVec,he,mulVec_smul,hs,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,smul_eq_mul] at hc
    rw [show Pi.single j (ψ j) ⬝ᵥ Pi.single j (ψ j) = (ψ j)^2 by
      simp [dotProduct,Pi.single_apply,sq]] at hc
    rw [div_pow,div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact le_trans (by ring_nf; exact le_rfl) hc
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha hpos.le)
    ((div_lt_one hpos).mpr hb)
  have hh' := ge_of_tendsto (((ht.pow 2).mul_const (ψ ⬝ᵥ ψ))) (Eventually.of_forall hh)
  nlinarith only [hh']

variable {E : Type} [Fintype E] {G : System I E K} {t T ε δ : ℝ}

theorem gap_vector (ht : Budget G t T) (hT : 0 ≤ T) (hm : 0 ≤ margin T)
    (he : Lower (G.ham t) ε) {v : States I K → ℝ} {y : ℝ}
    (heig : G.ham t *ᵥ v = y • v) (j : States I K) (hi : v j ≠ 0) :
    ε + margin T * |singleSpin j| ≤ y := by
  let q := singleSpin j
  let D := margin T * |q| + 8*T*Fintype.card (Spin I) + ‖G.ham t - ε • 1‖
  have hd : 0 ≤ D := by unfold D; positivity
  let u := 1/(1+D)
  have hu : 0 < u := by unfold u; positivity
  have h : Mesh G t ε u T q := ⟨ht,he,hT,hm,hu,by
    change u * D ≤ 1
    rw [show u = _ from rfl,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith⟩
  have hx : 0 ≤ 1-u*(margin T*|q|) := by simpa [chargeCost] using h.nonneg ∅
  by_contra! hv
  apply hi
  refine row_vanish (U:=advance G t ε u) (b:=1-u*(y-ε)) j hx ?_ ?_ (h.powers j rfl)
  · change y < ε + margin T * |q| at hv
    linarith only [mul_lt_mul_of_pos_left hv hu]
  rw [advance,sub_mulVec,one_mulVec,smul_mulVec,sub_mulVec,heig,
    smul_mulVec,one_mulVec]
  module

end HHM.Strand
