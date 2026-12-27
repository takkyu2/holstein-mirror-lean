module

public import Mirror.SpinReset
public import Mirror.TwoRoutes
public import Plaquette.HeatGap
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Compressed Euler factors and the budget for revealing one more occupation. The time mesh may depend on the whole finite matrix. -/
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
variable {E : Type} [Fintype E] (G : System I E K) {t T ε δ : ℝ}

def margin (T : ℝ) := 1/2 - 16*T

def chargeCost (δ T q : ℝ) (s : Finset (Spin I)) :=
  1 - δ * (margin T * |q| + 8*T*s.card)

def advance (t ε δ : ℝ) : Sq (States I K) :=
  1 - δ • (G.ham t - ε • 1)

def vertical (t ε δ T q : ℝ) (s : Finset (Spin I)) : Piece (Spin I) (States I K) :=
  ⟨mask K s * advance G t ε δ * mask K s,s,s,chargeCost δ T q s,
    3*Fintype.card (Spin I) + 1 - s.card⟩

def valid (t ε δ T q : ℝ) (a : Piece (Spin I) (States I K)) :=
  Passive flags polarity a ∨ ∃ s, a = vertical G t ε δ T q s

structure Mesh (t ε δ T q : ℝ) : Prop where
  cost : Budget G t T
  low : Lower (G.ham t) ε
  pos : 0 ≤ T
  gap : 0 ≤ margin T
  step : 0 < δ
  small : δ * (margin T * |q| + 8*T*Fintype.card (Spin I) + ‖G.ham t - ε • 1‖) ≤ 1

variable {G} {q : ℝ}
theorem advance_sym (G : System I E K) (t ε δ : ℝ) :
    (advance G t ε δ).IsSymm := by
  rw [IsSymm,advance,transpose_sub,transpose_smul,transpose_sub,transpose_smul,transpose_one,
    (G.ham_sym t).eq]

theorem vertical_tr (s : Finset (Spin I)) :
    flipPiece (vertical G t ε δ T q s) = vertical G t ε δ T q s := by
  simp only [flipPiece,vertical,transpose_mul,(mask_proj ..).symm.eq,(advance_sym ..).eq,
    Matrix.mul_assoc]

theorem valid_tr (a) (h : valid G t ε δ T q a) : valid G t ε δ T q (flipPiece a) := by
  rcases h with h|⟨s,rfl⟩
  · exact Or.inl h.tr
  exact Or.inr ⟨s,vertical_tr s⟩

theorem bound_sym {B : Type} [Fintype B] [DecidableEq B] [Nonempty B] {M : Sq B}
    {c : ℝ} (hm : M.IsSymm) (hc : 0 ≤ c)
    (h : ∀ z, 0 ≤ z ⬝ᵥ (M *ᵥ z) ∧ z ⬝ᵥ (M *ᵥ z) ≤ c * (z ⬝ᵥ z)) : ‖M‖ ≤ c := by
  apply (Time.change_basis hm M).trans
  rw [fourier_base,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg hc]
  intro i
  have hi := h (mode hm i)
  rw [mode_eigen,dotProduct_smul,smul_eq_mul,mode_norm,mul_one,mul_one] at hi
  rw [Real.norm_eq_abs,abs_of_nonneg hi.1]
  exact hi.2

namespace Mesh
variable (h : Mesh G t ε δ T q)
include h

theorem nonneg (s : Finset (Spin I)) : 0 ≤ chargeCost δ T q s := by
  rw [chargeCost,sub_nonneg]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ h.step.le) h.small
  apply le_add_of_le_of_nonneg _ (norm_nonneg _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_univ s)
    (mul_nonneg (by norm_num) h.pos))

theorem positive (v : States I K → ℝ) : 0 ≤ v ⬝ᵥ (advance G t ε δ *ᵥ v) := by
  have ha : δ * ‖G.ham t - ε • 1‖ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (add_nonneg (mul_nonneg h.gap (abs_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) h.pos) (Nat.cast_nonneg _)))) h.step.le) h.small
  rw [advance,sub_mulVec,one_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,sub_nonneg]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_form _ _)) h.step.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (quad_self _) ha

theorem vertical_bound (s : Finset (Spin I)) (hs : total polarity s = q) :
    ‖(vertical G t ε δ T q s).op‖ ≤ chargeCost δ T q s := by
  have ha := h.nonneg s
  apply bound_sym _ ha
  · intro z
    let v := mask K s *ᵥ z
    have hv : ∀ x ∈ s, mark K x *ᵥ v = v := fun x hx => by
      unfold v; rw [mulVec_mulVec,mask_mem hx]
    have he := occupancy_cost G h.cost h.low s v hv
    have hm : v ⬝ᵥ v ≤ z ⬝ᵥ z := by
      unfold v; rw [← gram_quad,(mask_proj ..).square]; exact (mask_proj ..).le z
    change 0 ≤ z ⬝ᵥ ((mask K s * advance G t ε δ * mask K s) *ᵥ z) ∧ _
    simp only [vertical,← mulVec_mulVec,dotProduct_mulVec z (mask K s),
      ← mulVec_transpose,(mask_proj K s).symm.eq]
    refine ⟨h.positive v,?_⟩
    apply le_trans _ (mul_le_mul_of_nonneg_left hm ha)
    change v ⬝ᵥ (advance G t ε δ *ᵥ v) ≤ _
    have hb : margin T * |q| + 8*T*s.card ≤ (1/2 - 8*T)*s.card := by
      have hh := mul_le_mul_of_nonneg_left (hs ▸ single_abs s : |q| ≤ (s.card:ℝ)) h.gap
      unfold margin at *
      linarith only [hh]
    rw [chargeCost,advance,sub_mulVec,one_mulVec,smul_mulVec,sub_mulVec,
      smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,dotProduct_sub,
      dotProduct_smul,smul_eq_mul,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left he h.step.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (quad_self v)) h.step.le]
  simp only [vertical,IsSymm,transpose_mul,(mask_proj ..).symm.eq,(advance_sym ..).eq,
    Matrix.mul_assoc]

end Mesh
end HHM.Strand
