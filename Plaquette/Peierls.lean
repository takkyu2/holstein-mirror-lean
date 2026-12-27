module

public import Plaquette.Laws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An elementary entropy bound from the scalar exponential tangent.
The trial may have support in an arbitrary subspace. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor


variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem diagonal_cap {K : Sq κ} (hK : K.IsSymm) {c : ℝ}
    (hc : ∀ i, level hK i ≤ c) (x : κ → ℝ) : x ⬝ᵥ (K *ᵥ x) ≤ c * (x ⬝ᵥ x) := by
  let y := (Q hK)ᵀ *ᵥ x
  have h : Q hK *ᵥ y = x := by unfold y; rw [mulVec_mulVec,unitR,one_mulVec]
  have he : y ⬝ᵥ (fourier hK K *ᵥ y) = x ⬝ᵥ (K *ᵥ x) := by
    rw [fourier,act,transpose_transpose,← mulVec_mulVec,h,← mulVec_mulVec,dotProduct_mulVec,
      ← mulVec_transpose,transpose_transpose,h]
  have hn : x ⬝ᵥ x = y ⬝ᵥ y := by
    rw [← h,dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,unitL,one_mulVec]
  rw [← he,hn,fourier_base,dotProduct,dotProduct,Finset.mul_sum]
  exact sum_le_sum fun i _ => by
    rw [mulVec_diagonal,mul_left_comm]
    exact mul_le_mul_of_nonneg_right (hc i) (mul_self_nonneg _)

theorem score_cap [Nonempty κ] {K : Sq κ} (hK : K.IsSymm) {μ : Sq κ →ₗ[ℝ] ℝ}
    (hm : Law μ) : Real.exp (μ K) ≤ (exp K).trace := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (level hK) univ_nonempty
  have hh := hm.cap (diagonal_cap hK fun j => hi j (mem_univ _))
  rw [← trace_fourier hK,fourier_exp,trace_diagonal]
  exact (Real.exp_le_exp.mpr hh).trans (single_le_sum (fun _ _ => (Real.exp_pos _).le) (mem_univ i))

end Lattice
end Plaquette
