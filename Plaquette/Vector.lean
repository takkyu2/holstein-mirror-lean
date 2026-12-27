module

public import Plaquette.Laws
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Real pure states. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Beads
open Tensor Plaquette.Lattice NormedSpace

variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
def line (x : κ → ℝ) : Sq κ →ₗ[ℝ] ℝ where
  toFun A := x ⬝ᵥ (A *ᵥ x)
  map_add' A B := by rw [add_mulVec,dotProduct_add]
  map_smul' r A := by rw [smul_mulVec,dotProduct_smul]; rfl

omit [DecidableEq κ] in
theorem line_trans (x : κ → ℝ) (A : Sq κ) :
    x ⬝ᵥ (Aᵀ *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
  rw [dotProduct_mulVec,← mulVec_transpose,transpose_transpose,dotProduct_comm]

def vector (x : κ → ℝ) := (x ⬝ᵥ x)⁻¹ • line x

theorem vector_law {x : κ → ℝ} (hx : x ≠ 0) : Law (vector x) := by
  constructor
  · change (x ⬝ᵥ x)⁻¹ * (x ⬝ᵥ ((1 : Sq κ) *ᵥ x)) = 1
    rw [one_mulVec,inv_mul_cancel₀ (mt dotProduct_self_eq_zero.mp hx)]
  · intro A
    exact congrArg ((x ⬝ᵥ x)⁻¹ * ·) (line_trans x A)
  intro A h
  exact mul_nonneg (inv_nonneg.mpr (quad_self x)) (h x)

theorem upper_form {A : Sq κ} {c : ℝ}
    (h : ∀ μ : Sq κ →ₗ[ℝ] ℝ, Law μ → μ A ≤ c) (x : κ → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ c * (x ⬝ᵥ x) := by
  by_cases hx : x = 0
  · simp [hx]
  have hp : 0 < x ⬝ᵥ x := lt_of_le_of_ne (quad_self x) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
  have hh : (x ⬝ᵥ x)⁻¹ * (x ⬝ᵥ (A *ᵥ x)) ≤ c := h _ (vector_law hx)
  rw [mul_comm]
  exact (inv_mul_le_iff₀ hp).mp hh

end Beads
end Plaquette
