module

public import Plaquette.Rotate3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The remaining high-sector bonds are absorbed by the local gap.
This comparison holds in every normalized state. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor


variable {κ : Type} [Fintype κ] [DecidableEq κ]

def twistLaw (μ : Sq κ →ₗ[ℝ] ℝ) (U : Sq κ) : Sq κ →ₗ[ℝ] ℝ where
  toFun A := μ (U * A * Uᵀ)
  map_add' A B := by simp only [mul_add,add_mul,map_add]
  map_smul' r X := by simp only [Matrix.mul_smul,Matrix.smul_mul,map_smul,RingHom.id_apply]

theorem Law.unitary {μ : Sq κ →ₗ[ℝ] ℝ} (h : Law μ) {U : Sq κ} (hu : U * Uᵀ = 1) :
    Law (twistLaw μ U) where
  one := by change μ (U * 1 * Uᵀ) = 1; rw [mul_one,hu,h.one]
  tr := by
    intro X
    change μ (U * Xᵀ * Uᵀ) = μ (U * X * Uᵀ)
    rw [← h.tr,transpose_mul,transpose_mul,transpose_transpose,transpose_transpose,
      Matrix.mul_assoc]
  pos := by
    intro X hx
    change 0 ≤ μ (U * X * Uᵀ)
    apply h.pos
    intro y
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec y U,← mulVec_transpose]
    exact hx _

def rotated (μ : Sq κ →ₗ[ℝ] ℝ) (S : Sq κ) (g : ℝ) := twistLaw μ (exp (g • S))

theorem Law.rotated {μ : Sq κ →ₗ[ℝ] ℝ} (h : Law μ) {S : Sq κ} (hs : Sᵀ = -S) (g : ℝ) :
    Law (rotated μ S g) := by
  have ht := (rot_orth hs (-g)).2
  rw [neg_neg,(rot_orth hs g).1] at ht
  exact h.unitary ht

theorem rotated_apply (μ : Sq κ →ₗ[ℝ] ℝ) {S : Sq κ} (hs : Sᵀ = -S) (g : ℝ) (A : Sq κ) :
    rotated μ S g A = μ (rot S g A) := by
  rw [rot,(rot_orth hs g).1]
  rfl


end Lattice
end Plaquette
