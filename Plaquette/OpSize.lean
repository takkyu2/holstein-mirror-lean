module

public import Plaquette.Forms
public import Plaquette.TwoBody
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Local estimates use the Hilbert-space operator norm. Constants
are uniform in the size of the complement. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor


variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem norm_tr (X : Sq κ) : ‖Xᵀ‖ = ‖X‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial,Matrix.l2_opNorm_conjTranspose]

theorem gram_norm (X : Sq κ) : ‖Xᵀ * X‖ = ‖X‖ ^ 2 := by
  rw [← conjTranspose_eq_transpose_of_trivial,Matrix.l2_opNorm_conjTranspose_mul_self,sq]

theorem short {A : Sq κ} (ha : Projection A) : ‖A‖ ≤ 1 := by
  have he := gram_norm A
  rw [ha.square] at he
  nlinarith

theorem product_le {A B : Sq κ} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A*B‖ ≤ a*b := (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem plus_cap {A B : Sq κ} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A+B‖ ≤ a+b := (norm_add_le _ _).trans (add_le_add ha hb)

theorem minus_cap {A B : Sq κ} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A-B‖ ≤ a+b := (norm_sub_le _ _).trans (add_le_add ha hb)

theorem sum_norm {ι : Type} [Fintype ι] {f : ι → Sq κ} {a : ℝ}
    (h : ∀ i, ‖f i‖ ≤ a) : ‖∑ i, f i‖ ≤ Fintype.card ι * a := by
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum (s := univ) (fun i _ => h i)


end Lattice
end Plaquette
