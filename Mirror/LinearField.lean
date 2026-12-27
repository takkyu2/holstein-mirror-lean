module

public import Mirror.Consistent
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Closure under linear combinations and taking adjoints. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
namespace HHM.Full

namespace Tower.MatrixField
variable {M : ℕ → Type} {Ω : Type} {T : Tower M Ω}
  {A B : ∀ k, Sq (M k)}

theorem plus (a : T.MatrixField A) (b : T.MatrixField B) :
    T.MatrixField (fun k => A k + B k) := by
  intro k l h
  ext i j
  simp only [submatrix_apply,Matrix.add_apply,T.entries a h,T.entries b h]

theorem scale (w : ℝ) (a : T.MatrixField A) :
    T.MatrixField (fun k => w • A k) := by
  intro k l h
  ext i j
  simp only [submatrix_apply,Matrix.smul_apply,T.entries a h]

theorem tr (a : T.MatrixField A) :
    T.MatrixField (fun k => (A k)ᵀ) := by
  intro k l h
  rw [← transpose_submatrix,a h]

theorem sum {ι : Type} (s : Finset ι) (F : ∀ k, ι → Sq (M k))
    (ha : ∀ i ∈ s, T.MatrixField (fun k => F k i)) :
    T.MatrixField (fun k => ∑ i ∈ s, F k i) := by
  intro k l h
  ext i j
  simp only [submatrix_apply,Matrix.sum_apply]
  exact sum_congr rfl fun x hx => T.entries (ha x hx) h i j

end Tower.MatrixField
end HHM.Full
