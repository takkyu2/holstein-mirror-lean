module

public import Mirror.Rising
public import Mirror.Compression
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Increasing finite subspaces inside the full countable basis. The
heat vectors converge strongly in the Hilbert space of kernels. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
namespace HHM.Full

structure Tower (M : ℕ → Type) (Ω : Type) where
  loc : ∀ k, M k ↪ Ω
  more : ∀ {k l : ℕ}, k ≤ l → M k ↪ M l
  agree : ∀ {k l : ℕ} (h : k ≤ l) (i : M k), loc l (more h i) = loc k i
  cover : ∀ x, ∃ k i, loc k i = x

namespace Tower
variable {M : ℕ → Type} {Ω : Type} (T : Tower M Ω)

def MatrixField (T : Tower M Ω) (B : ∀ k, Sq (M k)) : Prop :=
  ∀ ⦃k l : ℕ⦄ (h : k ≤ l), (B l).submatrix (T.more h) (T.more h) = B k

variable [DecidableEq Ω] [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]

def lifted (H : ∀ k, Sq (M k)) (t : ℝ) (k : ℕ) :=
  put (T.loc k) (heat (H k) t)

theorem lifted_norm {H : ∀ k, Sq (M k)} (h : ∀ k, (H k).IsSymm) (t : ℝ) (k : ℕ) :
    ‖T.lifted H t k‖^2 = partition (H k) (t+t) := by
  rw [lifted,put_norm,heat_tr,(h k).eq,partition,heat_add]

theorem lifted_rising {H : ∀ k, Sq (M k)} (h : ∀ k, (H k).IsSymm)
    (hc : T.MatrixField H) (t : ℝ) :
    Rising (T.lifted H t) := by
  intro i j hij
  rw [T.lifted_norm h,lifted,lifted,put_nested _ _ (T.more hij) (T.agree hij)]
  exact overlap (h i) (h j) _ (hc hij) t

theorem lifted_converges {H : ∀ k, Sq (M k)} (h : ∀ k, (H k).IsSymm)
    (hc : T.MatrixField H) {t B : ℝ} (hb : ∀ k, partition (H k) (t+t) ≤ B) :
    ∃ u, Tendsto (T.lifted H t) atTop (𝓝 u) := by
  apply (T.lifted_rising h hc t).converges (B:=B)
  intro k
  rw [T.lifted_norm h]; exact hb k

theorem partitions {H : ∀ k, Sq (M k)} (h : ∀ k, (H k).IsSymm) {t : ℝ}
    {u : HS Ω} (hu : Tendsto (T.lifted H t) atTop (𝓝 u)) :
    Tendsto (fun k => partition (H k) (t+t)) atTop (𝓝 (‖u‖^2)) := by
  simpa only [T.lifted_norm h] using hu.norm.pow 2

theorem nonzero [∀ k, Nonempty (M k)] {H : ∀ k, Sq (M k)} (h : ∀ k, (H k).IsSymm)
    (hc : T.MatrixField H) {t : ℝ} {u : HS Ω} (hu : Tendsto (T.lifted H t) atTop (𝓝 u)) :
    0 < ‖u‖^2 := by
  have hp := (T.lifted_rising h hc t).mono
  have he := ge_of_tendsto (hu.norm.pow 2) (Eventually.of_forall (fun k => hp (Nat.zero_le k)))
  change ‖T.lifted H t 0‖^2 ≤ ‖u‖^2 at he
  rw [T.lifted_norm h] at he
  exact (Plaquette.Lattice.Time.positive (h 0) _).trans_le he

end Tower
end HHM.Full
