module

public import Mirror.Basis
public import Mirror.LinearField
public import Mirror.Network
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Every hop uses two distinct oscillators. This condition is essential
when compressing the product of the two displacement matrices. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
open scoped Kronecker
namespace HHM.Full

open Tower
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
  {K L : ℕ} (ω r t : ℝ)

omit [DecidableEq I] in
theorem static (B : Op (Spin I)) :
    (fockTower I).MatrixField (fun k => B ⊗ₖ (1 : Sq (Baths I k))) := by
  intro k l h
  ext ⟨i,z⟩ ⟨j,w⟩
  change B i j * (1 : Sq (Baths I l)) (bathsLE I h z) (bathsLE I h w) =
    B i j * (1 : Sq (Baths I k)) z w
  simp only [Matrix.one_apply,EmbeddingLike.apply_eq_iff_eq]

theorem single (B : Op (Spin I)) (x : I) (D : ∀ k, Sq (Ph k))
    (hd : ∀ k l (h : k ≤ l) (a b : Ph k),
      D l (a.castLE (Nat.succ_le_succ h)) (b.castLE (Nat.succ_le_succ h)) = D k a b) :
    (fockTower I).MatrixField (fun k => B ⊗ₖ localPh x (D k)) := by
  intro k l h
  ext ⟨i,z⟩ ⟨j,w⟩
  change B i j * localPh x (D l) (bathsLE I h z) (bathsLE I h w) =
    B i j * localPh x (D k) z w
  simp only [localPh,Matrix.of_apply,bathsLE_apply]
  rw [show D l (bathsLE I h z x) (bathsLE I h w x) = D k (z x) (w x) from hd k l h _ _]

theorem site (x : I) : (fockTower I).MatrixField (fun k => siteHam k ω x) := by
  apply MatrixField.plus
  · refine MatrixField.scale _ (single _ x levelOp ?_)
    intro k l h a b
    simp only [levelOp,diagonal_apply,Fin.castLE_inj,Fin.val_castLE]
  exact MatrixField.scale _ (static _)

theorem pairField (x : I) :
    (fockTower I).MatrixField (fun k => HHM.pair k r x) :=
  single _ x (fun k => bareShift k r) (by intros; rfl)

theorem createField (x : I) (q : Bool) :
    (fockTower I).MatrixField (fun k => createW k r x q) :=
  single _ x (fun k => displacement k r) (by intros; rfl)

theorem moveField {x y : I} (hx : x ≠ y) :
    (fockTower I).MatrixField (fun k => move k r x y) := by
  intro k l h
  simp only [move_tensor]
  ext ⟨i,z⟩ ⟨j,w⟩
  let B := ∑ q : Bool, hop order (y,q) (x,q)
  let D u := localPh y (displacement u r) * localPh x (displacement u r)ᵀ
  change B i j * D l (bathsLE I h z) (bathsLE I h w) = B i j * D k z w
  simp only [D,disjoint_ph hx.symm,bathsLE_apply]
  rfl

theorem graph (G : Net I E) :
    (fockTower I).MatrixField (fun k => G.full k ω r t) :=
  MatrixField.plus (MatrixField.sum univ (fun k x => siteHam k ω x) (fun x _ => site ω x))
    (MatrixField.scale t (MatrixField.sum univ (fun k => G.T k r) fun e _ =>
      MatrixField.scale _ (MatrixField.plus (moveField r (G.diff e))
        (moveField r (G.diff e).symm))))

theorem total :
    (fockTower I).MatrixField (fun k => totalCharge k I) :=
  MatrixField.sum univ (fun k x => charge k x) fun _ _ => static _

end HHM.Full
