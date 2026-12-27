module

public import Mirror.Tower
public import Mirror.Change
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The full electron–phonon basis and its increasing finite sections. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
open scoped Kronecker
namespace HHM.Full

abbrev Basis (I : Type) := Fock (Spin I) × (I → ℕ)
variable {I : Type} [Fintype I] [DecidableEq I] {K L : ℕ}

def bathsLE (I : Type) (h : K ≤ L) : Baths I K ↪ Baths I L :=
  ⟨fun z i => Fin.castLE (Nat.succ_le_succ h) (z i),
    fun _ _ he => funext fun i => Fin.ext (congrArg (@Fin.val (L+1)) (congrFun he i))⟩

def bathsLoc (I : Type) (K : ℕ) : Baths I K ↪ (I → ℕ) :=
  ⟨fun z i => (z i).val,fun _ _ he => funext fun i => Fin.ext (congrFun he i)⟩

def fockTower (I : Type) [Fintype I] : Tower (States I) (Basis I) where
  loc k := (Function.Embedding.refl _).prodMap (bathsLoc I k)
  more h := (Function.Embedding.refl _).prodMap (bathsLE I h)
  agree _ _ := rfl
  cover := by
    rintro ⟨s,z⟩
    exact ⟨univ.sup z,(s,fun i => ⟨z i,Nat.lt_succ_of_le (le_sup (f:=z) (mem_univ i))⟩),rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem bathsLE_apply (h : K ≤ L) (z w : Baths I K) (i : I) :
    bathsLE I h z i = bathsLE I h w i ↔ z i = w i :=
  ⟨fun he => Fin.ext (congrArg (@Fin.val (L+1)) he),fun he => congrArg (Fin.castLE (Nat.succ_le_succ h)) he⟩

end HHM.Full
