module

public import Plaquette.Transport
public import Plaquette.CutGrid
import Mathlib.Tactic.Ring

/-! Surface coordinates and the split quadratic form. -/
@[expose] public section
noncomputable section
open Finset Matrix
namespace Plaquette

def Local.polarity (s : Bool) : ℝ := if s then -1 else 1

namespace Surface
open Local Tensor
open Filter Topology
variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
variable {κ C α : Type} [Fintype κ] [DecidableEq κ] [Fintype C] [DecidableEq C]

def bank (d : ℕ) (b : Bool) : Fin (d+1) := if b then Fin.last d else 0

def rim {U : Type} (d : ℕ) (x : Bool × U) : Crystal.Row d U := (bank d x.1,x.2)

def Divides (p : Bool → I → J) :=
  ∀ f : J → ℝ, ∑ x, f x = ∑ i, (f (p false i) + f (p true i))

def chargesAt (u v : I → ℝ) (b : Bool) := if b then v else u

theorem split_charge {p : Bool → I → J} (hp : Divides p)
    {h : J → ℝ} (u v : I → ℝ) (A : J → J → ℝ)
    (hw : ∀ b i, h (p b i) = polarity b * chargesAt u v b i) :
    (∑ i, ∑ j, h i * h j * A i j) =
      quadSum (fun i j b c => A (p b i) (p c j)) u v := by
  rw [hp,quadSum]
  refine sum_congr rfl fun i _ => ?_
  rw [hp,hp,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [hw,polarity,chargesAt,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem reflect_response [Nonempty κ] (a : Slice C κ α) (l : List α)
    (D : I → Duo κ α) (u v : I → ℝ) (P : Sq κ)
    (hg : Graded a P) (hd : ∀ i, OddD P (D i)) :
    a.responseForm l D u v P = a.responseForm l D v u P := by
  have he (m : ℕ) : (a.fullGerm l D u m).gram (a.fullGerm l D v m) =
      (a.fullGerm l D v m).gram (a.fullGerm l D u m) := by
    rw [Germ.gram,Germ.gram,dotProduct_comm,dotProduct_comm (a.fullGerm l D u m).val,
      dotProduct_comm (a.fullGerm l D u m).first,add_comm (_ ⬝ᵥ _) (_ ⬝ᵥ _)]
  exact tendsto_nhds_unique
    ((a.converge_gram l D u v P hg hd).congr' (Eventually.of_forall he))
    (a.converge_gram l D v u P hg hd)

structure Panel (p : Bool → I → J) (s : B → I) (f l r : J → ℝ) (w : B → ℝ) : Prop where
  sameL : l ∘ p false = l ∘ p true
  sameR : r ∘ p true = r ∘ p false
  face : ∃ h, SameSum s h w ∧ f ∘ p false = l ∘ p false + h ∧
    f ∘ p true = r ∘ p true - h

end Surface
namespace Crystal
open Surface
variable {n d : ℕ}
abbrev Half (a : Fin n) (d : ℕ) := Row d (Crystal.Slice a d)

variable (a : Fin n) (b : Cycle d)

def cells (s : Bool) (x : Half a d) :=
  cell a (if s then Crystal.back b x.1 else ahead b x.1) x.2

theorem divide_cells : Divides (cells a b) := by
  intro f
  rw [split_grid a b,Finset.sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type]
  rfl

end Crystal
end Plaquette
