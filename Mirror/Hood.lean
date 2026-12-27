module

public import Mirror.Actual
public import Mirror.Control
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Both oriented neighbors in each coordinate are distinct. Counting uses
an involution reversing a directed cell edge, including the periodic seam. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal
namespace HHM.Cells
open HHM.System
variable {n d m K : ℕ} {γ ξ ω r c δ g β : ℝ}

def turn (i : Fin n) : Grid n d ≃ Grid n d :=
  Equiv.ofBijective (step i) ⟨Arc.step_inj i,Finite.surjective_of_injective (Arc.step_inj i)⟩

@[simp] theorem turn_apply (i : Fin n) (x : Grid n d) : turn i x = step i x := rfl

theorem turn_sum {A : Type} [AddCommMonoid A] (i : Fin n) (F : Grid n d → A) :
    ∑ x, F (step i x) = ∑ x, F x := Equiv.sum_comp (turn i) F

def nbr (x : Grid n d) (i : Fin n) (p : Bool) :=
  if p then step i x else (turn i).symm x

theorem back_step (x : Grid n d) (i : Fin n) : step i ((turn i).symm x) = x :=
  (turn i).apply_symm_apply x

theorem nbr_ne (x : Grid n d) (i : Fin n) (p : Bool) : x ≠ nbr x i p := by
  cases p
  · intro he
    have hh := back_step x i
    change x = (turn i).symm x at he
    rw [← he] at hh
    exact step_ne i x hh
  exact (step_ne i x).symm

theorem nbr_inj (hd : 0 < d) (x : Grid n d) :
    Function.Injective (fun z : Bool × Fin n × Fin m =>
      ((nbr x z.2.1 z.1,z.2.2) : Site n d m)) := by
  rintro ⟨p,i,a⟩ ⟨q,j,b⟩ he
  have hf : a = b := congrArg Prod.snd he
  subst b
  replace he : nbr x i p = nbr x j q := congrArg Prod.fst he
  cases p <;> cases q
  · change (turn i).symm x = (turn j).symm x at he
    have hh := back_step x j
    rw [← he] at hh
    rw [Arc.distinguish ((back_step x i).trans hh.symm)]
  · have hh := back_step x i
    change (turn i).symm x = step j x at he
    rw [he] at hh
    exact (Arc.twice hd x j i hh).elim
  · have hh := back_step x j
    change step i x = (turn j).symm x at he
    rw [← he] at hh
    exact (Arc.twice hd x i j hh).elim
  rw [Arc.distinguish (show step i x = step j x from he)]

end HHM.Cells
