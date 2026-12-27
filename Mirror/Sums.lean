module

public import Mirror.Hood
public import Mirror.Odd
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Accounting for unordered triangles, all neighbors and the normalizing
factor of the unit-cell moments. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal
namespace HHM.Cells
open HHM.System
variable {n d m K : ℕ} {γ ξ ω r c δ g β : ℝ}

abbrev Kernel (n d m : ℕ) := Site n d m → Site n d m → ℝ

def block (F : Kernel n d m) (x y : Grid n d) := ∑ a, ∑ b, F (x,a) (y,b)
def high (F : Kernel n d m) := ∑ x, block F x x
def across (F : Kernel n d m) := ∑ i, ∑ x, block F x (step i x)
def face (F : Kernel n d m) := ∑ x : Grid n d, ∑ p : Triangle m, F (x,p.val.1) (x,p.val.2)
def diag (F : Kernel n d m) := ∑ x : Grid n d, ∑ a, F (x,a) (x,a)
def along (F : Kernel n d m) := ∑ i, ∑ x : Grid n d, ∑ a, F (x,a) (step i x,a)

def vol (n d : ℕ) : ℝ := Fintype.card (Grid n d)
def size (n d m : ℕ) := vol n d * (m:ℝ)^2

theorem vol_pos (n d : ℕ) : 0 < vol n d := by
  unfold vol
  exact_mod_cast Fintype.card_pos
theorem size_pos (n d : ℕ) (hm : 0 < m) : 0 < size n d m := by
  have h := vol_pos n d
  unfold size; positivity

theorem cardinal (n d m : ℕ) : (Fintype.card (Site n d m):ℝ) = vol n d * m := by
  simp [Site,vol]

theorem twice_tri (f : Fin m → Fin m → ℝ) (hs : ∀ i j, f i j = f j i) :
    2 * (∑ p : Triangle m, f p.val.1 p.val.2) =
      ∑ i, ∑ j, f i j - ∑ i, f i i := by
  let u (i j : Fin m) := if i = j then 0 else f i j
  have he := tri_twice u (fun i j => by
    by_cases h : i = j
    · subst j; rfl
    simp [u,h,Ne.symm h,hs j i]) (fun i => by simp [u])
  have hh (p : Triangle m) : u p.val.1 p.val.2 = f p.val.1 p.val.2 := ite_eq_right p.2.ne
  simp only [hh,← two_mul] at he
  rw [he,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_erase_eq_sub (mem_univ _),← sum_erase_add _ (u i) (mem_univ i)]
  simp only [u,ite_true,add_zero]
  exact sum_congr rfl (fun j hj => ite_eq_right (mem_erase.mp hj).1.symm)

theorem face_eq (F : Kernel n d m) (hs : ∀ i j, F i j = F j i) :
    2 * face F = high F - diag F := by
  rw [face,Finset.mul_sum,high,diag,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => twice_tri (fun a b => F (x,a) (x,b)) (fun _ _ => hs ..)

theorem group_sym (F : Kernel n d m) (hs : ∀ i j, F i j = F j i) (x y : Grid n d) :
    block F x y = block F y x := by
  rw [block,block,sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => hs ..

def starSum (F : Kernel n d m) (x : Grid n d) (a : Fin m) :=
  ∑ z : Bool × Fin n × Fin m, F (x,a) (nbr x z.2.1 z.1,z.2.2)

theorem star_count (F : Kernel n d m) (hs : ∀ i j, F i j = F j i) :
    ∑ x, ∑ a, starSum F x a = 2 * across F := by
  have ha (x : Grid n d) : ∑ a, starSum F x a =
      (∑ i, block F x (step i x)) + ∑ i, block F x ((turn i).symm x) := by
    simp only [starSum,Fintype.sum_prod_type,Fintype.sum_bool,nbr,ite_true,
      Bool.false_eq_true,ite_false,sum_add_distrib]
    exact congrArg₂ (·+·) sum_comm sum_comm
  have hb (i : Fin n) : (∑ x, block F x ((turn i).symm x)) =
      ∑ x, block F x (step i x) := by
    rw [← turn_sum i (fun x => block F x ((turn i).symm x))]
    refine sum_congr rfl fun x _ => ?_
    change block F _ ((turn i).symm (turn i x)) = _
    rw [Equiv.symm_apply_apply,group_sym F hs]
  simp only [ha,sum_add_distrib]
  rw [sum_comm,sum_comm (f:=fun x i => block F x ((turn i).symm x))]
  simp only [hb,across,two_mul]

end HHM.Cells
