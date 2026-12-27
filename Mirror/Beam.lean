module

public import Mirror.Blocks
public import Plaquette.SeamCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! A Gram representation of both seams. There is one symmetric
channel plus one small channel for each orbital. We keep them all. -/
@[expose] public section
noncomputable section
open Finset Matrix Plaquette Plaquette.Tensor Plaquette.Mirror Plaquette.Crystal
open scoped Kronecker
namespace HHM
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
variable {n d m : ℕ} {B : Type}

def branch (m : ℕ) (t : ℝ) := t / Real.sqrt m

def jet (t ξ : ℝ) (A : Fin m → Sq B) : Option (Fin m) → Sq B
  | none => Real.sqrt (branch m t) • ∑ a, A a
  | some a => Real.sqrt (ξ * branch m t) • A a

theorem scale_square (X : Sq B) {a : ℝ} (ha : 0 ≤ a) :
    (Real.sqrt a • X) ⊗ₖ (Real.sqrt a • X) = a • (X ⊗ₖ X) := by
  rw [smul_kronecker,kronecker_smul,smul_smul,← sq,Real.sq_sqrt ha]

theorem sum_tensor {C D : Type} [Fintype C] [Fintype D] (A : C → Sq B) (Z : D → Sq B) :
    (∑ a, A a) ⊗ₖ (∑ b, Z b) = ∑ a, ∑ b, A a ⊗ₖ Z b := by
  ext ⟨i,k⟩ ⟨j,l⟩; simp only [kronecker_apply,Matrix.sum_apply,Finset.sum_mul,Finset.mul_sum]
  exact sum_comm

theorem jet_square {t ξ : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ ξ) (A : Fin m → Sq B) :
    ∑ b, jet t ξ A b ⊗ₖ jet t ξ A b =
      ∑ a, ∑ b, faceAmp t ξ a b • (A a ⊗ₖ A b) := by
  have h : 0 ≤ branch m t := by unfold branch; positivity
  have hw (a b : Fin m) :
      faceAmp t ξ a b = branch m t + (if a = b then ξ * branch m t else 0) := by
    unfold faceAmp channel branch
    split <;> ring
  rw [Fintype.sum_option]
  simp only [jet,scale_square _ h,scale_square _ (mul_nonneg hx h)]
  simp only [sum_tensor,hw,add_smul,
    ite_smul,zero_smul,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,Finset.smul_sum]

def leg {I : Type} [Fintype I] [DecidableEq I] (K : ℕ) (r : ℝ) (x : I) (q : Bool) :
    Bool → Sq (States I K)
  | false => createW K r x q
  | true => (createW K r x q)ᵀ

namespace Axis
variable (i : Fin n)
abbrev Beam (d m : ℕ) := Bool × Slice i d × Bool × Bool × Option (Fin m)

def endRow (d : ℕ) (z : Bool) : Fin (d+1) := if z then Fin.last d else 0

def launch (d m K : ℕ) (r t ξ : ℝ) (c : Beam i d m) : Sq (States (Half i d m) K) :=
  jet t ξ (fun a => leg K r (endRow d c.1,c.2.1,a) c.2.2.1 c.2.2.2.1) c.2.2.2.2

variable (o : Cycle d) (m K : ℕ) (r t ξ : ℝ)

theorem leg_square (j : Fin (d+1)) (y : Slice i d) (a b : Fin m) :
    (foldBox i o m K).push
      (∑ q, ∑ p, leg K r (j,y,a) q p ⊗ₖ leg K r (j,y,b) q p) =
    faceSign i j y • bond K r (faceL i o j y,a) (faceR i o j y,b) := by
  simp only [foldBox,Fintype.sum_bool,leg,map_add,moveLR,moveRL,sign_at,
    left_at,right_at,bond,move,smul_add]
  abel

theorem seam_form (he : Even d) (z : Bool) (y : Slice i d) :
    ∑ a : Fin m, ∑ b, faceAmp t ξ a b •
      (faceSign i (endRow d z) y •
        bond K r (faceL i o (endRow d z) y,a) (faceR i o (endRow d z) y,b)) =
        seam i o m K r t ξ z y := by
  cases z
  · simp only [seam,endRow,Bool.false_eq_true,ite_false,links]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    rw [(first_cut i o y t ξ a b).1,(first_cut i o y t ξ a b).2,
      smul_smul,mul_comm,bond_swap]
  · simp only [seam,endRow,ite_true,links]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [(second_cut i o y t ξ a b he).1,(second_cut i o y t ξ a b he).2,smul_smul,mul_comm]

theorem swap_four {C D E F M : Type} [Fintype C] [Fintype D] [Fintype E] [Fintype F]
    [AddCommMonoid M] (f : C → D → E → F → M) :
    ∑ c, ∑ p, ∑ a, ∑ b, f c p a b = ∑ a, ∑ b, ∑ c, ∑ p, f c p a b := by
  simpa only [Fintype.sum_prod_type] using
    (sum_comm (s := (univ : Finset (C × D))) (t := (univ : Finset (E × F)))
      (f := fun x y => f x.1 x.2 y.1 y.2))

theorem beam_sum (he : Even d) (ht : 0 ≤ t) (hx : 0 ≤ ξ) :
    (foldBox i o m K).push (∑ c, launch i d m K r t ξ c ⊗ₖ launch i d m K r t ξ c) =
      ∑ z, ∑ y, seam i o m K r t ξ z y := by
  simp only [Fintype.sum_prod_type,launch,jet_square ht hx]
  rw [map_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [swap_four]
  have hs := seam_form i o m K r t ξ he z y
  rw [← hs,map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [← Finset.smul_sum,map_smul,leg_square]

end Axis
end HHM
