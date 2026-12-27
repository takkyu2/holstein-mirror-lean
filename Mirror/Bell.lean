module

public import Mirror.Qubit
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Bell projector on the two configurations with one pair.
The off-diagonal matrix entries have positive sign. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y z : I}

def bUnit (K : ℕ) (x y : I) (a b : Bool) := qu K x a b * qu K y (!a) (!b)
def bell (K : ℕ) (x y : I) :=
  bUnit K x y false false + bUnit K x y true true +
    bUnit K x y false true + bUnit K x y true false

theorem bell_axis (K : ℕ) (x y : I) :
    (2:ℝ) • bell K x y =
      evenP K x * evenP K y - axisZ x K * axisZ y K +
        (axisX x K * axisX y K - axisY x K * axisY y K) := by
  simp only [bell,bUnit,evenP,qu,label,Bool.not_true,Bool.not_false,ite_true,
    Bool.false_eq_true,ite_false,axisZ,charge_eq,axisX,axisY,τ,Matrix.mul_add,
    Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul]
  module

variable (K) (h : x ≠ y)
include h

theorem bUnit_tr (a b : Bool) : (bUnit K x y a b)ᵀ = bUnit K x y b a := by
  rw [bUnit,bUnit,transpose_mul,qu_tr,qu_tr,(qu_comm h ..).symm.eq]

theorem bell_tr : (bell K x y)ᵀ = bell K x y := by
  simp only [bell,transpose_add,bUnit_tr K h]
  abel

theorem combine_qu (a b c d u v i j : Bool) :
    qu K x a b * qu K y u v * (qu K x c d * qu K y i j) =
      if b = c ∧ v = i then qu K x a d * qu K y u j else 0 := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (qu K y u v),(qu_comm h ..).symm.eq,
    Matrix.mul_assoc (qu K x c d),← Matrix.mul_assoc,qu_mul,qu_mul]
  by_cases hb : b = c <;> by_cases hv : v = i <;> simp [hb,hv]

theorem bUnit_mul (a b c d : Bool) :
    bUnit K x y a b * bUnit K x y c d = if b = c then bUnit K x y a d else 0 := by
  simp [bUnit,combine_qu K h]

theorem bell_sq : bell K x y * bell K x y = (2:ℝ) • bell K x y := by
  simp [bell,Matrix.add_mul,Matrix.mul_add,bUnit_mul K h]
  module

theorem bUnit_center (a b c d e f : Bool) :
    bUnit K x y a b * (qu K x c d * bUnit K x y e f) =
      if b = c ∧ d = e ∧ b = e then bUnit K x y a f else 0 := by
  rw [bUnit,bUnit,← Matrix.mul_assoc (qu K x c d),qu_mul]
  by_cases he : d = e
  · rw [ite_eq_left he,combine_qu K h]
    simp [he,bUnit]
  simp [he]

theorem bell_center (a b : Bool) :
    bell K x y * qu K x a b * bell K x y = if a = b then bell K x y else 0 := by
  rw [Matrix.mul_assoc]
  cases a <;> cases b <;>
    simp only [bell,add_mul,show ∀ A B C D : Sq (States I K),
      A * (B * (C+D)) = A * (B*C)+A*(B*D) by intros; rw [mul_add,mul_add],
      bUnit_center K h] <;> norm_num <;> abel

end HHM.Atom
