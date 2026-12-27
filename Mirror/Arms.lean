module

public import Mirror.Singlet
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The transition does not change the mean of a collective one-body spin on its two sites. This property is needed before summing over orbital labels. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y z : I}

set_option maxHeartbeats 1000000
variable (K) (h : x ≠ y)

theorem qX (x : I) : axisX x K = qu K x true false + qu K x false true := rfl
theorem qY (x : I) : axisY x K = qu K x true false - qu K x false true := rfl
theorem qZ (x : I) : axisZ x K = qu K x true true - qu K x false false := charge_eq ..

theorem qbb (x y : I) (i j a b : Bool) :
    qu K x i j * bUnit K x y a b =
      if j = a then qu K x i b * qu K y (!a) (!b) else 0 := by
  rw [bUnit,← Matrix.mul_assoc,qu_mul]; split <;> simp

theorem bbq' (x y : I) (i j a b : Bool) :
    bUnit K x y a b * qu K y i j =
      if (!b) = i then qu K x a b * qu K y (!a) j else 0 := by
  rw [bUnit,Matrix.mul_assoc,qu_mul]; split <;> simp

include h
theorem qbb' (i j a b : Bool) :
    qu K y i j * bUnit K x y a b =
      if j = (!a) then qu K x a b * qu K y i (!b) else 0 := by
  rw [bUnit,← Matrix.mul_assoc,(qu_comm h ..).symm.eq,Matrix.mul_assoc,qu_mul]
  split <;> simp

theorem bbq (i j a b : Bool) :
    bUnit K x y a b * qu K x i j =
      if b = i then qu K x a j * qu K y (!a) (!b) else 0 := by
  rw [bUnit,Matrix.mul_assoc,(qu_comm h ..).symm.eq,← Matrix.mul_assoc,qu_mul]
  split <;> simp

theorem sing_right (i j : Bool) :
    sing K x y * (qu K x i j + qu K y i j) =
      if i = j then sing K x y else 0 := by
  cases i <;> cases j <;>
    simp [sing,Matrix.mul_add,Matrix.add_mul,Matrix.sub_mul,bbq K h,bbq'] <;>
    simp only [bUnit,Bool.not_true,Bool.not_false] <;> module

theorem both_center (a b i j c d : Bool) :
    bUnit K x y a b * ((qu K x i j + qu K y i j) * bUnit K x y c d) =
      if i = j then bUnit K x y a b * bUnit K x y c d else 0 := by
  rw [Matrix.add_mul,Matrix.mul_add,bUnit_center K h]
  have hh :
      bUnit K x y a b * (qu K y i j * bUnit K x y c d) =
        if b = c ∧ (!b) = i ∧ j = (!c) then bUnit K x y a d else 0 := by
    rw [qbb' K h]
    by_cases he : j = (!c)
    · rw [ite_eq_left he,bUnit,combine_qu K h]
      simp [he,bUnit]
    simp [he]
  rw [hh,bUnit_mul K h]
  by_cases hv : b=c
  · subst c
    cases b <;> cases i <;> cases j <;> simp
  simp [hv]

theorem convert_center (i j : Bool) :
    (convert K x y)ᵀ * ((qu K x i j + qu K y i j) * convert K x y) =
      if i = j then sing K x y else 0 := by
  rw [← convert_sq K h]
  let Q := qu K x i j + qu K y i j
  have he (a b : Bool) : bUnit K x y a b * (Q * convert K x y) =
      if i = j then bUnit K x y a b * convert K x y else 0 := by
    simp only [Q,convert,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,both_center K h]
    split <;> simp_all only [sub_zero,add_zero,smul_zero]
  change _ * (Q * _) = _
  conv_lhs => lhs; rw [convert]
  conv_rhs => arg 2; lhs; rw [convert]
  simp only [transpose_smul,transpose_add,transpose_sub,bUnit_tr K h,Matrix.smul_mul,
    Matrix.add_mul,Matrix.sub_mul,he]
  split <;> simp_all only [ite_true,ite_false,sub_zero,add_zero,smul_zero]

theorem convert_lie (i j : Bool) :
    (convert K x y)ᵀ * lie (qu K x i j + qu K y i j) (convert K x y) = 0 := by
  rw [lie,Matrix.mul_sub,convert_center K h,← Matrix.mul_assoc,convert_sq K h,
    sing_right K h,sub_self]

end HHM.Atom
