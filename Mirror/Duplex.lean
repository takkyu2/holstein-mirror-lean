module

public import Plaquette.MirrorExp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A three-matrix form of the arithmetic reflection inequality.
The two halves need not be real, symmetric or equal. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator ComplexConjugate
namespace HHM.Transverse
set_option synthInstance.maxSize 8192

variable {I : Type}

def bar (A : CM I) := Aᴴᵀ

theorem bar_apply (A : CM I) (i j : I) : bar A i j = conj (A i j) := rfl

theorem bar_add (A B : CM I) : bar (A+B) = bar A + bar B := by
  simp only [bar,conjTranspose_add,transpose_add]

theorem bar_smul (a : ℝ) (A : CM I) : bar (a • A) = a • bar A := by
  ext; simp [bar_apply,Complex.real_smul]

theorem bar_real (A : Sq I) : bar (liftR A) = liftR A := by ext; simp [bar_apply]

theorem bar_sum {J : Type} [Fintype J] (F : J → CM I) : bar (∑ i, F i) = ∑ i, bar (F i) := by
  ext; simp [bar_apply,Matrix.sum_apply]

theorem bar_one [DecidableEq I] : bar (1 : CM I) = 1 := by
  simp [bar]

theorem bar_mul [Fintype I] (A B : CM I) : bar (A*B) = bar A * bar B := by
  simp only [bar,conjTranspose_mul,transpose_mul]

theorem bar_trace [Fintype I] (A : CM I) : (bar A).trace = conj A.trace := by
  simp [bar]

abbrev Double (I : Type) := CM (I × I)

inductive Triple (I : Type) : Double I → Double I → Double I → Prop
  | base (A B : CM I) : Triple I (A ⊗ₖ bar B) (A ⊗ₖ bar A) (B ⊗ₖ bar B)
  | add {F G H X Y Z : Double I} :
    Triple I F G H → Triple I X Y Z → Triple I (F+X) (G+Y) (H+Z)
  | scale {F G H : Double I} {a : ℝ} :
    0 ≤ a → Triple I F G H → Triple I (a • F) (a • G) (a • H)

namespace Triple
variable {F G H X Y Z : Double I}

theorem zero : Triple I 0 0 0 := by
  simpa only [zero_smul] using (base (0 : CM I) 0).scale (le_refl (0:ℝ))

theorem sum {J : Type} (s : Finset J) {f g h : J → Double I} (ht : ∀ i ∈ s, Triple I (f i) (g i) (h i)) :
    Triple I (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (ht i (mem_insert_self _ _)).add (ih (fun j hj => ht j (mem_insert_of_mem hj)))

variable [Fintype I]

theorem append (hf : Triple I F G H) (A B : CM I) :
    Triple I (F*(A ⊗ₖ bar B)) (G*(A ⊗ₖ bar A)) (H*(B ⊗ₖ bar B)) := by
  induction hf with
  | base P Q =>
    simp only [← mul_kronecker_mul,← bar_mul]; exact base _ _
  | add _ _ ht hu => simp only [add_mul]; exact ht.add hu
  | scale ha _ ht => simp only [Matrix.smul_mul]; exact ht.scale ha

theorem mul (hf : Triple I F G H) (hg : Triple I X Y Z) :
    Triple I (F*X) (G*Y) (H*Z) := by
  induction hg with
  | base A B => exact hf.append A B
  | add _ _ ht hu => simp only [mul_add]; exact ht.add hu
  | scale ha _ ht => simp only [Matrix.mul_smul]; exact ht.scale ha

theorem pow [DecidableEq I] (hf : Triple I F G H) (n : ℕ) : Triple I (F^n) (G^n) (H^n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    simpa only [bar_one,one_kronecker_one] using base (1:CM I) 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem bound (hf : Triple I F G H) :
    2*F.trace.re ≤ G.trace.re + H.trace.re := by
  induction hf with
  | base A B =>
    simp only [trace_kronecker,bar_trace,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linarith only [sq_nonneg (A.trace.re - B.trace.re),sq_nonneg (A.trace.im - B.trace.im)]
  | add _ _ ht hu =>
    simp only [trace_add,Complex.add_re]; linarith only [ht,hu]
  | scale ha _ ht =>
    simp only [trace_smul,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    linarith only [mul_le_mul_of_nonneg_left ht ha]

end Triple
end HHM.Transverse
