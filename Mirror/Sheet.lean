module

public import Mirror.Beam
import Mathlib.Tactic.Module

/-! The full, signed, interacting finite sections as graded reflection
slices, with arbitrary nonnegative intervals in the imaginary-time mesh. -/
@[expose] public section
noncomputable section
open Finset Matrix Plaquette Plaquette.Tensor Plaquette.Mirror Plaquette.Crystal
open scoped Kronecker
namespace HHM
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
variable {n d m : ℕ} {I A : Type} [Fintype I] [DecidableEq I]
open Plaquette.Surface (Grade)

theorem odd_create (K : ℕ) (r : ℝ) (x : I) (q : Bool) :
    Grade (grade I K) (createW K r x q) (-1) := by
  rw [Grade,grade,createW,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one,
    Surface.parity_create,Surface.neg_kronecker,neg_smul,one_smul]

theorem odd_destroy (K : ℕ) (r : ℝ) (x : I) (q : Bool) :
    Grade (grade I K) (createW K r x q)ᵀ (-1) := by
  have h := congrArg Matrix.transpose (odd_create K r x q)
  rw [transpose_mul,transpose_smul,transpose_mul,grade_T,neg_smul,one_smul] at h
  rw [Grade,neg_smul,one_smul,h,neg_neg]

theorem odd_leg (K : ℕ) (r : ℝ) (x : I) (q p : Bool) :
    Grade (grade I K) (leg K r x q p) (-1) := by
  cases p
  · exact odd_create ..
  · exact odd_destroy ..

theorem even_move (K : ℕ) (r : ℝ) (x y : I) :
    Grade (grade I K) (move K r x y) 1 := by
  refine Grade.sum fun q _ => ?_
  simpa only [neg_mul_neg,one_mul] using (odd_create K r y q).mul (odd_destroy K r x q)

theorem even_bond (K : ℕ) (r : ℝ) (x y : I) :
    Grade (grade I K) (bond K r x y) 1 :=
  (even_move K r x y).add (even_move K r y x)

theorem even_site (K : ℕ) (ω : ℝ) (x : I) :
    Grade (grade I K) (siteHam K ω x) 1 := by
  have he (j : Spin I) : parity (Spin I) * number j = number j * parity (Spin I) := by
    simp only [parity,number,diagonal_mul_diagonal,mul_comm]
  refine Grade.add (Grade.scale ?_ _) (Grade.scale ?_ _)
  · rw [Grade,grade,oscillator,← mul_kronecker_mul,← mul_kronecker_mul,one_smul]
    simp
  · rw [Grade,grade,oddSite,← mul_kronecker_mul,← mul_kronecker_mul,one_smul]
    simp only [hub,mul_sub,sub_mul,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,
      ← Matrix.mul_assoc,he]
    rw [Matrix.mul_assoc _ (parity _),he,Matrix.mul_assoc]

omit [DecidableEq I] in
theorem even_diff {P X Y : Sq I} (h : Grade P X 1) (k : Grade P Y 1) :
    Grade P (X-Y) 1 := by
  rw [Grade,mul_sub,sub_mul,h,k,smul_sub]

namespace Axis
variable (i : Fin n) (o : Cycle d) (m K : ℕ) (ω r t γ ξ : ℝ)

theorem even_interior :
    Grade (grade (Half i d m) K) (interior i o m K ω r t γ ξ) 1 := by
  unfold interior side forward room
  refine even_diff (Grade.add ?_ ?_) ?_
  · exact Grade.sum fun _ _ => Grade.sum fun _ _ => Grade.sum fun _ _ =>
      Grade.sum fun _ _ => Grade.sum fun _ _ => (even_bond ..).scale _
  · exact Grade.sum fun _ _ => Grade.sum fun _ _ =>
      Grade.sum fun _ _ => Grade.sum fun _ _ => (even_bond ..).scale _
  · exact Grade.sum fun _ _ => Grade.sum fun _ _ => Grade.sum fun _ _ =>
      even_diff (even_site ..) (Grade.sum fun _ _ => (even_bond ..).scale _)

theorem odd_launch (c : Beam i d m) :
    Grade (grade (Half i d m) K) (launch i d m K r t ξ c) (-1) := by
  rcases c with ⟨z,y,q,p,j⟩
  cases j
  · exact (Grade.sum fun _ _ => odd_leg ..).scale _
  · exact (odd_leg ..).scale _

def sheet (duration : A → ℝ) :
    Surface.Slice (Beam i d m) (States (Half i d m) K) A where
  stay u := duration u • interior i o m K ω r t γ ξ
  pass u c := Real.sqrt (duration u) • launch i d m K r t ξ c

theorem reflection_grade (duration : A → ℝ) :
    Surface.Graded (sheet i o m K ω r t γ ξ duration) (grade _ _) where
  square := grade_sq _
  stay _ := (even_interior ..).scale _
  pass _ _ := (odd_launch ..).scale _

theorem reflection (he : Even d) (ht : 0 ≤ t) (hx : 0 ≤ ξ)
    (duration : A → ℝ) (hd : ∀ u, 0 ≤ duration u) (u : A) :
    (foldBox i o m K).push ((sheet i o m K ω r t γ ξ duration).rate u) =
      (-duration u) • ham n d m K ω r t γ ξ := by
  simp only [Surface.Slice.rate,sheet,scale_square _ (hd u),← Finset.smul_sum,
    smul_kronecker,kronecker_smul,map_add,map_smul,beam_sum _ _ _ _ _ _ _ he ht hx]
  rw [← smul_add,← smul_add,neg_smul,← smul_neg]
  exact congrArg (duration u • ·) (separate_box i o m K ω r t γ ξ)

end Axis
end HHM
