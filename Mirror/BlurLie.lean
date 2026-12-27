module

public import Mirror.BlurCost
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Linear images of a shifted average and its commutator with a bounded local test. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped ComplexConjugate
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {H : Sq I} {A B : CM I} {s : ℝ}

omit [DecidableEq I] in
def bracketMap (B : CM I) : CM I →L[ℂ] CM I :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => comm X B
    map_add' := by intro X Y; simp only [comm,Matrix.add_mul,Matrix.mul_add]; abel
    map_smul' := by intro b X; simp only [comm,Matrix.smul_mul,Matrix.mul_smul,smul_sub,RingHom.id_apply] }

omit [DecidableEq I] in
def postMap (B : CM I) : CM I →L[ℂ] CM I :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => B*X
    map_add' := by intro X Y; exact Matrix.mul_add _ _ _
    map_smul' := by intro b X; exact Matrix.mul_smul _ _ _ }

variable [Nonempty I] (h : H.IsSymm) {a u c : ℝ}
theorem smear_lie (ha : 0 < a) (hu : |u| ≤ 2*a)
    (X Y B P : Sq I)
    (he : ∀ v, ‖comm (tau H v (liftR X)) (liftR B) -
      liftR P * tau H v (liftR Y)‖ ≤ c * Real.exp |v|) :
    ‖lie (evolve H u (smooth h a X)) B - P * evolve H u (smooth h a Y)‖ ≤ moment a * c := by
  rw [← lift_exact,lift_sub,lift_lie,liftR_mul]
  exact smear_diff h ha hu X Y (bracketMap _) (postMap _) he

theorem smear_one (ha : 0 < a) (hu : |u| ≤ 2*a)
    (X B : Sq I) (he : ∀ v, ‖comm (tau H v (liftR X)) (liftR B)‖ ≤ c * Real.exp |v|) :
    ‖lie (evolve H u (smooth h a X)) B‖ ≤ moment a * c := by
  simpa only [Matrix.zero_mul,sub_zero] using
    smear_lie h ha hu X X B 0 (c:=c) (by simpa only [lift_nil,Matrix.zero_mul,sub_zero] using he)

theorem smear_plain (ha : 0 < a)
    (X B : Sq I) (he : ∀ v, ‖comm (tau H v (liftR X)) (liftR B)‖ ≤ c * Real.exp |v|) :
    ‖lie (smooth h a X) B‖ ≤ moment a * c := by
  simpa only [evolve,neg_zero,heat_zero,one_mul,mul_one] using
    smear_one h ha (u:=0) (by rw [abs_zero]; positivity) X B he

end HHM.RT
