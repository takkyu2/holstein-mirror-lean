module

public import Mirror.ComplexCap
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Complex and real operator norms used in finite real-time evolutions. The two star homomorphisms are contractions independently of the dimension. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped ComplexConjugate
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 700000
variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem lift_star (X : Sq I) : (liftR X)ᴴ = liftR Xᵀ := by ext; simp

omit [Fintype I] [DecidableEq I] in
theorem lift_sub (X Y : Sq I) : liftR (X-Y) = liftR X - liftR Y := by ext; simp

omit [Fintype I] [DecidableEq I] in
theorem lift_neg (X : Sq I) : liftR (-X) = -liftR X := by ext; simp

omit [Fintype I] [DecidableEq I] in
theorem lift_nil : liftR (0 : Sq I) = 0 := by ext; simp

def into (I : Type) : Sq I →ₗ[ℝ] CM I where
  toFun := liftR
  map_add' := liftR_add
  map_smul' := fun a X => liftR_smul a X

def out (I : Type) : CM I →ₗ[ℝ] Sq (I × Bool) where
  toFun := dbl
  map_add' := dbl_add
  map_smul' := Full.dbl_smul

theorem unit_cap {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedSpace ℝ V] [NormedSpace ℝ W] (T : V →L[ℝ] W)
    (h : ∀ x, ‖T x‖^2 ≤ ‖T‖*‖x‖^2) (x : V) : ‖T x‖ ≤ ‖x‖ := by
  have hh : ‖T‖ ≤ Real.sqrt ‖T‖ := by
    refine T.opNorm_le_bound (by positivity) fun B => ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (norm_nonneg T)]
    exact h B
  have hm : ‖T‖ ≤ 1 := by nlinarith [Real.sq_sqrt (norm_nonneg T),norm_nonneg T]
  exact (T.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hm)

theorem lift_norm (A : Sq I) : ‖liftR A‖ ≤ ‖A‖ := by
  let T := (into I).toContinuousLinearMap
  have ht (X : Sq I) : T X = liftR X := rfl
  refine unit_cap T ?_ A
  intro X
  rw [ht,sq,← Matrix.l2_opNorm_conjTranspose_mul_self,lift_star,← liftR_mul,← ht,← gram_norm]
  exact T.le_opNorm _

theorem dbl_norm (A : CM I) : ‖dbl A‖ ≤ ‖A‖ := by
  let T := (out I).toContinuousLinearMap
  have ht (X : CM I) : T X = dbl X := rfl
  refine unit_cap T ?_ A
  intro X
  rw [ht,← gram_norm,dbl_star,← dbl_mul,← ht,sq,← Matrix.l2_opNorm_conjTranspose_mul_self]
  exact T.le_opNorm _

def comm (A B : CM I) := A*B - B*A

omit [DecidableEq I] in
theorem lift_lie (A B : Sq I) : liftR (lie A B) = comm (liftR A) (liftR B) := by
  rw [lie,lift_sub,liftR_mul,liftR_mul]; rfl

theorem comm_bound (A B : CM I) : ‖comm A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  exact ((norm_sub_le ..).trans (add_le_add (norm_mul_le A B) (norm_mul_le B A))).trans_eq
    (by ring)

def mean (H : Sq I) (β : ℝ) (X : CM I) :=
  (liftR (heat H β) * X).trace / (partition H β:ℂ)

theorem mean_real (H : Sq I) (β : ℝ) (X : Sq I) :
    mean H β (liftR X) = state H β X := by
  rw [mean,← liftR_mul,liftR_trace,← Complex.ofReal_div]; rfl

theorem mean_sub (H : Sq I) (β : ℝ) (X Y : CM I) :
    mean H β (X-Y) = mean H β X - mean H β Y := by
  rw [mean,mean,mean,Matrix.mul_sub,trace_sub,sub_div]

theorem mean_smul (H : Sq I) (β : ℝ) (z : ℂ) (X : CM I) :
    mean H β (z • X) = z * mean H β X := by
  rw [mean,mean,Matrix.mul_smul,trace_smul,smul_eq_mul,mul_div_assoc]

end HHM.RT
