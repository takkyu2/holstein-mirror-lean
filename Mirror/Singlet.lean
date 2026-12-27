module

public import Mirror.Bell
public import Mirror.Stability
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The two-orbital antisymmetric pair projection and a norm-one transition into its symmetric partner. Both act identically at every oscillator number. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y z : I}

def sing (K : ℕ) (x y : I) :=
  (1/2:ℝ) • (bUnit K x y false false + bUnit K x y true true -
    bUnit K x y false true - bUnit K x y true false)

def convert (K : ℕ) (x y : I) :=
  (1/2:ℝ) • (bUnit K x y false false - bUnit K x y true true -
    bUnit K x y false true + bUnit K x y true false)

section
variable (K) (h : x ≠ y)
include h
theorem sing_proj : Projection (sing K x y) where
  symm := by
    rw [IsSymm]
    simp only [sing,transpose_smul,transpose_add,transpose_sub,bUnit_tr K h]
    module
  idem := by
    simp [sing,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,
      Matrix.mul_sub,bUnit_mul K h]
    module

theorem convert_sq : (convert K x y)ᵀ * convert K x y = sing K x y := by
  simp [convert,sing,transpose_smul,transpose_add,transpose_sub,bUnit_tr K h,
    Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,
    Matrix.mul_sub,bUnit_mul K h]
  module

theorem convert_norm : ‖convert K x y‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow,← gram_norm,convert_sq K h]
  exact short (sing_proj K h)

end

theorem skip_convert (hx : z ≠ x) (hy : z ≠ y) : Skip z (convert K x y) := by
  have he (i j : Bool) : Skip z (bUnit K x y i j) := (qu_off hx _ _).mul (qu_off hy _ _)
  exact ((((he _ _).sub (he _ _)).sub (he _ _)).add (he _ _)).scale _

variable (K)
theorem qu_vac (x z : I) (i j : Bool) : Commute (P z K) (qu K x i j) := by
  by_cases h : z = x
  · subst z
    cases i <;> cases j <;> norm_num [Commute,SemiconjBy,qu,label,P_tile,Matrix.mul_add,
      Matrix.add_mul,tile_mul]
  exact (qu_off h i j).vacuum.symm

theorem qu_number (x z : I) (i j : Bool) (n : Ph K) : Commute (N z n) (qu K x i j) := by
  by_cases h : z = x
  · subst z
    have he := congrArg Matrix.transpose (N_tile x n (label j) (label i) (1:Sq (Ph K)))
    rw [transpose_mul,N_tr,tile_tr,transpose_one,mul_one,tile_tr,transpose_single] at he
    rw [Commute,SemiconjBy,qu,N_tile,mul_one,he]
  exact System.levels (qu_off h i j) n

theorem qu_free (x z : I) (i j : Bool) (ω : ℝ) :
    Commute (siteHam K ω z) (qu K x i j) := by
  by_cases h : z = x
  · subst z
    rw [siteHam]
    apply Commute.add_left
    · apply Commute.smul_left
      rw [show oscillator K x = ∑ n : Ph K, (n.val:ℝ) • N x n from by
        conv_lhs => rw [← mul_one (oscillator K x),← u_sum x K]
        simp only [Finset.mul_sum,osc_unit,N_eq,smul_sum]
        rw [sum_comm]]
      exact Commute.sum_left _ _ _ fun _ _ => (qu_number ..).smul_left _
    apply Commute.smul_left
    cases i <;> cases j <;> norm_num [Commute,SemiconjBy,qu,label,odd_eq,Matrix.mul_add,
      Matrix.add_mul,tile_mul]
  exact ((qu_off h i j).site _).symm

theorem convert_comm {Z : Sq (States I K)}
    (h : ∀ v a b, Commute Z (qu K v a b)) : Commute Z (convert K x y) := by
  have he (i j : Bool) : Commute Z (bUnit K x y i j) := (h _ _ _).mul_right (h _ _ _)
  exact ((((he _ _).sub_right (he _ _)).sub_right (he _ _)).add_right (he _ _)).smul_right _

theorem transition {E : Type} [Fintype E] (G : HHM.System I E K) (h : x ≠ y) :
    G.Transition {x,y} (convert K x y) where
  here i hi := skip_convert (by simp at hi; exact hi.1) (by simp at hi; exact hi.2)
  short := convert_norm K h
  small := by simp [h]
  fixed := Commute.sum_left _ _ _ fun _ _ => convert_comm K (fun _ _ _ => qu_free ..)
  vacuum i := convert_comm K (fun _ _ _ => qu_vac ..)
  number i n := convert_comm K (fun _ _ _ => qu_number ..)

end HHM.Atom
