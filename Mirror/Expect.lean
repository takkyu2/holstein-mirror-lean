module

public import Mirror.Waves
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The real embedding is isometric. Control each component of the complex thermal functional by the same operator norm. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped ComplexConjugate
open scoped Kronecker
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {H : Sq I} {A B : CM I} {s : ℝ}

theorem lift_exact (A : Sq I) : ‖liftR A‖ = ‖A‖ := by
  refine le_antisymm (lift_norm A) (le_trans ?_ (dbl_norm _))
  apply matrix_cap A (norm_nonneg _)
  intro v
  let w (u : I → ℝ) (z : I × Bool) := u z.1
  have hw (u : I → ℝ) : w u ⬝ᵥ w u = 2*(u ⬝ᵥ u) := by
    simp only [dotProduct,w,Fintype.sum_prod_type,Fintype.sum_bool,two_mul,sum_add_distrib]
  have hv : dbl (liftR A) *ᵥ w v = w (A *ᵥ v) := by
    funext ⟨i,b⟩
    cases b <;> simp [w,mulVec,dotProduct,Fintype.sum_prod_type,dbl]
  have h := norm_form (dbl (liftR A)) (w v)
  rw [hv,hw,hw] at h
  linarith only [h]

theorem mean_project (H : Sq I) (β : ℝ) (X : CM I) :
    (mean H β X).re = state (dbl (liftR H)) β (dbl X) := by
  change _ = (heat (dbl (liftR H)) β * dbl X).trace / partition (dbl (liftR H)) β
  rw [mean,Full.dbl_partition_real,heat,heat,← Full.dbl_smul,← dbl_exp,← liftR_smul,← liftR_exp,
    ← dbl_mul,dbl_trace,Complex.div_ofReal_re]
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem mean_re [Nonempty I] (h : H.IsSymm) (β : ℝ) (X : CM I) :
    |(mean H β X).re| ≤ ‖X‖ := by
  rw [mean_project]
  exact ((law (dbl_symm h) β).bound _).trans (dbl_norm X)

theorem mean_im [Nonempty I] (h : H.IsSymm) (β : ℝ) (X : CM I) :
    |(mean H β X).im| ≤ ‖X‖ := by
  simpa only [mean_smul,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,
    zero_sub,abs_neg,norm_smul,Complex.norm_I] using mean_re h β (Complex.I • X)

theorem mean_cont (H : Sq I) (β : ℝ) : Continuous (mean H β) := by
  unfold mean; fun_prop

end HHM.RT
