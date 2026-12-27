module

public import Mirror.FockTheory
public import Mirror.CutTrace
public import Plaquette.Splice
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Realification doubles the thermal trace. A bounded complex
insertion costs only a fixed two-dimensional factor. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
open scoped Kronecker
namespace HHM.Full
set_option synthInstance.maxSize 8192

variable {I : Type}

def imaginary : Sq Bool := Matrix.of fun i j => if i = j then 0 else if i then 1 else -1

theorem dbl_lift (A : Sq I) : dbl (liftR A) = A ⊗ₖ (1 : Sq Bool) := by
  ext ⟨i,b⟩ ⟨j,d⟩
  cases b <;> cases d <;> simp [dbl]

theorem dbl_scalar (z : ℂ) (A : Sq I) :
    dbl (z • liftR A) = A ⊗ₖ (z.re • (1 : Sq Bool) + z.im • imaginary) := by
  ext ⟨i,b⟩ ⟨j,d⟩
  cases b <;> cases d <;> simp [dbl,imaginary,mul_comm]

theorem dbl_smul (s : ℝ) (A : CM I) : dbl (s • A) = s • dbl A := by
  ext ⟨i,b⟩ ⟨j,d⟩
  cases b <;> cases d <;> simp [dbl,Complex.real_smul]

theorem dbl_sub (A B : CM I) : dbl (A-B) = dbl A - dbl B := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ B,dbl_add,dbl_smul,neg_one_smul,sub_eq_add_neg]

def factor := 1 + ‖imaginary‖

theorem factor_pos : 0 < factor := by unfold factor; positivity

variable [Fintype I] [DecidableEq I]

theorem dbl_bound (z : ℂ) (A : Sq I) : ‖dbl (z • liftR A)‖ ≤ ‖A‖ * (‖z‖ * factor) := by
  rw [dbl_scalar]
  refine (tensor_norm _ _).trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_)
    (norm_nonneg _))
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,norm_one,mul_one,factor,mul_add,mul_one]
  exact add_le_add (Complex.abs_re_le_norm z)
    (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (norm_nonneg _))

theorem spin_bound [Nonempty I] (z : ℂ) : ‖dbl (z • (1 : CM I))‖ ≤ ‖z‖ * factor := by
  simpa only [Mirror.liftR_one,norm_one,one_mul] using dbl_bound z (1:Sq I)

theorem dbl_heat (A : CM I) (β : ℝ) :
    heat (dbl A) β = dbl (NormedSpace.exp (β • -A)) := by
  rw [heat,← dbl_smul,neg_smul,smul_neg,dbl_exp]

theorem dbl_partition (A : CM I) (β : ℝ) :
    partition (dbl A) β = 2 * Wind.traceZ A β := by
  rw [partition,dbl_heat,dbl_trace]; rfl

theorem dbl_partition_real (A : Sq I) (β : ℝ) :
    partition (dbl (liftR A)) β = 2 * partition A β := by
  rw [dbl_partition,Wind.trace_real]

end HHM.Full
