module

public import Mirror.Doubled
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Dimension-free thermal trace estimate for bounded perturbations,
including non-self-adjoint fields used for the derivative bound. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
open scoped Kronecker
namespace HHM.Full
set_option synthInstance.maxSize 8192

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
   {A : Sq I} {B : CM I} {β D : ℝ}

theorem charged_bound (hA : A.IsSymm) (hb : 0 ≤ β)
    (hc : ‖dbl (liftR A - B)‖ ≤ D) (z : ℂ) (hz : ‖z‖ = 1) :
    |(z * (NormedSpace.exp (β • -B)).trace).re| ≤
      factor * Real.exp (β*D) * partition A β := by
  have hi := spin_bound (I:=I) z
  rw [hz,one_mul] at hi
  have he := (Splice.flow (dbl (liftR A)) hb hc).bound
  rw [dbl_sub,sub_sub_cancel,mul_one] at he
  have hp := ((Estimate.insert _ hi).times he).trace (dbl_symm hA)
  rw [zero_add,dbl_partition_real,dbl_heat,← dbl_mul,Matrix.smul_mul,one_mul,dbl_trace,trace_smul,
    smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hp
  linarith only [hp]

theorem entire_bound (hA : A.IsSymm) (hb : 0 ≤ β)
    (hc : ‖dbl (liftR A - B)‖ ≤ D) :
    ‖(NormedSpace.exp (β • -B)).trace‖ ≤
      2 * factor * Real.exp (β*D) * partition A β := by
  have hr := charged_bound hA hb hc 1 (by simp)
  have hi := charged_bound hA hb hc Complex.I (by simp)
  simp only [one_mul,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,zero_sub,abs_neg] at hr hi
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith only [hr,hi])

end HHM.Full
