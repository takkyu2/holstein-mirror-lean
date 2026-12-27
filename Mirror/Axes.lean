module

public import Mirror.Virtual
public import Mirror.Probe
import Mathlib.Tactic.Module

/-! Real Pauli algebra on the even electronic pair. Y denotes the
real skew matrix i times physical Pauli Y. All three components vanish
on both singly occupied states. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Kronecker Matrix.Norms.L2Operator
namespace HHM.Atom

variable {I : Type} [Fintype I] [DecidableEq I] (x : I) (K : ℕ)

def axisY := τ x K false - τ x K true
abbrev axisZ := charge K x

theorem Y_tr : (axisY x K)ᵀ = -axisY x K := by
  rw [axisY,transpose_sub,tau_tr,tau_tr,neg_sub]; rfl

theorem Z_tr : (axisZ x K)ᵀ = axisZ x K := by
  simp only [axisZ,charge_eq,transpose_sub,tile_tr,transpose_one]

theorem XY : axisX x K * axisY x K = -axisZ x K := by
  norm_num [axisX,axisY,axisZ,charge_eq,τ,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,
    Matrix.mul_sub,tile_mul]

theorem YX : axisY x K * axisX x K = axisZ x K := by
  norm_num [axisX,axisY,axisZ,charge_eq,τ,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,
    Matrix.mul_sub,tile_mul]
  abel

theorem XZ : axisX x K * axisZ x K = -axisY x K := by
  norm_num [axisX,axisY,axisZ,charge_eq,τ,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,
    Matrix.mul_sub,tile_mul]

theorem ZX : axisZ x K * axisX x K = axisY x K := by
  norm_num [axisX,axisY,axisZ,charge_eq,τ,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,
    Matrix.mul_sub,tile_mul]
  abel

theorem YZ : axisY x K * axisZ x K = -axisX x K := by
  norm_num [axisX,axisY,axisZ,charge_eq,τ,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,
    Matrix.mul_sub,tile_mul]
  abel

theorem ZY : axisZ x K * axisY x K = axisX x K := by
  norm_num [axisX,axisY,axisZ,charge_eq,τ,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,
    Matrix.mul_sub,tile_mul]

theorem ZZ : axisZ x K * axisZ x K = 1 - oddSite K x := by
  rw [axisZ,charge_eq,odd_eq,← whole x K]
  norm_num [Matrix.sub_mul,Matrix.mul_sub,tile_mul]
  abel

theorem YY : axisY x K * axisY x K = -(1 - oddSite K x) := by
  rw [axisY,τ,τ,odd_eq,← whole x K]
  norm_num [Matrix.sub_mul,Matrix.mul_sub,tile_mul]
  abel

theorem Y_norm : ‖axisY x K‖ ≤ 1 := by
  have he := axis_norm x K
  apply le_of_sq_le_sq _ zero_le_one
  rw [one_pow,← gram_norm,Y_tr,Matrix.neg_mul,YY,neg_neg,← axis_2]
  have ht := gram_norm (axisX x K)
  rw [axis_sym] at ht
  rw [ht]
  exact pow_le_one₀ (norm_nonneg _) he

theorem Z_norm : ‖axisZ x K‖ ≤ 1 := by
  rw [← YX]
  exact (product_le (Y_norm ..) (axis_norm ..)).trans_eq (one_mul _)

theorem X_vac : Commute (P x K) (axisX x K) :=
  (tau_P x K false).add_right (tau_P x K true)

theorem Y_vac : Commute (P x K) (axisY x K) :=
  (tau_P x K false).sub_right (tau_P x K true)

theorem Z_vac : Commute (P x K) (axisZ x K) := by
  rw [← YX]; exact (Y_vac ..).mul_right (X_vac ..)

variable {K} {x y : I} {R : Sq (States I K)}

theorem Skip.X (h : Skip x R) : Commute R (axisX x K) :=
  (tau_skip x K h false).add_right (tau_skip x K h true)

theorem Skip.Y (h : Skip x R) : Commute R (axisY x K) :=
  (tau_skip x K h false).sub_right (tau_skip x K h true)

theorem Skip.Z (h : Skip x R) : Commute R (axisZ x K) := by
  rw [← YX]; exact h.Y.mul_right h.X

theorem off_X (h : x ≠ y) : Skip x (axisX y K) :=
  (off_tau h false).add (off_tau h true)

theorem off_Y (h : x ≠ y) : Skip x (axisY y K) :=
  (off_tau h false).sub (off_tau h true)

end HHM.Atom
