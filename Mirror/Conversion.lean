module

public import Mirror.Arms
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Only the bond joining the two orbitals contributes when all other endpoint weights are equal. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y z : I}

set_option maxHeartbeats 1000000
theorem plane_qu (K : ℕ) (x y : I) :
    plane K x y = (2:ℝ) • (bUnit K x y false true + bUnit K x y true false) := by
  simp only [plane,qX,qY,bUnit,Bool.not_false,Bool.not_true,Matrix.add_mul,Matrix.mul_add,
    Matrix.sub_mul,Matrix.mul_sub]
  module

variable (K) (h : x ≠ y)
include h
theorem ZZ_unit (i j : Bool) :
    axisZ x K * axisZ y K * bUnit K x y i j = -bUnit K x y i j := by
  rw [qZ,qZ,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,
    Matrix.sub_mul,bUnit]
  cases i <;> norm_num [combine_qu K h]

theorem unit_ZZ (i j : Bool) :
    bUnit K x y i j * (axisZ x K * axisZ y K) = -bUnit K x y i j := by
  have he := congrArg Matrix.transpose (ZZ_unit K h j i)
  rwa [transpose_mul,transpose_mul,bUnit_tr K h,Z_tr,Z_tr,transpose_neg,bUnit_tr K h,
    ((System.off_Z (K:=K) h).Z).eq] at he

theorem local_gain (b c : ℝ) :
    (convert K x y)ᵀ * lie (spin K x y b c) (convert K x y) =
      (-4*c) • sing K x y := by
  have hz : lie (zz K x y) (convert K x y) = 0 := by
    rw [zz,lie_diff,show lie 1 (convert K x y) = 0 by simp [lie]]
    simp only [lie,convert,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.smul_mul,Matrix.mul_smul,ZZ_unit K h,unit_ZZ K h]
    module
  have hx : lie (plane K x y) (convert K x y) = (4:ℝ) • convert K x y := by
    rw [plane_qu]
    simp [lie,convert,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,bUnit_mul K h]
    module
  rw [spin,lie_diff,lie_scale,lie_scale,hz,hx,smul_zero,zero_sub,Matrix.mul_neg,
    Matrix.mul_smul,Matrix.mul_smul,convert_sq K h]
  module

theorem commonX :
    (convert K x y)ᵀ * lie (axisX x K + axisX y K) (convert K x y) = 0 := by
  rw [qX,qX,add_add_add_comm,lie_both,Matrix.mul_add,convert_lie K h,convert_lie K h,zero_add]

theorem commonY :
    (convert K x y)ᵀ * lie (axisY x K + axisY y K) (convert K x y) = 0 := by
  rw [qY,qY,sub_add_sub_comm,lie_diff,Matrix.mul_sub,convert_lie K h,convert_lie K h,sub_zero]

theorem commonZ :
    (convert K x y)ᵀ * lie (axisZ x K + axisZ y K) (convert K x y) = 0 := by
  rw [qZ,qZ,sub_add_sub_comm,lie_diff,Matrix.mul_sub,convert_lie K h,convert_lie K h,sub_zero]

omit h in
theorem right_free {B D A : Sq (States I K)} (hb : Bᵀ * lie D B = 0) (ha : Commute B A) :
    Bᵀ * lie (D*A) B = 0 := by
  have he : lie (D*A) B = lie D B * A := by
    rw [lie,lie,sub_mul,Matrix.mul_assoc D A,ha.symm.eq,Matrix.mul_assoc D B,Matrix.mul_assoc B D]
  rw [he,← Matrix.mul_assoc,hb,zero_mul]

theorem other_zero (hz : z ≠ x) (hz' : z ≠ y) (b c : ℝ) :
    (convert K x y)ᵀ * lie (spin K x z b c) (convert K x y) +
      (convert K x y)ᵀ * lie (spin K y z b c) (convert K x y) = 0 := by
  have ho := skip_convert (K:=K) hz hz'
  have he :
      spin K x z b c + spin K y z b c =
      b • ((axisZ x K + axisZ y K) * axisZ z K - (2:ℝ) • (1:Sq (States I K))) -
      c • ((axisX x K + axisX y K) * axisX z K - (axisY x K + axisY y K) * axisY z K) := by
    simp only [spin,zz,plane,Matrix.add_mul]
    module
  rw [← Matrix.mul_add,← lie_both,he]
  simp only [lie_diff,lie_scale,show lie 1 (convert K x y) = 0 by simp [lie],
    Matrix.mul_sub,Matrix.mul_smul,right_free K (commonZ K h) ho.Z,right_free K (commonX K h) ho.X,
    right_free K (commonY K h) ho.Y,smul_zero,sub_zero]

end HHM.Atom
