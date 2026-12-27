module

public import Mirror.Axes
import Mathlib.Tactic.Module

/-! The exact second-order cost projected at the ends of a bond. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] (K : ℕ) (x y : I)

def zz := axisZ x K * axisZ y K - 1
def plane := axisX x K * axisX y K - axisY x K * axisY y K
def spin (b c : ℝ) := b • zz K x y - c • plane K x y

theorem zz_norm : ‖zz K x y‖ ≤ 2 :=
  (minus_cap (product_le (Z_norm ..) (Z_norm ..)) (norm_one (α:=Sq (States I K))).le).trans
    (by norm_num)

theorem plane_norm : ‖plane K x y‖ ≤ 2 :=
  (minus_cap (product_le (axis_norm ..) (axis_norm ..)) (product_le (Y_norm ..)
    (Y_norm ..))).trans (by norm_num)

theorem spin_norm (b c : ℝ) : ‖spin K x y b c‖ ≤ |b| * 2 + |c| * 2 := by
  refine minus_cap ?_ ?_ <;> rw [norm_smul,Real.norm_eq_abs]
  · exact mul_le_mul_of_nonneg_left (zz_norm ..) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_left (plane_norm ..) (abs_nonneg _)

theorem cutX : axisX x K * P x K = low x K 3 0 + low x K 0 3 := by
  rw [axisX,Matrix.add_mul,up,down]

theorem cutY : axisY x K * P x K = low x K 3 0 - low x K 0 3 := by
  rw [axisY,Matrix.sub_mul,up,down]

theorem cutZ : axisZ x K * P x K = low x K 3 3 - low x K 0 0 := by
  rw [axisZ,charge_eq,P_tile]
  norm_num [Matrix.sub_mul,Matrix.mul_add,tile_mul]
  rw [neg_add_eq_sub]; rfl

theorem compress (A B : Sq (States I K)) (hb : Commute (P x K) B) :
    A*B*bed x y K = A*P x K*(B*P y K) := by
  rw [bed,← Matrix.mul_assoc,Matrix.mul_assoc A B,hb.symm.eq]
  simp only [Matrix.mul_assoc]

variable {x y} (h : x ≠ y)
include h

theorem zz_low : zz K x y * bed x y K =
    (-2:ℝ) • (low y K 0 0 * low x K 3 3 + low x K 0 0 * low y K 3 3) := by
  have hc : Commute (low y K 0 0) (low x K 3 3) := off_bottom h 3 3 _
  rw [zz,Matrix.sub_mul,one_mul,compress K x y _ _ (off_P h.symm).Z,cutZ,cutZ,
    bed,hc.eq]
  change _ - (low x K 0 0 + low x K 3 3) * (low y K 0 0 + low y K 3 3) = _
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add]
  module

theorem plane_low : plane K x y * bed x y K =
    (2:ℝ) • (low y K 3 0 * low x K 0 3 + low x K 3 0 * low y K 0 3) := by
  have hv : Skip x (low y K 3 0) := by
    rw [← up]; exact (off_tau h false).mul (off_P h)
  have hc : Commute (low y K 3 0) (low x K 0 3) := hv 0 3 _
  rw [plane,Matrix.sub_mul,compress K x y _ _ (off_P h.symm).X,
    compress K x y _ _ (off_P h.symm).Y,cutX,cutX,cutY,cutY,hc.eq]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add]
  module

theorem spin_low (ω r : ℝ) :
    spin K x y (boxCoeff ω r r K) (boxCoeff ω r (-r) K) * bed x y K =
    -(bed x y K * bond K r x y * resolvent x y K ω * bond K r x y * bed x y K) := by
  rw [spin,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,zz_low K h,plane_low K h,
    virtual_bond K h]
  module

end HHM.Atom
