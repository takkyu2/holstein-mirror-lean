module

public import Mirror.Conversion
public import Mirror.Control
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The difference of two pair fields swaps the symmetric and antisymmetric spaces of the even sector. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y z : I}

set_option maxHeartbeats 1200000

theorem swap_parts (K : ℕ) (h : x ≠ y) :
    axisX x K - axisX y K =
    (axisX x K - axisX y K) * sing K x y + sing K x y * (axisX x K - axisX y K)
      + axisX x K * (1-evenP K y) - (1-evenP K x) * axisX y K := by
  simp [qX,sing,evenP,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
    qbb,qbb' K h,bbq K h,bbq']
  module

theorem skip_sing {W : Sq (States I K)} (hx : Skip x W) (hy : Skip y W) :
    Commute W (sing K x y) := by
  have he (i j : Bool) : Commute W (bUnit K x y i j) := (hx _ _ _).mul_right (hy _ _ _)
  exact ((((he _ _).add_right (he _ _)).sub_right (he _ _)).sub_right (he _ _)).smul_right _

open HHM.System
variable {μ : Sq (States I K) →ₗ[ℝ] ℝ}

theorem weak_difference (h : Control μ) (hn : x ≠ y) (hs : μ (sing K x y) ≤ 10^(-10:ℤ))
    (hz : x ≠ z) (hz' : y ≠ z) : |xx μ x z - xx μ y z| ≤ 0.0001 := by
  let D := axisX x K - axisX y K
  let W := axisX z K
  let S := sing K x y
  have hd : ‖D‖ ≤ 2 := (minus_cap (axis_norm ..) (axis_norm ..)).trans (by norm_num)
  have hw : ‖W‖ ≤ 1 := axis_norm ..
  have he : ‖D*W‖ ≤ 2 := (product_le hd hw).trans (by norm_num)
  have hp : Projection S := sing_proj K hn
  have ht : Real.sqrt (μ S) ≤ 0.00001 := Real.sqrt_le_iff.mpr ⟨by norm_num, by
    norm_num at hs; exact hs.trans (by norm_num)⟩
  have hh (i : I) : Real.sqrt (μ (1-evenP K i)) ≤ 0.00001 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,(h.holes i).trans (by norm_num [err])⟩
  have hr : Commute W S := skip_sing (off_X hz) (off_X hz')
  have ha : Commute W (1-evenP K y) :=
    (Commute.one_right _).sub_right (((off_X hz') _ _ _).add_right ((off_X hz') _ _ _))
  have h1 : |μ (D * S * W)| ≤ 0.00001*2 := by
    rw [Matrix.mul_assoc,hr.symm.eq,← Matrix.mul_assoc]
    exact (h.toLaw.tail_right hp _).trans (mul_le_mul ht he (norm_nonneg _) (by norm_num))
  have h2 : |μ (S * D * W)| ≤ 0.00001*2 := by
    rw [Matrix.mul_assoc]
    exact (h.toLaw.tail_left hp _).trans (mul_le_mul ht he (norm_nonneg _) (by norm_num))
  have h3 : |μ (axisX x K * (1-evenP K y) * W)| ≤ 0.00001*(1*1) := by
    rw [Matrix.mul_assoc,ha.symm.eq,← Matrix.mul_assoc]
    exact (h.toLaw.tail_right (even_proj ..).compl _).trans
      (mul_le_mul (hh _) (product_le (axis_norm ..) hw) (norm_nonneg _) (by norm_num))
  have h4 : |μ ((1-evenP K x) * axisX y K * W)| ≤ 0.00001*(1*1) := by
    rw [Matrix.mul_assoc]
    exact (h.toLaw.tail_left (even_proj ..).compl _).trans
      (mul_le_mul (hh _) (product_le (axis_norm ..) hw) (norm_nonneg _) (by norm_num))
  rw [xx,xx,← map_sub,← Matrix.sub_mul,swap_parts K hn,
    Matrix.sub_mul,Matrix.add_mul,Matrix.add_mul,map_sub,map_add,map_add]
  exact (abs_sub ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add h1 h2)) h3)) h4).trans (by norm_num))

end HHM.Atom
