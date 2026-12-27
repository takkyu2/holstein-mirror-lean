module

public import Mirror.OddWave
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Real-time Lipschitz control from the symmetric energy form, including skew insertions. -/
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

variable {β : ℝ} {X Y : Sq I}

def cost (H : Sq I) (β : ℝ) (X Y : Sq I) := state H β (lie Yᵀ (lie H X))

theorem cost_modes (h : H.IsSymm) (β : ℝ) (X Y : Sq I) :
    cost H β X Y = spectral h β id X Y := by
  rw [cost,lie_flip,map_neg,state_comm h,spectral,spectral,← neg_div]
  congr 1
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by rw [energy_comm,id]; ring

theorem weight_pos (hb : 0 ≤ β) (x y : ℝ) : 0 ≤ weight β x y * (y-x) := by
  unfold weight
  rcases le_total x y with h|h
  · exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left h (by linarith)))) (sub_nonneg.mpr h)
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left h (by linarith)))) (sub_nonpos.mpr h)

theorem sin_energy (hb : 0 ≤ β) (s t x y a b : ℝ) :
    |weight β x y * Real.sin (s*(y-x)) * a * b -
       weight β x y * Real.sin (t*(y-x)) * a * b| ≤
    |s-t| * (weight β x y * (y-x)*a*a + weight β x y * (y-x)*b*b) := by
  rw [← sub_mul,← sub_mul,← mul_sub,abs_mul,abs_mul,abs_mul]
  calc
    _ ≤ |weight β x y| * |s*(y-x)-t*(y-x)| * |a| * |b| := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le ..) (abs_nonneg _))
        (abs_nonneg _)) (abs_nonneg _)
    _ = |s-t| * (weight β x y * (y-x) * (|a| * |b|)) := by
      rw [← sub_mul,abs_mul,mul_left_comm,← abs_mul,abs_of_nonneg (weight_pos hb x y)]
      ring
    _ ≤ _ := by
      rw [show weight β x y * (y-x)*a*a + weight β x y * (y-x)*b*b =
        weight β x y * (y-x)*(a^2+b^2) by ring]
      gcongr
      · exact weight_pos hb x y
      · nlinarith only [sq_nonneg (|a|-|b|),sq_abs a,sq_abs b,sq_nonneg a,sq_nonneg b]

theorem line_diff [Nonempty I] (h : H.IsSymm) (hb : 0 ≤ β) (X Y : Sq I) (s t : ℝ) :
    |line H β s X Y - line H β t X Y| ≤ |s-t| * (cost H β X X + cost H β Y Y) := by
  rw [line_modes h,line_modes h,cost_modes h,cost_modes h]
  simp only [spectral,id,← sub_div,abs_div,abs_of_pos (positive h β),
    ← add_div,← mul_div_assoc,← sum_add_distrib,← sum_sub_distrib,Finset.mul_sum]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => sin_energy hb s t _ _ _ _)))
    (positive h β).le

end HHM.RT
