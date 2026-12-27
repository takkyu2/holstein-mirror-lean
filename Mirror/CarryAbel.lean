module

public import Mirror.CarryRT
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The movement error after Laplace integration is uniform in all powers of the contraction. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped ComplexConjugate
open MeasureTheory
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {H : Sq I} {A B : CM I} {s : ℝ}

variable [Nonempty I] {M X Y : Sq I} {δ W η β : ℝ}

def toll (η W : ℝ) := (4*η+16)*W^2

theorem damp_step (he : 0 < η) {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-η*s) * (2+4*|s|) ≤ (2+8/η) * Real.exp (-(η/2)*s) := by
  have ht := Real.add_one_le_exp ((η/2)*s)
  have hg : 1 ≤ Real.exp ((η/2)*s) := Real.one_le_exp (by positivity)
  have hb : 4*s ≤ (8/η) * Real.exp ((η/2)*s) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ he]; linarith only [ht]
  have hh : 2+4*|s| ≤ (2+8/η) * Real.exp ((η/2)*s) := by
    rw [abs_of_nonneg hs,add_mul]; linarith only [hg,hb]
  apply (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans
  rw [mul_left_comm,← Real.exp_add,show -η*s+η/2*s = -(η/2)*s by ring]

theorem carry_screened (h : H.IsSymm) (he : 0 < η) (hM : Anchor H M δ)
    (hX : Follows X M W δ) (hY : Follows Y M W δ) (β : ℝ) :
    screened H β η (X*M) Y + screened H β η X (Y*M) ≤ toll η W * δ := by
  have hd := hM.nonneg
  rw [screened,screened,← mul_add,abel,abel,
    ← integral_add (abel_integrable h β he (X*M) Y).integrable
      (abel_integrable h β he X (Y*M)).integrable]
  have hh := half_pos he
  refine le_trans (b:=η^2 * ∫ s in Set.Ioi (0:ℝ), (2+8/η) * Real.exp (-(η/2)*s) * (W^2*δ))
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (sq_nonneg η)) ?_
  · rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le
      (((integrableOn_exp_mul_Ioi (neg_neg_of_pos hh) 0).integrable.const_mul (2+8/η)).mul_const
        (W^2 * δ))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [← mul_add,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (carry_line h hM hX hY β s) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc _ (W^2),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (damp_step he (le_of_lt hs)) (by positivity)
  rw [integral_mul_const,integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hh),mul_zero,
    Real.exp_zero,neg_div_neg_eq,toll]
  exact le_of_eq (by field_simp; ring)

theorem screened_cap (h : H.IsSymm) (he : 0 < η) (hX : ‖X‖ ≤ W) (β : ℝ) :
    screened H β η X X ≤ 2*η*W^2 := by
  have hw := (norm_nonneg _).trans hX
  rw [screened,abel]
  refine le_trans (b:=η^2 * ∫ s in Set.Ioi (0:ℝ), Real.exp (-η*s) * (2*W*W))
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (sq_nonneg η)) ?_
  · rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le
      ((integrableOn_exp_mul_Ioi (neg_neg_of_pos he) 0).integrable.mul_const (2*W*W))
    filter_upwards with s
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left ((line_le h β s X X).trans
      (by gcongr)) (Real.exp_pos _).le
  rw [integral_mul_const,integral_exp_mul_Ioi (neg_neg_of_pos he),mul_zero,Real.exp_zero,neg_div_neg_eq]
  exact le_of_eq (by field_simp)

end HHM.RT
