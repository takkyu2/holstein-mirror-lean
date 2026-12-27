module

public import Mirror.SmoothOp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Thermal cost of removing the high energy differences, uniform down to zero temperature. -/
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

variable {β d : ℝ}
def penalty (a : ℝ) := 2*(1+a^2)

theorem blur_shrink (a : ℝ) (d : ℝ) :
    (blur a d - 1)^2 ≤ 1 ∧ (blur a d - 1)^2 ≤ a^2*d^2 := by
  have hg : (blur a d-1)^2 ≤ 1-blur a d := by
    nlinarith only [mul_nonneg (blur_pos a d).le (sub_nonneg.mpr (blur_le a d))]
  refine ⟨hg.trans (by linarith only [blur_pos a d]),hg.trans ?_⟩
  unfold blur
  linarith only [Real.add_one_le_exp (-(a*d)^2)]

theorem price_fall (hb : 1 ≤ β) (hd : 0 ≤ d) :
    d^2 ≤ (1+d)*((1-Real.exp (-β*d))*d) := by
  have ht : 1+d ≤ Real.exp (β*d) := by
    linarith only [mul_le_mul_of_nonneg_right hb hd, Real.add_one_le_exp (β*d)]
  have hg : (1+d)*Real.exp (-β*d) ≤ 1 := by
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    exact ht
  linarith only [mul_le_mul_of_nonneg_right hg hd]

theorem blur_fall (hb : 1 ≤ β) (hd : 0 ≤ d) (a : ℝ) :
    (blur a d - 1)^2 ≤ penalty a * ((1-Real.exp (-β*d))*d) := by
  have hz : 0 ≤ 1-Real.exp (-β*d) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [hb,hd]))
  have hp := price_fall hb hd
  unfold penalty
  rcases le_total d 1 with h|h
  · apply (blur_shrink a d).2.trans
    have hw : d^2 ≤ 2*((1-Real.exp (-β*d))*d) :=
      hp.trans (mul_le_mul_of_nonneg_right (by linarith only [h]) (by positivity))
    linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg a),mul_nonneg hz hd]
  apply (blur_shrink a d).1.trans
  have hw : 1 ≤ 2*((1-Real.exp (-β*d))*d) := by
    apply le_of_mul_le_mul_left _ (by linarith only [h] : 0 < d)
    linarith only [hp,mul_le_mul_of_nonneg_right h (mul_nonneg hz hd),
      mul_le_mul_of_nonneg_right h hd]
  linarith only [hw,mul_nonneg (sq_nonneg a) (mul_nonneg hz hd)]

theorem blur_price (hb : 1 ≤ β) (a x y : ℝ) :
    Real.exp (-β*y) * (blur a (y-x) - 1)^2 ≤ penalty a * (weight β x y * (y-x)) := by
  have ht {u v : ℝ} (h : u ≤ v) : Real.exp (-β*u) * (blur a (v-u)-1)^2 ≤
      penalty a * (weight β u v * (v-u)) := by
    have hh := mul_le_mul_of_nonneg_left (blur_fall hb (sub_nonneg.mpr h) a) (Real.exp_pos (-β*u)).le
    rw [mul_left_comm,← mul_assoc (Real.exp _),mul_sub (Real.exp _),mul_one,← Real.exp_add,
      show -β*u + -β*(v-u) = -β*v by ring] at hh
    exact hh
  rcases le_total x y with h|h
  · apply le_trans _ (ht h)
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      h (by linarith only [hb]))) (sq_nonneg _)
  rw [← neg_sub x,blur_even,show weight β x y = -weight β y x by rw [weight,weight,neg_sub],
    neg_mul_neg]
  exact ht h

end HHM.RT
