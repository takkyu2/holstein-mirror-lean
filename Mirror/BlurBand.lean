module

public import Mirror.Screened
public import Mirror.MixedClock
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A Gaussian energy filter makes the inverse nonzero-frequency multiplier affordable from one off-centre heat row. -/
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

open Time.Band
variable {N : ℕ} {a β η x y d : ℝ}

def blur (a d : ℝ) := Real.exp (-(a*d)^2)

theorem blur_pos (a d : ℝ) : 0 < blur a d := Real.exp_pos _
theorem blur_le (a d : ℝ) : blur a d ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
theorem blur_even (a d : ℝ) : blur a (-d) = blur a d := by rw [blur,blur,mul_neg,neg_sq]

theorem blur_range (ha : 131072 ≤ a) (hu : 1 ≤ a*η) (hd : 0 ≤ d) :
    blur a d ^ 2 * (d^2+η^2) ≤ 3 * fade d 131072 * η^2 := by
  have hi : (d^2+η^2) ≤ Real.exp ((a*d)^2) * η^2 := by
    have hp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((a*d)^2)) (sq_nonneg η)
    linarith only [hp,mul_le_mul_of_nonneg_left
      (one_le_pow₀ hu (n:=2)) (sq_nonneg d)]
  have hy : blur a d ≤ 3 * fade d 131072 := by
    have hx : -(a*d)^2 ≤ 1 + -131072 * d := by
      linarith only [mul_le_mul_of_nonneg_right ha hd,sq_nonneg (a*d-1/2)]
    refine (Real.exp_le_exp.mpr hx).trans ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_d9]) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left hi (sq_nonneg (blur a d))).trans ?_
  rw [sq,← mul_assoc, mul_assoc (blur a d),show blur a d * Real.exp ((a*d)^2) = 1 by
    rw [blur,Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne'],mul_one]
  exact mul_le_mul_of_nonneg_right hy (sq_nonneg _)

theorem paid_weight (h : Fits β N) (hxy : x ≤ y) (u : Fin (N+1)) :
    weight β x y * fade (y-x) 131072 ≤ 2 * (y-x) * loadK β x y u := by
  have hd := sub_nonneg.mpr hxy
  have hh : 1 - fade (y-x) β ≤ 2 * (1-fade (y-x) (65536*N)) := by
    have hm := fade_anti hd h.thin
    have hi := fade_add (y-x) (β/2) (β/2)
    rw [add_halves] at hi
    linarith only [hi,hm,sq_nonneg (1-fade (y-x) (β/2))]
  have hw : weight β x y = Real.exp (-β*x) * (1-fade (y-x) β) := by
    rw [weight,mul_sub,mul_one,fade,← Real.exp_add,show -β*x+ -β*(y-x) = -β*y by ring]
  rw [hw]
  linarith only [load_price h hxy u,mul_le_mul_of_nonneg_left hh
    (mul_nonneg (Real.exp_pos (-β*x)).le (fade_pos (y-x) 131072).le)]

end HHM.RT
