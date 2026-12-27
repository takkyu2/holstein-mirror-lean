module

public import Mirror.BlurBand
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Scalar Schwarz inequality for the Gaussian commutator and screened energy. -/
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
variable {N : ℕ} {a β η x y : ℝ}
theorem price_up (h : Fits β N) (ha : 131072 ≤ a) (he : 0 < η) (hu : 1 ≤ a*η)
    (hxy : x ≤ y) (u : Fin (N+1)) :
    (weight β x y * blur a (y-x))^2 ≤ 6 * (weight β x y * damp η (y-x)) * loadK β x y u := by
  have hb : 0 ≤ β := by linarith only [h.wide]
  have hw : 0 ≤ weight β x y := sub_nonneg.mpr <| Real.exp_le_exp.mpr <|
    mul_le_mul_of_nonpos_left hxy (by linarith only [hb])
  have hl : weight β x y * (blur a (y-x)^2 * ((y-x)^2 + η^2)) ≤
      6 * (y-x) * loadK β x y u * η^2 := by
    refine (mul_le_mul_of_nonneg_left (blur_range ha hu (sub_nonneg.mpr hxy)) hw).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (paid_weight h hxy u) (sq_nonneg η)]
  unfold damp response
  have hv : 0 < (y-x)^2 + η^2 := by positivity
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hl hw]

theorem price_pair (h : Fits β N) (ha : 131072 ≤ a) (he : 0 < η) (hu : 1 ≤ a*η)
    (x y : ℝ) (u : Fin (N+1)) :
    (weight β x y * blur a (y-x))^2 ≤ 6 * (weight β x y * damp η (y-x)) * loadK β x y u := by
  rcases le_total x y with h'|h'
  · exact price_up h ha he hu h' u
  have hh := price_up h ha he hu h' u
  have hw : weight β y x = -weight β x y := by rw [weight,weight,neg_sub]
  have hd : damp η (x-y) = -damp η (y-x) := by
    rw [damp,damp,response,response,← neg_sub y,neg_sq,neg_div,mul_neg]
  rw [hw,hd,← neg_sub y,blur_even,neg_mul,neg_sq,neg_mul_neg,loadK,K_swap β y] at hh
  exact hh

theorem damp_pos (hb : 0 ≤ β) (η x y : ℝ) : 0 ≤ weight β x y * damp η (y-x) := by
  rw [damp,mul_left_comm,response_eq]
  exact mul_nonneg (sq_nonneg _) (div_nonneg (weight_pos hb x y) (by positivity))

theorem blur_young (h : Fits β N) (ha : 131072 ≤ a) (he : 0 < η) (hu : 1 ≤ a*η)
    (x y : ℝ) (u : Fin (N+1)) (r s : ℝ) :
    2 * weight β x y * blur a (y-x) * r * s ≤
      6 * (weight β x y * damp η (y-x)) * r^2 + loadK β x y u * s^2 := by
  have hl := (mul_nonneg (show 0 ≤ 65536*(N:ℝ) by positivity) (K_pos β x y (β/2)).le).trans
    (center_band β x y u)
  have hw := damp_pos (by linarith only [h.wide] : 0 ≤ β) η x y
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right (price_pair h ha he hu x y u)
    (show 0 ≤ r^2*s^2 by positivity),
    sq_nonneg (6 * (weight β x y * damp η (y-x)) * r^2-loadK β x y u*s^2)]

end HHM.RT
