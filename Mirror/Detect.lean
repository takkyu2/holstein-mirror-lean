module

public import Plaquette.PathGrade
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A quantitative response to a pair twist from a small angle
and two approximately equal vectors with different seam charges. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Surface Plaquette.Surface.Phase
open scoped Kronecker
namespace HHM.Wind
set_option synthInstance.maxSize 8192

variable {I : Type} [Fintype I] {r j x : I → ℝ} {S T : Sq I} {u z : ℝ}

structure Bounds (x : I → ℝ) (T S : Sq I) (u z : ℝ) : Prop where
  base : size x ≤ 2*z
  front : size (T *ᵥ x) ≤ 4*z
  back : size (S *ᵥ x) ≤ 4*z
  gap : size ((T-S) *ᵥ x) ≤ 3*u^2*z
  lower : 0.002*z ≤ x ⬝ᵥ ((T*S) *ᵥ x)

theorem guard (hu : 0 < u) (hi : u ≤ 10^(-12:ℤ)) (hz : 0 < z)
    (hf : Charges T S (400*u)) (h : Bounds x T S u z) :
    Control T S x 3 (4*u) z := by
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hi 2) hz.le
  have ht := mul_le_mul_of_nonneg_left h.base (sq_nonneg u)
  have hp : 0 < u^2*z := by positivity
  norm_num at he
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold Phase.Small; linarith only [h.back,hz]
  · unfold Phase.Small; linarith only [h.back,hf.right x,ht,he,hz]
  · unfold Phase.Small; linarith only [h.front,hf.left x,ht,he,hz]
  · unfold Phase.Small; linarith only [h.gap,hp]
  · unfold Phase.Small; linarith only [h.gap,hf.both x,ht,hp]

def angle (u : ℝ) := 4*(10000*u)

theorem detect (hu : 0 < u) (hi : u ≤ 10^(-12:ℤ)) (hz : 0 < z)
    (hb : Bridge r j x T S) (hf : Charges T S (400*u)) (h : Bounds x T S u z)
    (hd : size ((T*S) *ᵥ x) ≤ 10^16*z) :
    (10:ℝ)^(-24:ℤ)*z < 2*(size x - x ⬝ᵥ (cs (angle u) j*x)) := by
  have ha := guard hu hi hz hf h
  have ht := ha.three
  rw [Phase.Small] at ht
  have hm : Phase.Small ((T*S)ᵀ *ᵥ x) (2*10^8) z := by
    have he : size (Tᵀ *ᵥ x) + size (S *ᵥ x) ≤ 13*z := by linarith only [ht,h.back]
    have hv := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le hi 2) hz.le
    norm_num at hv
    unfold Phase.Small
    linarith only [hf.left.combine hf.right hf.swap x,hd,
      mul_le_mul_of_nonneg_left he (sq_nonneg u),hv,hz]
  by_contra! hh
  have hx : Phase.Small (x - cs (angle u) j*x) (10^(-12:ℤ)) z :=
    (missing _ _ _).trans (hh.trans_eq (by norm_num))
  have hv := (abs_le.mp (hx.pair hm (by norm_num) (by norm_num) hz.le)).2
  rw [sub_dotProduct,dotProduct_comm x,transpose_dot] at hv
  norm_num at hv
  rw [← transpose_mul] at hv
  have hl : 0.001*z ≤ (cs (angle u) j*x) ⬝ᵥ ((T*S)ᵀ *ᵥ x) := by
    linarith only [hv,h.lower,hz]
  norm_num at hi
  obtain ⟨hs,hc⟩ := small_angle (by positivity : 0 < 10000*u) (by linarith)
  have hn : 0 ≤ Real.sin (angle u) := by unfold angle; linarith only [hs,hu]
  have hy := (mul_le_mul_of_nonneg_left hl hn).trans
    (hb.upper ha (by norm_num) (by positivity) hz.le (angle u))
  unfold angle at hy
  linarith only [hy,mul_le_mul_of_nonneg_right hi (show 0 ≤ u*z by positivity),
    mul_le_mul_of_nonneg_right hs hz.le,mul_le_mul_of_nonneg_right hc hz.le,
    show 0 < u*z by positivity]

end HHM.Wind
