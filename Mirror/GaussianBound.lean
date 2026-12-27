module

public import Mirror.SmoothOp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The inverse-energy estimate for the actual two-time source. There is no norm assumption on this source. -/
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
variable [Nonempty I] {a β η p : ℝ} {B : Sq I}

theorem gaussian_young (h : H.IsSymm) (hc : Test.Priced H β B p)
    (ha : 131072 ≤ a) (he : 0 < η) (hu : 1 ≤ a*η) (X : Sq I) (s : ℝ) :
    2*s * state H β (lie (smooth h a X) B) ≤ 6 * screened H β η X X + s^2*p := by
  obtain ⟨hb,_,hh,u,hp⟩ := hc
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (sq_nonneg _)))
  have ht := smooth_comm h a X β B
  rw [hb] at ht
  rw [ht,screened_modes h β he,row_modes h hb,spectral,spectral,← mul_div_assoc,
    ← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (positive h _).le
  simp only [Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  linarith only [blur_young hh ha he hu (level h i) (level h j) u
    (fourier h X i j) (s * fourier h B i j)]

theorem gaussian_schwarz (h : H.IsSymm) (hc : Test.Priced H β B p) (hp : 0 < p)
    (ha : 131072 ≤ a) (he : 0 < η) (hu : 1 ≤ a*η) (X : Sq I) :
    state H β (lie (smooth h a X) B) ^ 2 ≤ 6 * p * screened H β η X X := by
  have hh := gaussian_young h hc ha he hu X (state H β (lie (smooth h a X) B) / p)
  field_simp at hh
  linarith only [hh]

end HHM.RT
