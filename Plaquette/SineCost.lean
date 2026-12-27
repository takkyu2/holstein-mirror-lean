module

public import Plaquette.SineProbe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Lower bound on the loss of vacuum overlap from slow motion between the two layers. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


namespace Phase
variable {I : Type} [Fintype I]


variable {r j x : I → ℝ} {S T : Sq I} {u p z a b : ℝ}

structure Control (T S : Sq I) (x : I → ℝ) (a b z : ℝ) : Prop where
  one : Small (S *ᵥ x) a z
  two : Small (Sᵀ *ᵥ x) a z
  three : Small (Tᵀ *ᵥ x) a z
  gap : Small ((T-S) *ᵥ x) b z
  back : Small ((T-S)ᵀ *ᵥ x) b z

theorem Bridge.upper (h : Bridge r j x T S) (hc : Control T S x a b z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) (α : ℝ) :
    Real.sin α * ((cs α j*x) ⬝ᵥ ((T*S)ᵀ *ᵥ x)) ≤
      2*a*b*z + |Real.cos α-1| *(a^2*z) := by
  have hs : Small (r * (S *ᵥ x)) a z := le_trans (h.right.mass h.quiet).le hc.one
  have ht : Small (r * (Sᵀ *ᵥ x)) a z := le_trans (h.right.tr.mass h.quiet).le hc.two
  have he := ((hc.three.sin α j).pair hs ha ha hz)
  have hmul := mul_le_mul_of_nonneg_left he (abs_nonneg (Real.cos α - 1))
  rw [← abs_mul] at hmul
  rw [h.sine]
  linarith only [(le_abs_self _).trans ((hc.back.sin α j).pair hs hb ha hz),
    (le_abs_self _).trans ((ht.sin α j).pair hc.gap ha hb hz),(le_abs_self _).trans hmul]


end Phase

end Surface
end Plaquette
