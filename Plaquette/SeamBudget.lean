module

public import Plaquette.SineCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Convert the small one-sided CAR costs into the bounds required for the two-face identity. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker


namespace Phase
variable {I : Type} [Fintype I]


def Fee (T : Sq I) (k : ℝ) :=
  ∀ x, size (Tᵀ *ᵥ x) - size (T *ᵥ x) ≤ k*size x

variable {r j x : I → ℝ} {S T : Sq I} {u p z k : ℝ}

theorem Fee.relax {e : ℝ} (h : Fee T k) (hk : k ≤ e) : Fee T e :=
  fun y => (h y).trans (mul_le_mul_of_nonneg_right hk (size_pos _))

theorem Fee.combine (h : Fee T k) (hs : Fee S k) (hc : Commute S Tᵀ) (x : I → ℝ) :
    size ((T*S)ᵀ *ᵥ x) ≤ size ((T*S) *ᵥ x) + k*(size (Tᵀ *ᵥ x) + size (S *ᵥ x)) := by
  have ha := hs (Tᵀ *ᵥ x)
  rw [mulVec_mulVec,mulVec_mulVec x S Tᵀ,hc.eq] at ha
  have hb := h (S *ᵥ x)
  rw [mulVec_mulVec,mulVec_mulVec] at hb
  rw [transpose_mul]
  linarith only [ha,hb]

structure Charges (T S : Sq I) (u : ℝ) : Prop where
  left : Fee T (0.000011*u^2)
  right : Fee S (0.000011*u^2)
  both : Fee (T-S) (0.000022*u^2)
  swap : Commute S Tᵀ

end Phase

end Surface
end Plaquette
