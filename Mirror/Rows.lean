module

public import Mirror.CellEnergy
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Numerical margins in the two small cells and in the two unit-frequency
examples. The longitudinal term is needed for the three-site cell. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal
namespace HHM.Cells
open HHM.System
set_option synthInstance.maxSize 8192
variable {n d m K : ℕ} {γ ξ ω r c δ g β : ℝ}

inductive Row : ℕ → ℕ → ℝ → ℝ → Prop
  | three {δ : ℝ} (hi : δ ≤ 1.01) : Row 3 3 (31/10) δ
  | four {δ : ℝ} (hi : δ ≤ 1.01) : Row 2 4 4 δ
  | bigCube {δ : ℝ} (hi : δ ≤ 8) : Row 3 32 6 δ
  | bigPlane {δ : ℝ} (hi : δ ≤ 8) : Row 2 32 4 δ

theorem Row.params (r : Row n m γ δ) :
    0 ≤ γ ∧ γ ≤ 6 ∧ δ ≤ 8 ∧ 3 ≤ m ∧ m ≤ 32 ∧ n ≤ 3 := by
  cases r <;> norm_num <;> linarith

def xMin (m : ℕ) : ℝ := if m=3 then 0.44 else if m=4 then 0.433 else 0.3801

theorem Row.lower {X Z V : ℝ} (r : Row n m γ δ) (hv : 0 ≤ V) (hz : 0 ≤ Z)
    (ho : m = 3 → (1-3*err)*V ≤ Z)
    (ha : (γ - 0.0202 - (4*n+2)*err) * (V * (m:ℝ)^2) +
      (γ*δ - 2*n*(δ-1))*Z - (γ*(δ-1+err) + 2)*V*m ≤ 2*γ*X) :
    xMin m * (V * (m:ℝ)^2) ≤ X := by
  cases r with
  | three h =>
    specialize ho rfl
    norm_num [err,xMin] at ho ha ⊢
    linarith only [ha,hv,ho,mul_le_mul_of_nonneg_right h hz,mul_le_mul_of_nonneg_right h hv]
  | four h =>
    norm_num [err,xMin] at ha ⊢
    linarith only [ha,hv,hz,mul_le_mul_of_nonneg_right h hv]
  | bigCube h =>
    norm_num [err,xMin] at ha ⊢
    linarith only [ha,hv,hz,mul_le_mul_of_nonneg_right h hv]
  | bigPlane h =>
    norm_num [err,xMin] at ha ⊢
    linarith only [ha,hv,hz,mul_le_mul_of_nonneg_right h hv]

variable {μ : Sq (States (Site n d m) K) →ₗ[ℝ] ℝ}
theorem cell_lower (sh : Shape n d m γ ξ) (r : Row n m γ δ) (h : Control μ)
    (hx : 0 ≤ ξ) (hx' : ξ ≤ 10^(-16:ℤ)) (hl : 1 ≤ δ)
    (he : weighted γ ξ (score μ δ) ≤ 0.0101 * Fintype.card (Site n d m)) :
    xMin m * size n d m ≤ high (xx μ) :=
  r.lower (vol_pos ..).le (Z_pos h) (Z_odd h)
    (H6 h sh r.params.1 hx hx' hl r.params.2.2.1 he)

end HHM.Cells
