module

public import Mirror.Rows
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The point-source estimate for the energy-weighted moment. The
charge term cancels or has favorable sign in all four parameter rows. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal
namespace HHM.Cells
open HHM.System
set_option synthInstance.maxSize 8192
variable {n d m K : ℕ} {γ ξ ω r c δ g β : ℝ}

variable {μ : Sq (States (Site n d m) K) →ₗ[ℝ] ℝ}

def withinD (μ : Sq (States (Site n d m) K) →ₗ[ℝ] ℝ) (δ : ℝ) : Kernel n d m :=
  fun i j => 2 * (1+δ) * (xx μ i j - zz μ i j)

def betweenD (μ : Sq (States (Site n d m) K) →ₗ[ℝ] ℝ) (δ : ℝ) : Kernel n d m :=
  fun i j => 2 * (xx μ i j - δ * zz μ i j)

def pointCost (μ : Sq (States (Site n d m) K) →ₗ[ℝ] ℝ) (γ ξ δ : ℝ) :=
  weighted γ ξ (fees (withinD μ δ) (betweenD μ δ))

variable (h : Control μ)
include h

theorem within_eq (δ : ℝ) :
    face (withinD μ δ) = (1+δ)*(high (xx μ)-high (zz μ)) := by
  have he := face_eq (withinD μ δ) (fun i j => by
    rw [withinD,withinD,h.xx_sym i,h.zz_sym i])
  have hz : diag (withinD μ δ) = 0 := by
    simp only [diag,withinD,same_diagonal,sub_self,mul_zero,sum_const_zero]
  rw [hz,sub_zero] at he
  simp only [high,block,withinD,← Finset.mul_sum,sum_sub_distrib] at he ⊢
  linarith only [he]

theorem between_bound (hl : 1 ≤ δ) :
    across (betweenD μ δ) ≤ 2*n*(high (xx μ) + δ * high (zz μ)) := by
  have he : across (betweenD μ δ) = 2 * (across (xx μ) - δ * across (zz μ)) := by
    simp only [across,block,betweenD,← Finset.mul_sum,sum_sub_distrib]
  rw [he]
  have hd : 0 ≤ δ := by linarith
  linarith only [(abs_le.mp (across_X h)).2,
    mul_le_mul_of_nonneg_left (abs_le.mp (across_Z h)).1 hd]

theorem between_abs (hl : 1 ≤ δ) (hu : δ ≤ 8) (i j : Site n d m) :
    |betweenD μ δ i j| ≤ 100 := by
  have hd : 0 ≤ δ := by linarith
  have he : |δ * zz μ i j| ≤ 8 := by
    rw [abs_mul,abs_of_nonneg hd]
    exact (mul_le_mul hu (h.zz_abs ..) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [betweenD,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [abs_sub (xx μ i j) (δ*zz μ i j),he,h.xx_abs i j]

theorem H7 (sh : Shape n d m γ ξ) (hg : 0 ≤ γ) (hx : 0 ≤ ξ)
    (hx' : ξ ≤ 10^(-16:ℤ)) (hl : 1 ≤ δ) (hu : δ ≤ 8) :
    (m:ℝ) * pointCost μ γ ξ δ ≤
      (γ*(1+δ) + 2*n)*high (xx μ) + (2*n*δ - γ*(1+δ))*high (zz μ) +
      err*size n d m := by
  have he := bonus_small sh.dim sh.pos hx hx' _ (between_abs h hl hu)
  rw [pointCost,weighted_eq sh.pos hg,within_eq h]
  linarith only [between_bound h hl,(abs_le.mp he).2]

omit h in
theorem Row.point (r : Row n m γ δ) (_hl : 1 ≤ δ) :
    γ*(1+δ) + 2*n ≤ 4.08*m ∧ 2*n*δ ≤ γ*(1+δ) := by
  cases r <;> constructor <;> norm_num <;> linarith

theorem point_bound (sh : Shape n d m γ ξ) (r : Row n m γ δ) (hx : 0 ≤ ξ)
    (hx' : ξ ≤ 10^(-16:ℤ)) (hl : 1 ≤ δ) :
    pointCost μ γ ξ δ ≤ 4.08*high (xx μ) + err*size n d m := by
  have he := H7 h sh r.params.1 hx hx' hl r.params.2.2.1
  have hm : (1:ℝ) ≤ m := by exact_mod_cast sh.pos
  have hz := mul_le_mul_of_nonneg_right (r.point hl).2 (Z_pos h)
  have ha := mul_le_mul_of_nonneg_right (r.point hl).1 (X_pos h)
  have hb := mul_le_mul_of_nonneg_right hm
    (mul_nonneg (by norm_num [err] : 0 ≤ err) (size_pos n d sh.pos).le)
  apply le_of_mul_le_mul_left _ (by linarith only [hm] : (0:ℝ) < m)
  linarith only [he,hz,ha,hb]

end HHM.Cells
