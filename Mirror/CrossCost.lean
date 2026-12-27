module

public import Mirror.Budget3D
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Cost of a pair of different cells. The charge term is kept until it can be combined with its same-cell counterpart. -/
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

def crossD (μ : Sq (States (Site n d m) K) →ₗ[ℝ] ℝ) (δ : ℝ) : Kernel n d m :=
  fun i j => 2 * (δ * xx μ i j - zz μ i j)

def crossCost (μ : Sq (States (Site n d m) K) →ₗ[ℝ] ℝ) (γ ξ δ : ℝ) :=
  weighted γ ξ (fees 0 (crossD μ δ))

variable (h : Control μ)
include h

theorem cross_bound (hl : 1 ≤ δ) :
    across (crossD μ δ) ≤ 2*n*(δ*high (xx μ) + high (zz μ)) := by
  have he : across (crossD μ δ) = 2 * (δ*across (xx μ) - across (zz μ)) := by
    simp only [across,block,crossD,← Finset.mul_sum,sum_sub_distrib]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (across_X h)).2 (by linarith : 0 ≤ δ),
    (abs_le.mp (across_Z h)).1]

theorem cross_abs (hl : 1 ≤ δ) (hu : δ ≤ 8) (i j : Site n d m) :
    |crossD μ δ i j| ≤ 100 := by
  have hd : 0 ≤ δ := by linarith
  have he : |δ * xx μ i j| ≤ 8 := by
    rw [abs_mul,abs_of_nonneg hd]
    exact (mul_le_mul hu (h.xx_abs ..) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [crossD,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [abs_sub (δ*xx μ i j) (zz μ i j),he,h.zz_abs i j]

theorem off_diag (sh : Shape n d m γ ξ) (hg : 0 ≤ γ) (hx : 0 ≤ ξ)
    (hx' : ξ ≤ 10^(-16:ℤ)) (hl : 1 ≤ δ) (hu : δ ≤ 8) :
    (m:ℝ) * crossCost μ γ ξ δ ≤ 2*n*(δ*high (xx μ) + high (zz μ)) + err*size n d m := by
  have he := bonus_small sh.dim sh.pos hx hx' _ (cross_abs h hl hu)
  rw [crossCost,weighted_eq sh.pos hg,show face (0:Kernel n d m) = 0 by simp [face],
    mul_zero,zero_add]
  exact add_le_add (cross_bound h hl) (abs_le.mp he).2

omit h in
theorem plane_calc {X Z V A B a b : ℝ} (row : Row 2 m γ δ) (hl : 1 ≤ δ)
    (hx : 0 ≤ X) (hz : 0 ≤ Z) (hv : 0 ≤ V)
    (hA : (m:ℝ)*A ≤ (γ*(1+δ)+2*2)*X + (2*2*δ-γ*(1+δ))*Z + err*V)
    (hB : (m:ℝ)*B ≤ 2*2*(δ*X+Z) + err*V)
    (ha : 1 ≤ a ∧ a ≤ 1.32) (hb : 0 ≤ b ∧ b ≤ 0.41) :
    a*A + b*B ≤ 4.4*X + 2*err*V := by
  have hm : (m:ℝ) ≥ 1 := by exact_mod_cast (show 1 ≤ m by have := row.params; omega)
  have hs : γ = 4 := by cases row <;> rfl
  rw [hs] at hA
  have hip := mul_nonneg (by norm_num [err] : 0 ≤ err) hv
  have hd := mul_nonneg (by linarith : 0 ≤ δ) hx
  have ht := mul_le_mul_of_nonneg_left hA (by linarith [ha.1] : 0 ≤ a)
  have hu := mul_le_mul_of_nonneg_left hB hb.1
  apply le_of_mul_le_mul_left _ (by linarith : 0 < (m:ℝ))
  have he : (1.32*(4*(1+δ)+4) + 0.41*4*δ) * X ≤ (m:ℝ)*(4.4*X) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by cases row <;> norm_num <;> linarith) hx
  linarith only [ht,hu,he,hz,mul_le_mul_of_nonneg_right ha.1 hz,
    mul_le_mul_of_nonneg_right ha.2 hx,mul_le_mul_of_nonneg_right ha.2 hd,
    mul_le_mul_of_nonneg_right hb.2 hz,mul_le_mul_of_nonneg_right hb.2 hd,
    mul_le_mul_of_nonneg_right ha.2 hip,mul_le_mul_of_nonneg_right hb.2 hip,
    mul_le_mul_of_nonneg_right hm hip,hip]

end HHM.Cells
