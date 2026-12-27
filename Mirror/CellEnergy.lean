module

public import Mirror.Weighted
public import Mirror.Grams
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! From the local trial bound to a lower bound on the cell moments.
The three-site estimate will keep the positive longitudinal term. -/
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

theorem high_score (μ : Sq (States (Site n d m) K) →ₗ[ℝ] ℝ) (δ : ℝ) :
    high (score μ δ) = size n d m + δ*high (zz μ) - 2*high (xx μ) := by
  simp only [score,xx,zz,high,block,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,size,vol]
  ring

theorem across_score (μ : Sq (States (Site n d m) K) →ₗ[ℝ] ℝ) (δ : ℝ) :
    across (score μ δ) = across (score μ 1) + (δ-1)*across (zz μ) := by
  simp only [score,zz,across,block,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum]
  ring

variable (h : Control μ)
include h

theorem score_diag (hl : 1 ≤ δ) (i : Site n d m) : score μ δ i i ≤ δ-1+err := by
  have hu := (abs_le.mp (h.xx_abs i i)).2
  change 1 + δ * zz μ i i - 2 * xx μ i i ≤ _
  rw [same_diagonal]
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hl),h.even_lower i]

theorem diag_bound (hl : 1 ≤ δ) :
    diag (score μ δ) ≤ (δ-1+err)*vol n d*m := by
  rw [diag]
  refine (sum_le_sum fun _ _ => sum_le_sum fun _ _ => score_diag h hl _).trans_eq ?_
  rw [sum_const,sum_const,card_univ,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,
    vol]
  ring

theorem across_lower (hd : 0 < d) :
    -2 * vol n d * m - 4*err*n*size n d m ≤ 2 * across (score μ 1) := by
  have he (x : Grid n d) (a : Fin m) :
      -2 - 2*err*Fintype.card (Bool × Fin n × Fin m) ≤ starSum (score μ 1) x a :=
    h.star (x,a) _ (nbr_inj hd x) (fun z h => nbr_ne x _ _ (congrArg Prod.fst h))
  rw [← star_count _ (h.score_sym _)]
  refine le_trans ?_ (sum_le_sum fun x _ => sum_le_sum fun a _ => he x a)
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,vol,size]
  exact le_of_eq (by ring)

theorem H6 (sh : Shape n d m γ ξ) (hg : 0 ≤ γ) (hx : 0 ≤ ξ) (hx' : ξ ≤ 10^(-16:ℤ))
    (hl : 1 ≤ δ) (hu : δ ≤ 8)
    (he : weighted γ ξ (score μ δ) ≤ 0.0101 * Fintype.card (Site n d m)) :
    (γ - 0.0202 - (4*n+2)*err) * size n d m +
      (γ*δ - 2*n*(δ-1))*high (zz μ) - (γ*(δ-1+err) + 2)*vol n d*m ≤
      2*γ*high (xx μ) := by
  have hh := weighted_eq (ξ:=ξ) sh.pos hg (score μ δ) (score μ δ)
  have hf : fees (score μ δ) (score μ δ) = score μ δ := by funext i j; simp [fees]
  rw [hf,across_score] at hh
  have hg' := face_eq _ (h.score_sym δ)
  rw [high_score] at hg'
  have hb := (abs_le.mp (bonus_small sh.dim sh.pos hx hx' (score μ δ)
    (fun i j => (h.score_abs hl hu i j).trans (by norm_num)))).1
  rw [cardinal] at he
  have hp := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) m)
  rw [hh] at hp
  have hz := mul_le_mul_of_nonneg_left (abs_le.mp (across_Z h)).1 (sub_nonneg.mpr hl)
  have hc := mul_le_mul_of_nonneg_left (diag_bound h hl) hg
  have hd := across_lower h sh.box
  have ha := congrArg (γ * ·) hg'
  unfold size at hd ha hb ⊢
  linarith only [hp,hb,hz,hc,hd,ha]

end HHM.Cells
