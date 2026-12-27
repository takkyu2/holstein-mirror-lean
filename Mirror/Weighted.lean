module

public import Mirror.Sums
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact weighted-edge decomposition with the extra like-label
channel isolated. No invariance under permutations of just one cell is used. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal
namespace HHM.Cells
open HHM.System
variable {n d m K : ℕ} {γ ξ ω r c δ g β : ℝ}

def fees (F H : Kernel n d m) (i j : Site n d m) :=
  if i.1 = j.1 then F i j else H i j

def weighted (γ ξ : ℝ) (F : Kernel n d m) :=
  ∑ e : Arc n d m, (Arc.strength γ ξ e)^2 * F (Arc.src e) (Arc.dst e)

def bonus (ξ : ℝ) := (1+ξ)^2-1

theorem inner_sq (hp : 0 < m) (hg : 0 ≤ γ) (x : Grid n d) (p : Triangle m) :
    (m:ℝ)*Arc.strength γ ξ (.inl (x,p))^2 = γ := by
  rw [Arc.strength,inside,ite_eq_right p.2.ne,mul_one,mul_pow,paint,sq (symbol ..),
    symbol_sq,one_mul,Real.sq_sqrt (by positivity),mul_div_cancel₀]
  positivity

theorem outer_sq (hp : 0 < m) (i : Fin n) (x : Grid n d) (a b : Fin m) :
    (m:ℝ)*Arc.strength γ ξ (.inr (i,x,a,b))^2 = 1 + if b=a then bonus ξ else 0 := by
  rw [Arc.strength,link,mul_one,div_pow,mul_pow,direction,sq (symbol ..),symbol_sq,one_mul,
    Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
  unfold channel bonus
  by_cases h : a = b
  · subst b; simp
  simp [h,Ne.symm h]

theorem weighted_eq (hp : 0 < m) (hg : 0 ≤ γ) (F H : Kernel n d m) :
    (m:ℝ) * weighted γ ξ (fees F H) =
      γ * face F + (across H + bonus ξ * along H) := by
  rw [weighted,Finset.mul_sum,Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type,face,Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun p _ => by
      rw [← mul_assoc,inner_sq hp hg,Arc.src,Arc.dst,fees,ite_eq_left rfl]
  have hs (i : Fin n) (x : Grid n d) : x ≠ step i x := (step_ne i x).symm
  simp only [Fintype.sum_prod_type,← mul_assoc (m:ℝ) (_^2),outer_sq hp,Arc.src,Arc.dst,
    fees,hs,ite_false,add_mul,one_mul,ite_mul,zero_mul,sum_add_distrib,
    sum_ite_eq',mem_univ,ite_true,← Finset.mul_sum,across,block,along]

theorem bonus_abs (hp : 0 ≤ ξ) (hq : ξ ≤ 10^(-16:ℤ)) :
    |bonus ξ| ≤ 3*10^(-16:ℤ) := by
  have hh := pow_le_pow_left₀ hp hq 2
  rw [bonus]
  norm_num at hq hh ⊢
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem along_abs (H : Kernel n d m) (hh : ∀ i j, |H i j| ≤ 100) :
    |along H| ≤ n * vol n d * m * 100 := by
  rw [along]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => hh (x,a) (step i x,a)))) ?_)
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,vol,mul_assoc,le_refl]

theorem bonus_small (hn : n ≤ 3) (hp : 0 < m) (hx : 0 ≤ ξ) (hx' : ξ ≤ 10^(-16:ℤ))
    (H : Kernel n d m) (hh : ∀ i j, |H i j| ≤ 100) :
    |bonus ξ * along H| ≤ err * size n d m := by
  rw [abs_mul]
  have hv := vol_pos n d
  refine (mul_le_mul (bonus_abs hx hx') (along_abs H hh) (abs_nonneg _) (by norm_num)).trans ?_
  have ht : (n:ℝ) ≤ 3 := by exact_mod_cast hn
  have hs : (1:ℝ) ≤ m := by exact_mod_cast hp
  have ha : 0 ≤ vol n d * m := by positivity
  norm_num [err,size]
  linarith only [mul_le_mul_of_nonneg_right ht ha,mul_le_mul_of_nonneg_right hs ha,ha]

end HHM.Cells
