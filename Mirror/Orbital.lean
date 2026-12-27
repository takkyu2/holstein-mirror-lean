module

public import Mirror.CellSources
public import Mirror.Glide
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A pair of distinguished sites in a single cell. All regular external weights cancel. Only two adjacent layers in each direction can see the additional matching-label weights. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal
namespace HHM.Cells
open HHM.System
set_option synthInstance.maxSize 8192
variable {n d m K : ℕ} {γ ξ ω r c δ g β : ℝ}

variable {x : Grid n d} {a b : Fin m} {F : Kernel n d m}

structure Exchangeable (F : Kernel n d m) (x : Grid n d) (a b : Fin m) : Prop where
  ne : a ≠ b
  sym : ∀ i j, F i j = F j i
  diag : ∀ i, F i i = 0
  off : ∀ i j, i ≠ (x,a) → i ≠ (x,b) → j ≠ (x,a) → j ≠ (x,b) → F i j = 0
  kill : ∀ i, i ≠ (x,a) → i ≠ (x,b) → F (x,a) i + F (x,b) i = 0

theorem sum_pair {α : Type} [Fintype α] [DecidableEq α] {i j : α} (h : i ≠ j)
    (f : α → ℝ) (hf : ∀ k, k ≠ i → k ≠ j → f k = 0) :
    ∑ k, f k = f i + f j := by
  rw [← sum_subset (subset_univ ({i,j} : Finset α)) (fun k _ hk =>
    hf k (by simp at hk; exact hk.1) (by simp at hk; exact hk.2)),Finset.sum_pair h]

namespace Exchangeable
variable (h : Exchangeable F x a b)
include h

theorem far_row (y : Grid n d) (i : Site n d m) (hi : i ≠ (x,a)) (hj : i ≠ (x,b)) :
    ∑ l, F (y,l) i = 0 := by
  by_cases hy : y = x
  · subst y
    rw [sum_pair h.ne _ (fun k hk hl => h.off _ _ (by simp_all) (by simp_all) hi hj),h.kill i hi hj]
  exact sum_eq_zero fun k _ => h.off _ _ (by simp [hy]) (by simp [hy]) hi hj

theorem away (y z : Grid n d) (hz : z ≠ x) : block F y z = 0 := by
  rw [block,sum_comm]
  exact sum_eq_zero fun k _ => h.far_row y (z,k) (by simp [hz]) (by simp [hz])

theorem others (y z : Grid n d) (hyz : y ≠ z) : block F y z = 0 := by
  by_cases hz : z = x
  · subst z; rw [group_sym F h.sym]; exact h.away _ _ hyz
  exact h.away _ _ hz

theorem at_home : block F x x = 2 * F (x,a) (x,b) := by
  have he (k : Fin m) (ha : k ≠ a) (hb : k ≠ b) : ∑ j, F (x,k) (x,j) = 0 := by
    simp only [h.sym (x,k)]
    exact h.far_row _ _ (by simp_all) (by simp_all)
  rw [block,sum_pair h.ne _ he,← sum_add_distrib,
    sum_pair h.ne _ (fun k hk hl => h.kill (x,k) (by simp_all) (by simp_all)),
    h.diag,h.diag,h.sym (x,b) (x,a)]
  ring

theorem cancel : face F = F (x,a) (x,b) ∧ across F = 0 := by
  have ht := face_eq F h.sym
  have hz : Cells.diag F = 0 := by simp [Cells.diag,h.diag]
  rw [hz,sub_zero,high,sum_eq_single_of_mem x (mem_univ _)
    (fun y _ hy => h.away y y hy),h.at_home] at ht
  exact ⟨by linarith only [ht],sum_eq_zero fun i _ => sum_eq_zero fun y _ =>
    h.others _ _ (step_ne i y).symm⟩

theorem extra (hn : n ≤ 3) (hm : m ≤ 32) (hc : 0 ≤ c)
    (hf : ∀ i j, |F i j| ≤ 36*c) : |along F| ≤ 7000*c := by
  have he (i : Fin n) : |∑ y, ∑ j, F (y,j) (step i y,j)| ≤ 2*(m*(36*c)) := by
    have ht : x ≠ previous i x := fun hh => step_ne i x (by
      conv_lhs => arg 2; rw [hh]
      exact step_previous ..)
    rw [sum_pair ht]
    · refine (abs_add_le _ _).trans ?_
      rw [two_mul]
      refine add_le_add ?_ ?_ <;> refine (abs_sum_le_sum_abs _ _).trans
        ((sum_le_sum (fun _ _ => hf _ _)).trans_eq ?_) <;> simp
    intro y hy hz
    have hj : step i y ≠ x := fun hh => hz (by rw [← hh,previous_step])
    exact sum_eq_zero fun j _ => h.off _ _ (by simp [hy]) (by simp [hy])
      (by simp [hj]) (by simp [hj])
  rw [along]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => he i).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h₁ : (m:ℝ) ≤ 32 := by exact_mod_cast hm
  have h₂ : (n:ℝ) ≤ 3 := by exact_mod_cast hn
  linarith only [hc,mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by norm_num)) hc]

end Exchangeable
end HHM.Cells
