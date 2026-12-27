module

public import Mirror.CellCost
public import Mirror.Torque
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The actual periodic crystal and the sum of point-source responses. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal
namespace HHM.Cells
open HHM.System
set_option synthInstance.maxSize 8192
variable {n d m K : ℕ} {γ ξ ω r c δ g β : ℝ}

def crystal (sh : Shape n d m γ ξ) (K : ℕ) (r : ℝ) {ω : ℝ} (hw : 1 ≤ ω) :
    HHM.System (Site n d m) (Arc n d m) K where
  toNet := Arc.net sh
  ω := ω
  r := r
  freq := by linarith

theorem crystal_ham (sh : Shape n d m γ ξ) (K : ℕ) (r g : ℝ) (hw : 1 ≤ ω) :
    (crystal sh K r hw).ham g = ham n d m K ω r g γ ξ :=
  Arc.identity sh K ω r g

def sites (m : ℕ) (x : Grid n d) : Finset (Site n d m) :=
  univ.map ⟨fun a => (x,a),fun _ _ h => congrArg Prod.snd h⟩

theorem sites_card (m : ℕ) (x : Grid n d) : (sites m x).card = m := by simp [sites]
theorem sites_mem (x : Grid n d) (i : Site n d m) :
    i ∈ sites m x ↔ x = i.1 := by
  rcases i with ⟨y,a⟩
  rw [sites,mem_map]
  change (∃ b ∈ univ, (x,b) = (y,a)) ↔ x = y
  simp

theorem bit_at (x : Grid n d) (i : Site n d m) :
    bit (sites m x) i = if x=i.1 then 1 else 0 := by simp only [bit,sites_mem]

theorem fee_eq (μ : Sq (States (Site n d m) K) →ₗ[ℝ] ℝ) (δ : ℝ) (i j : Site n d m) :
    (∑ x : Grid n d, bilinear μ δ (sites m x) (sites m x) i j) =
      fees (withinD μ δ) (betweenD μ δ) i j := by
  have he (x : Grid n d) :
      bilinear μ δ (sites m x) (sites m x) i j =
      (if x=i.1 then xx μ i j - δ * zz μ i j else 0) +
      (if x=j.1 then xx μ i j - δ * zz μ i j else 0) +
      (if x=i.1 then if i.1=j.1 then 2*(δ*xx μ i j - zz μ i j) else 0 else 0) := by
    rw [bilinear,bit_at,bit_at]
    by_cases hi : x = i.1
    · subst x
      by_cases hj : i.1 = j.1 <;> simp [hj]; ring
    simp only [ite_eq_right hi]
    by_cases hj : x = j.1 <;> simp [hj]
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,fees,withinD,betweenD]
  split <;> ring

variable {μ : Sq (States (Site n d m) K) →ₗ[ℝ] ℝ}
theorem cost_eq (h : Control μ) (sh : Shape n d m γ ξ) (r : ℝ) (hw : 1 ≤ ω) (c δ : ℝ) :
    (∑ x : Grid n d, ∑ e, μ ((crystal sh K r hw).response c δ (sites m x) (sites m x) e)) =
      c * pointCost μ γ ξ δ := by
  rw [sum_comm,pointCost,weighted,Finset.mul_sum]
  apply sum_congr rfl
  intro e _
  simp only [HHM.System.analytic _ h,← Finset.mul_sum,fee_eq]
  rfl

end HHM.Cells
