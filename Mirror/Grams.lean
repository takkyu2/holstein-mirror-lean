module

public import Mirror.Sums
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Spatial sums of square observables. All inequalities hold without
assuming translation symmetry within the finite Gibbs state. -/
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

def corr (μ : Sq (States (Site n d m) K) →ₗ[ℝ] ℝ)
    (A : Site n d m → Sq (States (Site n d m) K)) : Kernel n d m := fun i j => μ (A i*A j)
def total (A : Site n d m → Sq (States (Site n d m) K)) (x : Grid n d) := ∑ a, A (x,a)

variable (h : Control μ)
include h

omit h in
theorem gram (A : Site n d m → Sq (States (Site n d m) K))
    (ha : ∀ i, (A i)ᵀ = A i) (x y : Grid n d) :
    block (corr μ A) x y = μ ((total A x)ᵀ * total A y) := by
  simp only [block,corr,total,transpose_sum,ha,Finset.sum_mul,Finset.mul_sum,map_sum]
  exact sum_comm

theorem high_pos (A : Site n d m → Sq (States (Site n d m) K))
    (ha : ∀ i, (A i)ᵀ = A i) : 0 ≤ high (corr μ A) := by
  rw [high]
  exact sum_nonneg fun x _ => by rw [gram (μ:=μ) A ha]; exact h.toLaw.square _

theorem across_bound (A : Site n d m → Sq (States (Site n d m) K))
    (ha : ∀ i, (A i)ᵀ = A i) : |across (corr μ A)| ≤ n * high (corr μ A) := by
  let F := corr μ A
  have he (x y : Grid n d) : 2*|block F x y| ≤ block F x x + block F y y := by
    simp only [F,gram (μ:=μ) A ha]
    have hm := h.toLaw.square (total A x - total A y)
    have hp := h.toLaw.square (total A x + total A y)
    simp only [transpose_sub,transpose_add,sub_mul,mul_sub,add_mul,mul_add,map_add,map_sub,
      h.toLaw.swap (total A y) (total A x)] at hm hp
    rcases le_total 0 (μ ((total A x)ᵀ * total A y)) with hl|hl
    · rw [abs_of_nonneg hl]; linarith only [hm]
    rw [abs_of_nonpos hl]; linarith only [hp]
  have hi (i : Fin n) : |∑ x, block F x (step i x)| ≤ high F := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hh := sum_le_sum (s:=univ) fun x _ => he x (step i x)
    rw [← Finset.mul_sum,sum_add_distrib,turn_sum i (fun x => block F x x)] at hh
    rw [high]
    linarith only [hh]
  rw [across]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hi i).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]

theorem across_X : |across (xx μ)| ≤ n * high (xx μ) :=
  across_bound h (fun i => Atom.axisX i K) (fun i => Atom.axis_sym i K)

theorem across_Z : |across (zz μ)| ≤ n * high (zz μ) :=
  across_bound h (fun i => Atom.axisZ i K) (fun i => Atom.Z_tr i K)

theorem Z_pos : 0 ≤ high (zz μ) :=
  high_pos h (fun i => Atom.axisZ i K) (fun i => Atom.Z_tr i K)

theorem X_pos : 0 ≤ high (xx μ) :=
  high_pos h (fun i => Atom.axisX i K) (fun i => Atom.axis_sym i K)

theorem Z_odd (hm : m = 3) : (1-3*err)*vol n d ≤ high (zz μ) := by
  subst m
  rw [high]
  have he (x : Grid n d) : 1-3*err ≤ block (zz μ) x x := h.odd (fun a => (x,a))
  rw [mul_comm]
  simpa only [sum_const,nsmul_eq_mul,card_univ,vol] using sum_le_sum (s:=univ) (fun x _ => he x)

end HHM.Cells
