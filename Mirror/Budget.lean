module

public import Mirror.High
public import Mirror.Sandwich
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The unperturbed energy absorbs the remaining first-order terms. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

variable {μ : Sq (States I K) →ₗ[ℝ] ℝ}
theorem R_cost (h : Law μ) (e : E) :
    |μ (G.R e)| ≤ 48 * (μ (Q (G.left e) K) + μ (Q (G.right e) K)) := by
  apply (h.tail_self (G.P_proj e).compl (G.RQ e)).trans
  rw [mul_comm]
  exact mul_le_mul (G.R_norm e) (G.q_pair h e) (h.proj_le (G.P_proj e).compl).2 (by norm_num)


def count (μ : Sq (States I K) →ₗ[ℝ] ℝ) := ∑ i, μ (Q i K)
theorem count_pos (h : Law μ) : 0 ≤ count μ :=
  sum_nonneg fun i _ => (h.proj_le (Q_proj i K)).2

theorem total_R (h : Law μ) :
    |μ G.remainder| ≤ 12288 * count μ := by
  rw [remainder,map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => G.R_cost h e).trans ?_)
  rw [← Finset.mul_sum]
  have hh := G.incidence_le (f:=fun i => μ (Q i K)) (fun i => (h.proj_le (Q_proj i K)).2)
  unfold count
  linarith only [hh]

theorem gap_sum (h : Law μ) (hw : 1 ≤ G.ω) :
    (1/2:ℝ) * count μ ≤ μ G.initial := by
  rw [initial,count,map_sum,Finset.mul_sum]
  exact sum_le_sum fun i _ => q_local h i hw

theorem reserve_nonneg (h : Law μ) (hw : 1 ≤ G.ω) {g : ℝ} (hg : 0 ≤ g)
    (hi : g ≤ 10^(-18:ℤ)) : 0 ≤ μ (G.reserve g) := by
  have hu : 12288 * g ≤ 1/2 := by norm_num at hi; linarith
  have he := (abs_le.mp (G.total_R h)).1
  rw [reserve,map_add,map_smul,smul_eq_mul]
  linarith only [G.gap_sum h hw,mul_le_mul_of_nonneg_left he hg,
    mul_le_mul_of_nonneg_right hu (count_pos h)]

end HHM.System
