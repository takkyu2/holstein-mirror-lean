module

public import Mirror.System
public import Plaquette.Tails
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The excitation probability counts singly occupied sites and
all nonzero oscillator levels. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

def Q (i : I) (K : ℕ) := 1 - Atom.P i K
theorem Q_proj (i : I) (K : ℕ) : Projection (Q i K) := (Atom.P_proj i K).compl

variable {μ : Sq (States I K) →ₗ[ℝ] ℝ}
theorem q_local (h : Law μ) (x : I) {ω : ℝ} (hw : 1 ≤ ω) :
    (1/2:ℝ) * μ (Q x K) ≤ μ (siteHam K ω x) := by
  have he : siteHam K ω x = ∑ i, ∑ n : Ph K, energy ω i n • u x i i n n := by
    conv_lhs => rw [← mul_one (siteHam K ω x),← u_sum x K]
    simp only [Finset.mul_sum,energy_unit]
  rw [he,Q,high_eq]
  simp only [map_sum,Finset.mul_sum,map_smul,smul_eq_mul]
  refine sum_le_sum fun i _ => sum_le_sum fun n _ => ?_
  have hn := (h.proj_le (Atom.idem x i n)).2
  split
  · next hh =>
    exact mul_le_mul_of_nonneg_right
      (by linarith only [hot_cost hw hh,Nat.cast_nonneg (α:=ℝ) n.val]) hn
  · rw [map_zero,mul_zero]
    apply mul_nonneg _ hn
    have hp : 0 ≤ ω := by linarith
    rw [energy,fee]
    split <;> positivity

theorem q_pair (h : Law μ) (e : E) :
    μ (1-G.P e) ≤ μ (Q (G.left e) K) + μ (Q (G.right e) K) :=
  h.proj_union (Atom.P_proj ..) (Atom.P_proj ..) (P_comm K (G.diff e))

theorem incidence (f : I → ℝ) :
    ∑ e, (f (G.left e) + f (G.right e)) = ∑ i, (G.starAt i).card * f i := by
  calc
    _ = ∑ e, ∑ i ∈ G.ends e, f i := sum_congr rfl fun e _ => (sum_pair (G.diff e)).symm
    _ = ∑ e, ∑ i, if i ∈ G.ends e then f i else 0 := by
      simp only [← sum_filter,filter_mem_eq_inter,univ_inter]
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_filter,sum_const,nsmul_eq_mul,Net.starAt]

include G in
theorem edge_count : (Fintype.card E : ℝ) ≤ (Fintype.card I : ℝ) * 128 := by
  have he := G.incidence (fun _ => 1)
  have hh : (∑ i, ((G.starAt i).card : ℝ) * 1) ≤ (Fintype.card I:ℝ)*256 := by
    simpa using (sum_le_sum (s := univ) (fun i _ =>
      (show ((G.starAt i).card : ℝ) ≤ 256 by exact_mod_cast G.star_cap i)))
  rw [← he] at hh
  simp only [sum_const,card_univ,nsmul_eq_mul] at hh
  linarith


theorem incidence_le {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ e, (f (G.left e) + f (G.right e)) ≤ 256 * ∑ i, f i := by
  rw [G.incidence,Finset.mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by exact_mod_cast G.star_cap i) (hf i)

end HHM.System
