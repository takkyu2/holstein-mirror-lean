module

public import Mirror.Reference
public import Plaquette.Tangent
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A trace-class majorant at every positive time in each finite
volume. The energy cost depends on volume but is independent of cutoff. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
namespace HHM.Full

open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} {ω β : ℝ}

theorem geometric {q : ℝ} (hq : 0 ≤ q) (hp : q < 1) (n : ℕ) :
    ∑ j : Fin n, q^j.val ≤ (1-q)⁻¹ := by
  induction n with
  | zero => simp [inv_nonneg.mpr (sub_nonneg.mpr hp.le)]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,Fin.val_succ,pow_succ,← Finset.sum_mul]
    refine (add_le_add_right (mul_le_mul_of_nonneg_right ih hq) _).trans_eq ?_
    field_simp [sub_pos.mpr hp]
    ring

theorem heatCap (hw : 0 < ω) (hb : 0 < β) (K : ℕ) :
    System.part K ω β ≤ 4*(1-Real.exp (-β*ω))⁻¹ := by
  have hq : Real.exp (-β*ω) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) hw)
  have he (i : Fin 4) : ∑ n : Ph K, Real.exp (-β*energy ω i n) ≤ (1-Real.exp (-β*ω))⁻¹ := by
    refine le_trans ?_ (geometric (Real.exp_pos _).le hq (K+1))
    apply sum_le_sum
    intro n _
    rw [← Real.exp_nat_mul,Real.exp_le_exp,energy]
    have hn : 0 ≤ fee i := by rw [fee]; split <;> norm_num
    linarith only [mul_nonneg hb.le hn]
  rw [System.part]
  exact (sum_le_sum (fun i _ => he i)).trans_eq (by norm_num)

theorem dominate [Nonempty I] {A B : Sq I} (ha : A.IsSymm) (h : B.IsSymm)
    {c : ℝ} (hc : ‖A-B‖ ≤ c) (β : ℝ) :
    partition A β ≤ Real.exp (|β| * c) * partition B β := by
  apply Gibbs.endpoint (ha.smul _) (h.smul _)
  refine (le_abs_self _).trans (((law ha β).bound _).trans ?_)
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_neg]
  exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)

def massCap (I E : Type) [Fintype I] [Fintype E] (ω t β : ℝ) :=
  Real.exp (|β| * (|t| * ((Fintype.card E : ℝ)*16))) *
    (4*(1-Real.exp (-β*ω))⁻¹)^(Fintype.card I)

theorem majorant (G : System I E K) (hw : 0 < G.ω) (hb : 0 < β) (t : ℝ) :
    partition (G.ham t) β ≤ massCap I E G.ω t β := by
  have hn : ‖G.ham t - G.initial‖ ≤ |t| * ((Fintype.card E : ℝ)*16) := by
    rw [System.ham,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,System.hopping]
    exact mul_le_mul_of_nonneg_left (sum_norm fun e => G.T_norm e) (abs_nonneg t)
  refine (dominate (G.ham_sym _) G.initial_sym hn β).trans ?_
  rw [G.free_exact,massCap]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [System.part_lower K G.ω β])
    (heatCap hw hb K) _) (Real.exp_pos _).le

end HHM.Full
