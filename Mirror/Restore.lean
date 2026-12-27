module

public import Mirror.SpinOrder
public import Mirror.Glide
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Recover the bare annihilation operator in the measured order parameter.
Keep the nonnegative square of the uncompressed remainder. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y z : I}

def franck (r : ℝ) := Real.exp (-2*r^2)
theorem franck_pos (r : ℝ) : 0 < franck r := Real.exp_pos _
theorem franck_hi (r : ℝ) : franck r ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])

theorem franck_lo {r : ℝ} (hr : r^2 ≤ 1) : 1/10 ≤ franck r := by
  have ht : Real.exp 2 ≤ 10 := by
    rw [show (2:ℝ) = (2:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9] :
      Real.exp 1 ≤ 3) _).trans (by norm_num)
  rw [franck]
  apply le_trans _ (Real.exp_le_exp.mpr (show -(2:ℝ) ≤ -2*r^2 by linarith))
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) ht

def remnant (K : ℕ) (r : ℝ) (x : I) := pair K r x - franck r • τ x K true

theorem vacuum_bare (K : ℕ) (r : ℝ) :
    gnd K * bareShift K r * gnd K = franck r • gnd K := by
  rw [gnd,Matrix.single_mul_mul_single,Matrix.smul_single,mul_one,one_mul,smul_eq_mul,
    mul_one]
  exact congrArg (single 0 0) (bare_vacuum r)

theorem remnant_off (x : I) (K : ℕ) (r : ℝ) :
    P x K * remnant K r x * P x K = 0 := by
  rw [remnant,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,P_tile,bare_eq,τ]
  norm_num [Matrix.add_mul,Matrix.mul_add,tile_mul,gnd,Matrix.single_mul_single_same]
  have hh : bareShift K r 0 0 = franck r := bare_vacuum r
  rw [hh,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one,sub_self]

theorem remnant_bound (x : I) (K : ℕ) (r : ℝ) : ‖remnant K r x‖ ≤ 2 := by
  have ht : ‖franck r • τ x K true‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (franck_pos _)]
    exact (mul_le_mul (franck_hi _) (tau_norm ..) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact (minus_cap (pair_short ..) ht).trans (by norm_num)

theorem off_at (x y : I) (K : ℕ) (p : Bool) :
    Commute (P x K) (τ y K p) := by
  by_cases he : x = y
  · subst y; exact tau_P ..
  exact (off_tau he p).vacuum.symm

def ladder (K : ℕ) (I : Type) [Fintype I] [DecidableEq I] :=
  avg (fun i : I => τ i K true)

theorem ladder_tr (K : ℕ) (I : Type) [Fintype I] [DecidableEq I] :
    (ladder K I)ᵀ = avg (fun i : I => τ i K false) := by
  simp only [ladder,avg,transpose_smul,transpose_sum,tau_tr]
  rfl

theorem ladder_commute (x : I) (K : ℕ) : Commute (P x K) (ladder K I)ᵀ := by
  rw [ladder_tr,avg]
  exact (Commute.sum_right _ _ _ (fun y _ => off_at x y K false)).smul_right _

variable {μ : Sq (States I K) →ₗ[ℝ] ℝ}
theorem remnant_mixed [Nonempty I] (h : Law μ) {u : ℝ} (hu : 0 ≤ u)
    (hc : ∀ i, μ (1-P i K) ≤ u^2) (r : ℝ) (x : I) :
    -4*u ≤ μ ((ladder K I)ᵀ * remnant K r x) := by
  have he : P x K * ((ladder K I)ᵀ * remnant K r x) * P x K = 0 := by
    rw [← Matrix.mul_assoc,(ladder_commute x K).eq,Matrix.mul_assoc,Matrix.mul_assoc,
      ← Matrix.mul_assoc (P x K),remnant_off,mul_zero]
  have hn : ‖(ladder K I)ᵀ‖ ≤ 1 := by
    rw [ladder_tr]
    exact Cells.avg_norm (fun i => tau_norm i K false)
  have hl : Real.sqrt (μ (1-P x K)) ≤ u := Real.sqrt_le_iff.mpr ⟨hu,hc x⟩
  have ht := (h.tail_miss (P_proj ..) he).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num)) (product_le hn (remnant_bound ..))
      (norm_nonneg _) (by positivity))
  linarith only [(abs_le.mp ht).1]

end HHM.Atom
