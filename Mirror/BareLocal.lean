module

public import Mirror.Bare
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Recover the local pair at unequal sites, with the full overlap for both sites and a separate compression error. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y z : I}

def dressed (K : ℕ) (r : ℝ) (x : I) := (franck r / 2) • axisX x K

theorem dressed_norm (K : ℕ) (r : ℝ) (x : I) : ‖dressed K r x‖ ≤ 1 := by
  rw [dressed,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (franck_pos _).le (by norm_num))]
  exact (mul_le_mul (by linarith [franck_hi r] : franck r/2 ≤ 1) (axis_norm ..)
    (norm_nonneg _) zero_le_one).trans (by norm_num)

theorem bare_local (K : ℕ) (r : ℝ) (x : I) :
    P x K * (bare K r x - dressed K r x) * P x K = 0 := by
  have he : bare K r x - dressed K r x =
      (1/2:ℝ) • ((remnant K r x)ᵀ + remnant K r x) := by
    rw [bare,dressed,remnant,transpose_sub,transpose_smul,axisX,tau_tr]
    simp only [Bool.not_true]
    module
  have ht := congrArg Matrix.transpose (remnant_off x K r)
  rw [transpose_mul,transpose_mul,transpose_zero,(P_proj ..).symm.eq,← Matrix.mul_assoc] at ht
  rw [he,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,ht,remnant_off,add_zero,smul_zero]

variable {μ : Sq (States I K) →ₗ[ℝ] ℝ} {u r : ℝ} (h : Law μ) (hu : 0 ≤ u)
    (hc : ∀ i, μ (1-P i K) ≤ u^2)
include h hu hc

theorem bare_left {X : Sq (States I K)} (hx : ‖X‖ ≤ 1) (hs : Skip x X) :
    |μ ((bare K r x - dressed K r x)*X)| ≤ 4*u := by
  have he : P x K * ((bare K r x - dressed K r x)*X) * P x K = 0 := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ X,hs.vacuum.eq,← Matrix.mul_assoc,
      bare_local,zero_mul]
  have ht := h.tail_miss (P_proj ..) he
  have hl : Real.sqrt (μ (1-P x K)) ≤ u := Real.sqrt_le_iff.mpr ⟨hu,hc x⟩
  exact ht.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num))
    (product_le (minus_cap (bare_norm ..) (dressed_norm ..)) hx) (norm_nonneg _)
    (by positivity)).trans_eq (by ring))

theorem bare_two (r : ℝ) (hn : x ≠ y) :
    |μ (bare K r x * bare K r y) - franck r ^ 2 * (System.xx μ x y/4)| ≤ 8*u := by
  have h1 := bare_left (r:=r) h hu hc (bare_norm ..) (bare_off hn r)
  have h2 := bare_left (r:=r) h hu hc (dressed_norm K r x) ((off_X hn.symm).scale _)
  rw [sub_mul,map_sub] at h1
  rw [← h.tr,transpose_mul,transpose_sub,bare_sym,
    show ∀ z, (dressed K r z)ᵀ = dressed K r z from fun z => by
      rw [dressed,transpose_smul,axis_sym],
    show (dressed K r y)ᵀ = dressed K r y by rw [dressed,transpose_smul,axis_sym],
    mul_sub,map_sub] at h2
  have he : μ (dressed K r x * dressed K r y) = franck r ^ 2 * (System.xx μ x y/4) := by
    rw [System.xx,dressed,dressed,Matrix.smul_mul,Matrix.mul_smul,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul]; ring
  rw [← he]
  exact (abs_sub_le ..).trans ((add_le_add h1 h2).trans_eq (by ring))

end HHM.Atom
