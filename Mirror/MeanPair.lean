module

public import Mirror.Restore
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The uniform-mode commutator is proportional to total charge.
Positivity controls same-site terms in restoring the bare operator. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y z : I}

theorem charge_line (x : I) (K : ℕ) :
    lie (∑ i : I, τ i K false) (τ x K true) = charge K x := by
  rw [lie_one x _ (fun i hi => tau_skip x K (off_tau (Ne.symm hi) _) _)]
  norm_num [lie,τ,tile_mul,charge_eq]

theorem mean_comm (I : Type) [Fintype I] [DecidableEq I] (K : ℕ) :
    lie (ladder K I)ᵀ (ladder K I) =
    (Fintype.card I:ℝ)⁻¹ • ((Fintype.card I:ℝ)⁻¹ • totalCharge K I) := by
  rw [ladder_tr,ladder,avg,avg,lie_scale,lie_smul,lie_last,totalCharge]
  simp only [charge_line]

def transverse (K : ℕ) (I : Type) [Fintype I] [DecidableEq I] :=
  (1/2:ℝ) • ((ladder K I)ᵀ + ladder K I)

variable {μ : Sq (States I K) →ₗ[ℝ] ℝ}
theorem mean_lower (h : Law μ) (hz : μ (totalCharge K I) = 0) :
    μ (transverse K I * transverse K I) ≤ μ ((ladder K I)ᵀ * ladder K I) := by
  have he := congrArg μ (mean_comm I K)
  rw [lie,map_sub,map_smul,map_smul,hz,smul_zero,smul_zero] at he
  have ht := h.square (ladder K I - (ladder K I)ᵀ)
  rw [transpose_sub,transpose_transpose,sub_mul,mul_sub,mul_sub,map_sub,map_sub,map_sub] at ht
  simp only [transverse,Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,map_smul,
    smul_eq_mul,map_add]
  linarith only [he,ht]

theorem mixed_lower [Nonempty I] (h : Law μ) {u : ℝ} (hu : 0 ≤ u)
    (hc : ∀ i, μ (1-P i K) ≤ u^2) (r : ℝ) :
    -4*u ≤ μ ((ladder K I)ᵀ * avg (remnant (I:=I) K r)) := by
  rw [← avg_left,← avg_map,← avg_const (X:=I) (-4*u)]
  exact avg_mono fun i => remnant_mixed h hu hc r i

theorem restore [Nonempty I] (h : Law μ) (hz : μ (totalCharge K I) = 0)
    {u : ℝ} (hu : 0 ≤ u) (hc : ∀ i, μ (1-P i K) ≤ u^2) (r : ℝ) :
    franck r ^ 2 * μ (transverse K I * transverse K I) - 8*u ≤
      μ ((avg (pair K r))ᵀ * avg (pair K r)) := by
  let U := avg (remnant (I:=I) K r)
  have he : avg (pair (I:=I) K r) = U + franck r • ladder K I := by
    change _ = avg (fun i => pair K r i - franck r • τ i K true) + _
    rw [avg_sub,avg_scale,ladder,sub_add_cancel]
  have hm := mul_le_mul_of_nonneg_left (mixed_lower h hu hc r) (franck_pos r).le
  have ha := mul_le_mul_of_nonneg_right (franck_hi r) hu
  change _ ≤ franck r * μ ((ladder K I)ᵀ * U) at hm
  rw [he]
  simp only [transpose_add,transpose_smul,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,
    map_smul,map_add,smul_eq_mul,h.swap U (ladder K I)]
  linarith only [hm,ha,mul_le_mul_of_nonneg_left (mean_lower h hz) (sq_nonneg (franck r)),
    h.square U]

end HHM.Atom
