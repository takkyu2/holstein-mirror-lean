module

public import Mirror.Currents
public import Mirror.Decay
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Current and stress are local observables with bounds independent of the oscillator cutoff. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open Plaquette.Crystal HHM.Ground
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

open Cells
variable (m K : ℕ) (r t ξ : ℝ) (j : Fin n) (x : Grid n d)

theorem directed_norm (sh : Shape n d m γ ξ) (ht : |t| ≤ 10^(-50:ℤ)) :
    ‖directed m K r t ξ j x‖ ≤ 1 := by
  have hm : (m:ℝ) ≤ 32 := by exact_mod_cast sh.cap
  have he (a b : Fin m) : |link t ξ j x a b| ≤ 4 * |t| := by
    rw [show link t ξ j x a b = Arc.strength γ ξ (.inr (j,x,a,b)) * t by
      rw [Arc.strength,link,link]; ring,abs_mul]
    exact mul_le_mul_of_nonneg_right (Arc.price sh _) (abs_nonneg _)
  unfold directed
  refine le_trans (sum_norm (fun a => sum_norm (fun b => show
    ‖link t ξ j x a b • move K r (x,a) (step j x,b)‖ ≤ 4 * |t| * 2 from ?_))) ?_
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (he a b) (move_short ..) (norm_nonneg _) (by positivity)
  · rw [Fintype.card_fin]
    calc
      _ ≤ (32:ℝ) * (32 * (4 * (10^(-50:ℤ)) * 2)) := by gcongr
      _ ≤ 1 := by norm_num

theorem current_norm (sh : Shape n d m γ ξ) (ht : |t| ≤ 10^(-50:ℤ)) :
    ‖current m K r t ξ j x‖ ≤ 1 := by
  have hh := directed_norm m K r t ξ j x sh ht
  rw [current,norm_smul,Real.norm_eq_abs]
  have hu := minus_cap ((norm_tr _).le.trans hh) hh
  exact (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans (by norm_num)

theorem stress_norm (sh : Shape n d m γ ξ) (ht : |t| ≤ 10^(-50:ℤ)) :
    ‖stress m K r t ξ j x‖ ≤ 1 := by
  have hh := directed_norm m K r t ξ j x sh ht
  rw [stress,← sum_directions,norm_smul,Real.norm_eq_abs]
  have hu := plus_cap hh ((norm_tr _).le.trans hh)
  exact (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans (by norm_num)

end HHM.RT
