module

public import Mirror.CarryCurrent
public import Mirror.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Spatial decay for all positive Abel rates. The exponent can decrease with the rate, while the velocity bound is fixed. -/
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

open MeasureTheory Cells
variable (m K : ℕ) (ω r t γ ξ β : ℝ) (j k : Fin n) (x y : Grid n d)

def traceLine (s : ℝ) :=
  line (ham n d m K ω r t γ ξ) β s (current m K r t ξ j x) (current m K r t ξ k y)

def traceAbel (η : ℝ) :=
  abel (ham n d m K ω r t γ ξ) β η (current m K r t ξ j x) (current m K r t ξ k y)

variable {m K ω r t γ ξ β}
theorem traceLine_le (sh : Shape n d m γ ξ) (ht : |t| ≤ 10^(-50:ℤ)) (K : ℕ) (ω r β s : ℝ) :
    |traceLine m K ω r t γ ξ β j k x y s| ≤ 2 := by
  apply (line_le (hermitian ..) ..).trans
  have ha := current_norm m K r t ξ j x sh ht
  have hb := current_norm m K r t ξ k y sh ht
  exact le_trans (by gcongr : _ ≤ 2*(1:ℝ)*1) (by norm_num)

theorem line_decay (sh : Shape n d m γ ξ) (hw : 1 ≤ ω) (ht : |t| ≤ 10^(-50:ℤ))
    (K : ℕ) (r β s : ℝ) :
    |traceLine m K ω r t γ ξ β j k x y s| ≤
      8 * (1/2)^dist0 (x-y) * Real.exp |s| := by
  have hi := propagation sh hw ht (on_current m K r t ξ j x sh hw)
    (locate_current m K r t ξ k y) (zone_card m j x sh.cap)
    (zone_space m j x) (zone_space m k y) s
  rw [traceLine,line]
  apply (mean_im (hermitian ..) _ _).trans
  rw [comm_swap,norm_neg,current_tr,lift_neg,show ∀ A B : CM (States (Site n d m) K),
    comm A (-B) = -comm A B from fun A B => by
      rw [comm,comm,Matrix.mul_neg,Matrix.neg_mul,neg_sub]; abel,norm_neg]
  refine hi.trans ?_
  have ha := current_norm m K r t ξ j x sh ht
  have hb := current_norm m K r t ξ k y sh ht
  exact le_trans (by gcongr :
    _ ≤ 8*(1:ℝ)*1*(1/2)^dist0 (x-y)*Real.exp |s|) (by rw [mul_one,mul_one])

theorem signal_bound (sh : Shape n d m γ ξ) (hw : 1 ≤ ω) (ht : |t| ≤ 10^(-50:ℤ))
    (K : ℕ) (r β : ℝ) {η b : ℝ} (hb : 0 < b) (hu : b ≤ 1) (he : 2*b ≤ η)
    (s : ℝ) (hs : 0 ≤ s) :
    |Real.exp (-η*s)*traceLine m K ω r t γ ξ β j k x y s| ≤
      (8 * Real.exp (-(b/2) * dist0 (x-y))) * Real.exp (-b*s) := by
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  have hc := slow_exp ((traceLine_le j k x y sh ht K ω r β s).trans (by norm_num : (2:ℝ) ≤ 8))
    _ s (line_decay j k x y sh hw ht K r β s) (by norm_num) b hb.le hu
  rw [abs_of_nonneg hs] at hc
  refine (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right he hs])

theorem abel_decay (sh : Shape n d m γ ξ) (hw : 1 ≤ ω) (ht : |t| ≤ 10^(-50:ℤ))
    (K : ℕ) (r β : ℝ) {η b : ℝ} (hb : 0 < b) (hu : b ≤ 1) (he : 2*b ≤ η) :
    |traceAbel m K ω r t γ ξ β j k x y η| ≤
      (8/b) * tailWeight (b/2) (rep (x-y)) := by
  rw [traceAbel,abel,← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) 0).integrable.const_mul
      (8 * Real.exp (-(b/2) * dist0 (x-y)))) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs]
    exact signal_bound j k x y sh hw ht K r β hb hu he s (le_of_lt hs)
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hb),mul_zero,Real.exp_zero,
    neg_div_neg_eq,tailWeight,dist0]
  exact le_of_eq (by ring)

end HHM.RT
