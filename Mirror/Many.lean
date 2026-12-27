module

public import Mirror.Weights
public import Mirror.Actual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The number of windows suppresses all contact errors. Every
time estimate is for the original Gibbs trace, even when a bounded
perturbation of the measured operator is used. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice Plaquette.Lattice.Time
open scoped Matrix.Norms.L2Operator
namespace HHM.Test
open Word
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
variable {I X : Type} [Fintype I] [DecidableEq I] {m K N P : ℕ}
    {ω r δ β t : ℝ} {H : Sq (States I K)} {σ : X → Fin m → I}

theorem contact_top (hm : m ≤ 32) : contactFee m ≤ 10^75 := by
  have he : Real.exp (4*m) ≤ 3^128 := by
    refine (Real.exp_le_exp.mpr (show (4:ℝ)*m ≤ (128:ℕ)*(1:ℝ) by
      norm_num
      linarith [show (m:ℝ) ≤ 32 by exact_mod_cast hm])).trans ?_
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg (12*span))).trans (by norm_num [span])

def rate (ω r t : ℝ) := transfer ω r * t^2

theorem rate_max (hw : 1 ≤ ω) (r : ℝ) (ht : |t| ≤ 10^(-50:ℤ)) :
    rate ω r t ≤ 10^(-100:ℤ) := by
  have h : transfer ω r ≤ 1 := coeff_upper (by linarith)
  rw [rate,← sq_abs t]
  exact (mul_le_mul h (pow_le_pow_left₀ (abs_nonneg _) ht 2)
    (sq_nonneg _) zero_le_one).trans (by norm_num)

theorem enough (hw : 1 ≤ ω) (ht : |t| ≤ 10^(-50:ℤ))
    (hl : 99 ≤ rate ω r t * (N*span)) : (10:ℝ)^95 ≤ N := by
  have hc := hl.trans (mul_le_mul_of_nonneg_right (rate_max hw r ht)
    (mul_nonneg (Nat.cast_nonneg N) span_pos.le))
  norm_num [span] at hc
  linarith

theorem clean_contact (hm : m ≤ 32) (hn : (10:ℝ)^95 ≤ N) :
    5*(contactFee m+1)/N ≤ 10^(-17:ℤ) := by
  rw [div_le_iff₀ (by linarith : (0:ℝ)<N)]
  have ht := mul_le_mul_of_nonneg_left hn (show (0:ℝ) ≤ 10^(-17:ℤ) by norm_num)
  norm_num at ht ⊢
  linarith [contact_top hm]

structure Adjusted (K : ℕ) (σ : X → Fin m → I) (A : X → Sq (States I K)) : Prop where
  sym : ∀ x, (A x)ᵀ = A x
  dist : ∀ x, ‖A x - probe K σ x‖ ≤ 10^(-14:ℤ)

variable {A : X → Sq (States I K)}
theorem Adjusted.norm (h : Adjusted K σ A) (hm : 0 < m) (x : X) : ‖A x‖ ≤ 1 := by
  have he := plus_cap (h.dist x) (probe_norm hm K σ x)
  rw [sub_add_cancel] at he
  exact he.trans (by norm_num)

theorem revise (hr : Ready ω r H σ) (hs : Sampled ω r P δ) (ha : Adjusted K σ A)
    (β : ℝ) (x : X) (i : Fin N) :
    Estimate H (2*span) (10^(-13:ℤ))
      (bunch P ω δ r H β σ x i - wrap H span (A x)) := by
  have he := (hr.single_window hs β x i).minus (wrap_cost H (ha.dist x))
  have hu (X Y : Sq (States I K)) : wrap H span (X-Y) = wrap H span X - wrap H span Y := by
    rw [wrap,wrap,wrap,Matrix.mul_sub,Matrix.sub_mul]
  rw [hu,sub_sub_sub_cancel_right] at he
  exact he.mono (by norm_num)

theorem adjusted_blocks (hr : Ready ω r H σ) (hs : Sampled ω r P δ) (ha : Adjusted K σ A)
    (hH : H.IsSymm) (hb : N*span ≤ β) (hn : (10:ℝ)^95 ≤ N) (x y : X) :
    |blocks m N P ω r δ H β σ x y - Lag.average H β span N (A x) (A y)| ≤ 10^(-12:ℤ) := by
  have hp : 0 < N := by exact_mod_cast (show (0:ℝ)<N by linarith)
  refine (batch_error hH hs hb hr.pos hp (by norm_num : (0:ℝ) ≤ 10^(-13:ℤ))
    (ha.norm hr.pos x) (ha.norm hr.pos y) (ha.sym x) (ha.sym y)
    (revise hr hs ha β x) (revise hr hs ha β y)).trans ?_
  exact (add_le_add le_rfl (clean_contact hr.cap hn)).trans (by norm_num)

theorem weighted [Fintype X] (hr : Ready ω r H σ) (hs : Sampled ω r P δ)
    (ha : Adjusted K σ A) (hH : H.IsSymm) (hb : N*span ≤ β) (hn : (10:ℝ)^95 ≤ N)
    (f : X → ℝ) :
    |observe H (train N P) β δ r σ (filterWeight m ω r δ) f -
      Lag.average H β span N (mix A f) (mix A f)| ≤
      (∑ x, |f x|)^2 * 10^(-12:ℤ) := by
  rw [expand,mix_average]
  exact quad_cost f (adjusted_blocks hr hs ha hH hb hn)

end HHM.Test
