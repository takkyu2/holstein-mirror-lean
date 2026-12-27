module

public import Mirror.Fixed
import Mathlib.Tactic.Module

/-! Local replacement for two sharply timed legs. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Local Plaquette.Lattice Plaquette.Lattice.Time
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
open Word
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}

theorem sign_abs (p : Bool) : |polarity p| = 1 := by cases p <;> norm_num [polarity]

theorem sign_sq (p : Bool) : polarity p * polarity p = 1 := by cases p <;> norm_num [polarity]

theorem convert_back {H X Y A : Sq I} {c e : ℝ}
    (hx : Estimate H (2*span) (10^(-31:ℤ)) (X - c • Y))
    (hy : Estimate H (2*span) (10^(-31:ℤ)) (A - Y))
    (ha : Estimate H (2*span) 1 A) (he : |e| ≤ 1) (hc : |c-e| ≤ 3*10^(-30:ℤ)) :
    Estimate H (2*span) (10^(-28:ℤ)) (X - e • A) := by
  have hb := (hx.minus (hy.smul e)).plus (((ha.minus hy)).smul (c-e))
  rw [sub_sub_cancel,show X - c • Y - e • (A-Y) + (c-e) • Y = X-e • A by module] at hb
  refine hb.mono ?_
  refine le_trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right he (by norm_num)))
    (mul_le_mul_of_nonneg_right hc (by norm_num))) ?_
  norm_num

def Sliceable (ω : ℝ) (x : I) (H : Sq (States I K)) :=
  ∃ D R, ‖D‖ ≤ allowance ∧ Detached x ω (H-D) R

variable {ω r : ℝ} {H : Sq (States I K)} {x : I}

def aim (H : Sq (States I K)) (x y : I) (q p : Bool) (s : ℝ) :=
  if x = y then (polarity q * polarity p * s) • wrap H span (τ x K p) else 0

theorem raw (h : Sliceable ω x H) (hw : 1 ≤ ω) (hr : r^2*ω = 1) (hk : Accurate K ω r)
    (y : I) (q p : Bool) {l t u b : ℝ}
    (hl : 0 ≤ l) (ht : 0 ≤ t) (hu : 0 ≤ u) (hf : l+t+u = span) (hb : 0 ≤ b)
    (hd : |t-b| ≤ 10^(-30:ℤ)) :
    Estimate H (2*span) (10^(-28:ℤ))
      (wrap H (span/2) (fixed H l t u (leg K r x q p) (leg K r y (!q) p)) -
        aim H x y q p (timePair ω r b)) := by
  obtain ⟨D,R,hD,hd'⟩ := h
  have hc := hd'.bring hD hw (fixed_splice (H:=H) hD hl ht hu hf
    (short_leg K r x q p) (short_leg K r y (!q) p))
  have hx (A : Sq (States I K)) : P x K * wrap (H-D) (span/2) A * P x K =
      heat R (span/2) * (P x K * A * P x K) * heat R (span/2) := hd'.clasp _ _ _
  by_cases hy : x = y
  · subst y
    have hg := hd'.bring hD hw (mid_splice (H:=H) hD (tau_norm x K p))
    rw [enclosing,hx] at hg
    rw [hx,hd'.same _ _ _ _ _ _ hf,Matrix.mul_smul,Matrix.smul_mul] at hc
    rw [aim,ite_eq_left rfl]
    refine convert_back hc hg (wrap_cost H (tau_norm ..)) ?_ ?_
    · rw [abs_mul,abs_mul,sign_abs,sign_abs,one_mul,one_mul,abs_of_pos (time_pos ..)]
      exact time_le_one _ _ hb
    rw [← mul_sub,abs_mul,abs_mul,sign_abs,sign_abs,one_mul,one_mul]
    exact ampK_near (by linarith) hr hk ht hb hd
  rw [hx,hd'.distinct hy,Matrix.mul_zero,Matrix.zero_mul] at hc
  rw [aim,ite_eq_right hy]
  exact hc.mono (by norm_num)

end HHM.Atom
