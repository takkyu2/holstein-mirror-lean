module

public import Mirror.Detach
import Mathlib.Tactic.Positivity

/-! Trace bounds are always measured against the original, uncut H.
In particular the price to discard one excited end is independent of
both the environment and the phonon section. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice Plaquette.Lattice.Time
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
open Word
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}

def allowance : ℝ := 10^(-40:ℤ)

theorem allowance_pos : 0 < allowance := by unfold allowance; positivity

theorem expense {s : ℝ} (_hs : 0 ≤ s) (hh : s ≤ 2*span) :
    Real.exp (s*allowance) ≤ 1+10^(-32:ℤ) := by
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hh allowance_pos.le)).trans ?_
  refine (Real.exp_bound_div_one_sub_of_interval ?_ ?_).trans ?_ <;> norm_num [span,allowance]

theorem price_le {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ 2*span) :
    Real.exp (s*allowance) * 1 ≤ 2 := by rw [mul_one]; exact (expense hs hh).trans (by norm_num)

theorem pad_pos : 0 < span/2 := half_pos span_pos

theorem mark_left {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {H A X : Sq J}
    {s a : ℝ} (h : Estimate H s a X) (ha : ‖A‖ ≤ 1) : Estimate H s a (A*X) := by
  simpa only [zero_add,one_mul] using (Estimate.insert H ha).times h

theorem mark_right {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {H A X : Sq J}
    {s a : ℝ} (h : Estimate H s a X) (ha : ‖A‖ ≤ 1) : Estimate H s a (X*A) := by
  simpa only [add_zero,mul_one] using h.times (Estimate.insert H ha)

variable {x : I} {ω : ℝ} {H B R : Sq (States I K)}

theorem shifted (hb : ‖B‖ ≤ allowance) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 2*span) :
    Estimate H s 2 (heat (H-B) s) :=
  (Splice.flow H hs hb).bound.mono (price_le hs ht)

namespace Detached

variable (h : Detached x ω (H-B) R) (hb : ‖B‖ ≤ allowance) (hw : 1 ≤ ω)
include h hb hw

theorem hot_bound : Estimate H (span/2) (10^(-56:ℤ)) (heat (H-B) (span/2) * (1-P x K)) := by
  have he := shifted (H:=H) hb pad_pos.le (by norm_num [span])
  have ha (i : Fin 4) (n : Ph K) :
      Estimate H (span/2) (leak ω (span/2) i n * 2)
        (leak ω (span/2) i n • (u x i 0 n 0 * heat (H-B) (span/2) * u x 0 i 0 n)) := by
    simpa only [abs_of_nonneg (leak_pos ω (span/2) i n)] using
      (mark_right (mark_left he (u_norm x i 0 n 0)) (u_norm x 0 i 0 n)).smul (leak ω (span/2) i n)
  rw [h.excited]
  refine (Estimate.many (fun i _ => Estimate.many fun n _ => ha i n)).mono ?_
  simp only [← Finset.sum_mul]
  linarith only [leak_sum (t:=span/2) hw (by norm_num [span]) K]

theorem discard {X : Sq (States I K)} (hc : Estimate H span 2 X) :
    let Y := wrap (H-B) (span/2) X
    Estimate H (2*span) (10^(-54:ℤ)) (Y - P x K * Y * P x K) := by
  let Z := heat (H-B) (span/2)
  let Q := P x K
  have hf : Estimate H (span/2) 2 Z := shifted hb pad_pos.le (by norm_num [span])
  have hm : Commute Z Q := h.passes _
  have hot : Estimate H (span/2) (10^(-56:ℤ)) (Z * (1-Q)) := h.hot_bound hb hw
  have hc' := ((hot.times hc).times hf).plus (((mark_left hf (P_bound x K)).times hc).times hot)
  rw [show span/2+span+span/2 = 2*span by ring] at hc'
  have ht : Z * X * Z - Q * (Z * X * Z) * Q =
      Z * (1-Q) * X * Z + Q * Z * X * (Z * (1-Q)) := by
    rw [Matrix.mul_sub Z,mul_one,hm.eq]
    simp only [Matrix.sub_mul,Matrix.mul_sub,← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (Q*Z*X) Z Q,hm.eq,← Matrix.mul_assoc]
    abel
  change Estimate _ _ _ (Z * X * Z - Q * (Z * X * Z) * Q)
  rw [ht]
  exact hc'.mono (by norm_num)

theorem bring {X Y : Sq (States I K)} (hc : Splice H allowance span 1 X Y) :
    Estimate H (2*span) (10^(-31:ℤ))
      (wrap H (span/2) X - P x K * wrap (H-B) (span/2) Y * P x K) := by
  have ht := Splice.flow H pad_pos.le hb
  have he := ((ht.times hc).times ht).error
  rw [show span/2+span+span/2 = 2*span by ring,one_mul,one_mul] at he
  have ha := hc.bound.mono (price_le span_pos.le (by norm_num [span]))
  have hz := he.plus (h.discard hb hw ha)
  rw [wrap,sub_add_sub_cancel] at hz
  refine hz.mono ?_
  rw [mul_one]
  exact (add_le_add (sub_le_sub
    (expense (by norm_num [span] : 0 ≤ 2*span) le_rfl) le_rfl) le_rfl).trans (by norm_num)

end Detached
end HHM.Atom
