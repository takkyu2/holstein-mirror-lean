module

public import Mirror.CollarError
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The width of the collar is chosen first. Detaching the site and then restoring the incident edges each cost exp(2ρ‖D‖)-1. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y z : I}

open Plaquette.Local Plaquette.Lattice.Time Word Filter
variable {ω r ρ δ ε : ℝ} {H : Sq (States I K)}

theorem choose_collar (he : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ span ∧ Real.exp (2*ρ*allowance) - 1 ≤ ε/4 := by
  have hh := allowance_pos
  have hn := Real.log_pos (by linarith : 1 < 1+ε/4)
  let ρ := min span (Real.log (1+ε/4)/(2*allowance))
  refine ⟨ρ,lt_min span_pos (by positivity),min_le_left _ _,?_⟩
  have hu : ρ ≤ Real.log (1+ε/4)/(2*allowance) := min_le_right _ _
  have hx := Real.exp_le_exp.mpr ((le_div_iff₀ (by positivity)).mp hu)
  rw [Real.exp_log (by positivity),show ρ*(2*allowance) = 2*ρ*allowance by ring] at hx
  linarith only [hx]

theorem Small.near (hm : Small K r ω ρ δ (ε/4)) (h : Sliceable ω x H)
    (hp : 0 < ρ) (hp' : ρ ≤ span) (hb : Real.exp (2*ρ*allowance) - 1 ≤ ε/4)
    (hd : δ ≤ ρ) (p q : Bool) {a c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ δ) (hc : 0 ≤ c) (hc' : c ≤ δ) :
    Estimate H (2*ρ) ε (gapW H x r ρ a c p q) := by
  obtain ⟨D,R,hD,h⟩ := h
  have he := ((Splice.flow H (sub_nonneg.mpr (ha'.trans hd)) hD).times
    (((Splice.mark H allowance (short_leg K r x q p)).times (Splice.flow H (add_nonneg ha hc) hD)).times
      (Splice.mark H allowance (short_leg K r x (!q) p)))).times
        (Splice.flow H (sub_nonneg.mpr (hc'.trans hd)) hD)
  simp only [zero_add,add_zero,show ρ-a+(a+c)+(ρ-c)=2*ρ by ring,one_mul] at he
  have hv := Splice.flow H hp.le hD
  have hu := ((hv.times (Splice.mark H allowance (token_norm K r x p))).times hv).scale
    (polarity q * polarity p)
  rw [add_zero,← two_mul,abs_mul,sign_abs,sign_abs,one_mul,one_mul,one_mul] at hu
  have hl := (he.error.plus (h.gap hD hp hp' hm p q ha ha' hc hc')).minus hu.error
  simp only [gapW,fixed,wrap,sub_add_sub_cancel,sub_sub_sub_cancel_right] at hl
  exact hl.mono (by linarith only [hb])

theorem Small.pad (hm : Small K r ω ρ δ (ε/4)) (h : Sliceable ω x H)
    (hp : 0 < ρ) (hp' : ρ ≤ span) (hb : Real.exp (2*ρ*allowance) - 1 ≤ ε/4)
    (hd : δ ≤ ρ) (p q : Bool) {a c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ δ) (hc : 0 ≤ c) (hc' : c ≤ δ) :
    Estimate H (2*span) ε (wrap H (span/2)
      (fixed H (span/2-a) (a+c) (span/2-c) (leg K r x q p) (leg K r x (!q) p)) -
      (polarity q * polarity p) • wrap H span (token K r x p)) := by
  have hf := Estimate.free H (sub_nonneg.mpr hp')
  have hh := (hf.times (hm.near h hp hp' hb hd p q ha ha' hc hc')).times hf
  rw [show span-ρ+2*ρ+(span-ρ)=2*span by ring,one_mul,mul_one] at hh
  have hw (t : ℝ) (A : Sq (States I K)) :
      heat H t * A * heat H t = wrap H t A := rfl
  have ho (t l v u : ℝ) (A B : Sq (States I K)) :
      wrap H t (fixed H l v u A B) = fixed H (t+l) v (t+u) A B := by
    rw [wrap,fixed,fixed,heat_add,add_comm t u,heat_add]
    simp only [Matrix.mul_assoc]
  have hi (A : Sq (States I K)) : wrap H (span-ρ) (wrap H ρ A) = wrap H span A := by
    rw [wrap,wrap,wrap,← Matrix.mul_assoc,← Matrix.mul_assoc,← heat_add,sub_add_cancel,
      Matrix.mul_assoc _ (heat H ρ),← heat_add,add_sub_cancel]
  rw [gapW,Matrix.mul_sub,Matrix.sub_mul,hw,hw,ho,wrap_smul,hi,
    show span-ρ+(ρ-a)=span-a by ring,show span-ρ+(ρ-c)=span-c by ring] at hh
  rw [ho,show span/2+(span/2-a)=span-a by ring,show span/2+(span/2-c)=span-c by ring]
  exact hh

end HHM.Atom
