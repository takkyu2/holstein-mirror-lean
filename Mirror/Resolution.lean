module

public import Mirror.Adjacent
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Approximation in a two-window trace with arbitrary accuracy. No volume, inverse temperature or cutoff occurs in the chosen bin count. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Mirror Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open Filter Topology
namespace HHM.Label
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000
open HHM.Test

open Word Atom
variable {I X : Type} [Fintype I] [DecidableEq I] {K : ℕ}
    {H : Sq (States I K)} {δ ω r ρ ε : ℝ} {x : I}

def Bin (H : Sq (States I K)) (x : I) (r δ : ℝ) (p q : Bool) :=
  wrap H (span/2) (burst H δ (span/2-δ) 0 (span/2-δ)
    (leg K r x q p) (leg K r x (!q) p))

theorem bin_error (hm : Atom.Small K r ω ρ δ (ε/4)) (h : Sliceable ω x H)
    (hp : 0 < ρ) (hp' : ρ ≤ span) (hb : Real.exp (2*ρ*allowance) - 1 ≤ ε/4)
    (hd : δ ≤ ρ) (hd' : 0 ≤ δ) (p q : Bool) :
    Estimate H (2*span) ε (Bin H x r δ p q -
      (polarity q * polarity p) • wrap H span (token K r x p)) := by
  refine smooth_two hd' fun a b ha ha' hbb hb' => ?_
  rw [show span/2-δ+(δ-a) = span/2-a by ring,add_zero,
    show b+(span/2-δ) = span/2-(δ-b) by ring]
  exact hm.pad h hp hp' hb hd p q ha ha' (sub_nonneg.mpr hb') (sub_le_self _ hbb)

theorem add_bins (σ : X → Fin 1 → I) (x : X) (k : ℕ)
    (he : ∀ p q : Bool, Estimate H (2*span) ε (Bin H (σ x 0) r (gran k) p q -
      (polarity q * polarity p) • wrap H span (token K r (σ x 0) p))) :
    Estimate H (2*span) ε (wrap H span (middle (adjacent k) (gran k) r H σ x) -
      wrap H span (bare K r (σ x 0))) := by
  have hc := Estimate.many (d:=univ) fun p _ => Estimate.many (d:=univ) fun q _ =>
    (he p q).smul (polarity p*polarity q/4)
  have hu (p q : Bool) : polarity p*polarity q/4*(polarity q * polarity p) = 1/4 := by
    rw [div_mul_eq_mul_div,mul_assoc,← mul_assoc (polarity q),sign_sq,one_mul,sign_sq]
  have hg : (∑ p : Bool, ∑ _q : Bool, (1/4:ℝ) • wrap H span (token K r (σ x 0) p)) =
      wrap H span (bare K r (σ x 0)) := by
    simp only [Fintype.sum_bool,token,ite_true,Bool.false_eq_true,ite_false,bare,wrap,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul]
    module
  simp only [abs_div,abs_mul,Atom.sign_abs,abs_of_pos (show (0:ℝ) < 4 by norm_num),
    one_mul,smul_sub,smul_smul,hu,sum_sub_distrib,hg] at hc
  rw [gather_adjacent]
  refine hc.mono ?_
  simp only [Fintype.sum_bool]
  linarith

def Resolved (K : ℕ) (ω r ε : ℝ) (k : ℕ) := ∀ {I X : Type} [Fintype I] [DecidableEq I]
    {H : Sq (States I K)} (σ : X → Fin 1 → I) (x : X), Sliceable ω (σ x 0) H →
    Estimate H (2*span) ε (wrap H span (middle (adjacent k) (gran k) r H σ x) -
      wrap H span (bare K r (σ x 0)))

theorem resolution (hw : 0 < ω) (he : 0 < ε) (r : ℝ) :
    ∃ k, ∀ᶠ K in atTop, Resolved K ω r ε k := by
  obtain ⟨ρ,hp,hp',hb⟩ := choose_collar he
  obtain ⟨δ,hd,hu⟩ := fine hw hp (by positivity : 0 < ε/4) r
  obtain ⟨k,hk⟩ := finer (lt_min hd hp)
  have ht := le_min_iff.mp hk
  refine ⟨k,?_⟩
  filter_upwards [hu] with K hK
  have hm : Atom.Small K r ω ρ (gran k) (ε/4) :=
    fun a c ha ha' hc hc' => hK a c ha (ha'.trans ht.1) hc (hc'.trans ht.1)
  intro I X _ _ H σ x h
  exact add_bins σ x k (bin_error hm h hp hp' hb ht.2 (adjacent_mask k).pos.le)

end HHM.Label
