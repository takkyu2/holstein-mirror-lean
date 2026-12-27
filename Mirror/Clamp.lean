module

public import Mirror.ModesRT
public import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Approximate an oscillatory bounded scalar function by a heat polynomial, with an affine energy allowance at the high end. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped ComplexConjugate
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {H : Sq I} {A B : CM I} {s : ℝ}

theorem clamp (B : ℝ) (hb : 0 ≤ B) {f : ℝ → ℝ} (hf : Continuous f)
    (hc : ∀ x, |f x| ≤ 1) {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1) :
    ∃ p : Polynomial ℝ, ∀ x : ℝ, -B ≤ x →
      (f x - p.eval (Real.exp (-x)))^2 ≤ ε^2 * (x + (B+1)) := by
  let D := 9/ε^2
  let g (y : ℝ) := f (-Real.log (max y (Real.exp (-D))))
  have hg : Continuous g := by
    apply hf.comp
    apply Continuous.neg
    exact (continuous_id.max continuous_const).log fun y =>
      (lt_max_of_lt_right (Real.exp_pos _)).ne'
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 (Real.exp B) g hg.continuousOn ε he
  refine ⟨p,fun x hx => ?_⟩
  have hh := hp (Real.exp (-x)) ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr (by linarith)⟩
  rcases le_total x D with h|h
  · have h' : g (Real.exp (-x)) = f x := by
      unfold g
      rw [max_eq_left (Real.exp_le_exp.mpr (neg_le_neg h)),Real.log_exp,neg_neg]
    rw [h',abs_sub_comm] at hh
    refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg ε) (by linarith : 1 ≤ x+(B+1)))
    exact (sq_abs _).ge.trans (pow_le_pow_left₀ (abs_nonneg _) hh.le _)
  have ha : |f x - p.eval (Real.exp (-x))| ≤ 3 := by
    apply (abs_sub ..).trans
    have hp' := abs_sub_le (p.eval (Real.exp (-x))) (g (Real.exp (-x))) 0
    rw [sub_zero,sub_zero] at hp'
    have hc' : |g (Real.exp (-x))| ≤ 1 := hc _
    linarith only [hc x,hp',hc',hh,hu]
  have hd := (div_le_iff₀ (sq_pos_of_pos he)).mp h
  have hv := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hv
  linarith only [hv,hd,mul_nonneg (sq_nonneg ε) (show 0 ≤ B+1 by positivity)]

end HHM.RT
