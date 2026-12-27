module

public import Mirror.Sharp
import Mathlib.Tactic.Positivity

/-! Average inside each bin. An insertion at a bin endpoint is
allowed in the uniform estimate. -/
@[expose] public section
noncomputable section
open Matrix Finset Filter Topology Plaquette Plaquette.Tensor Plaquette.Local
open Plaquette.Lattice Plaquette.Lattice.Time
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
open Word
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {δ : ℝ}

theorem smooth [Nonempty I] {H L R A Y : Sq I} {s c : ℝ} (hd : 0 ≤ δ)
    (h : ∀ a, 0 ≤ a → a ≤ δ → Estimate H s c (L * spreadOne H A δ a * R - Y)) :
    Estimate H s c (L * pulse H δ A * R - Y) := by
  have ht : ∀ᶠ n in atTop, Estimate H s c (L * pulseN H δ A n * R - Y) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have he := Estimate.many (d:=univ) (fun i _ =>
      (h (offset δ (i : Fin n)) (offset_mem hd _).1 (offset_mem hd _).2).smul (dt n))
    have hy : (∑ _i : Fin n, dt n • Y) = Y := by
      rw [← Finset.sum_smul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,dt,
        mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),one_smul]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,abs_of_nonneg
      (show 0 ≤ dt n by unfold dt; positivity),← mul_assoc,dt,mul_inv_cancel₀
      (by positivity : (n:ℝ) ≠ 0),one_mul] at he
    rw [expand_one H _ _ hn]
    unfold dt at hy
    simp only [dt,smul_sub,sum_sub_distrib,hy,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,
      Matrix.smul_mul] at he ⊢
    exact he
  exact Estimate.closed ht tendsto_const_nhds
    ((((pulse_limit H δ A).const_mul L).mul_const R).sub_const Y)

set_option maxHeartbeats 700000 in
theorem smooth_two [Nonempty I] {H A B Y : Sq I} {s c l t u : ℝ} (hd : 0 ≤ δ)
    (h : ∀ a b, 0 ≤ a → a ≤ δ → 0 ≤ b → b ≤ δ →
      Estimate H s c (wrap H (span/2)
        (fixed H (l+(δ-a)) (a+t+(δ-b)) (b+u) A B) - Y)) :
    Estimate H s c (wrap H (span/2) (burst H δ l t u A B) - Y) := by
  let F := heat H (span/2)
  have he : wrap H (span/2) (burst H δ l t u A B) =
      F * heat H l * pulse H δ A * (heat H t * pulse H δ B * heat H u * F) := by
    simp only [wrap,burst,F,Matrix.mul_assoc]
  rw [he]
  refine smooth hd fun a ha ha' => ?_
  have hi : Estimate H s c
      (F * heat H l * spreadOne H A δ a * heat H t * pulse H δ B * (heat H u * F) - Y) := by
    refine smooth hd fun b hb hb' => ?_
    simpa only [wrap,fixed,F,spreadOne,heat_add,Matrix.mul_assoc] using h a b ha ha' hb hb'
  simpa only [Matrix.mul_assoc] using hi

variable {ω r : ℝ} {H : Sq (States I K)} {x : I}

theorem binned (h : Sliceable ω x H) (hw : 1 ≤ ω) (hr : r^2*ω = 1) (hk : Accurate K ω r)
    (y : I) (q p : Bool) {l t u : ℝ}
    (hl : 0 ≤ l) (ht : 0 ≤ t) (hu : 0 ≤ u) (hf : l+δ+t+δ+u = span)
    (hd : 0 ≤ δ) (he : δ ≤ 10^(-30:ℤ)) :
    Estimate H (2*span) (10^(-28:ℤ))
      (wrap H (span/2) (burst H δ l t u (leg K r x q p) (leg K r y (!q) p)) -
        aim H x y q p (timePair ω r (t+δ))) := by
  refine smooth_two hd fun a b ha ha' hb hb' =>
    raw h hw hr hk y q p (by linarith) (by linarith) (by linarith) (by linarith)
      (by positivity) ?_
  rw [abs_le]; constructor <;> linarith

end HHM.Atom
