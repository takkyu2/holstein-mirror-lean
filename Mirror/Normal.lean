module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A pointwise limit of the real parts of locally bounded entire
functions on the real axis is real analytic. No derivative is
interchanged with an unproved analytic continuation. -/
@[expose] public section
noncomputable section
open Filter Topology Metric
namespace HHM.Normal

variable {F : ℕ → ℂ → ℂ}

def LocalBound (F : ℕ → ℂ → ℂ) := ∀ R : ℝ, 0 ≤ R → ∃ M, ∀ n z, ‖z‖ ≤ R → ‖F n z‖ ≤ M

abbrev along : Filter ℕ := ↑(hyperfilter ℕ)

theorem cluster (h : LocalBound F) (z : ℂ) :
    ∃ w, Tendsto (fun n => F n z) along (𝓝 w) := by
  obtain ⟨M,hM⟩ := h ‖z‖ (norm_nonneg _)
  let u := Ultrafilter.map (fun n => F n z) (hyperfilter ℕ)
  have hs : (u : Filter ℂ) ≤ 𝓟 (closedBall 0 M) := by
    rw [le_principal_iff]
    change (fun n => F n z) ⁻¹' closedBall 0 M ∈ along
    exact mem_of_superset univ_mem (fun n _ => mem_closedBall.mpr (by simpa using hM n z le_rfl))
  obtain ⟨w,_,hw⟩ := (isCompact_closedBall (0:ℂ) M).ultrafilter_le_nhds u hs
  exact ⟨w,hw⟩

theorem control (hf : ∀ n, Differentiable ℂ (F n)) (h : LocalBound F) (z : ℂ) :
    ∃ M > 0, ∀ n w, dist w z < 1 → dist (F n w) (F n z) ≤ M * dist w z := by
  obtain ⟨M,hM⟩ := h (‖z‖+2) (by positivity)
  have hp : 0 ≤ M := (norm_nonneg (F 0 z)).trans (hM _ _ (by linarith))
  refine ⟨M+1,by positivity,fun n w hw => ?_⟩
  have he (v : ℂ) (hv : v ∈ ball z 1) : ‖deriv (F n) v‖ ≤ M+1 := by
    refine le_trans (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (show (0:ℝ) < 1 by norm_num) (hf n).diffContOnCl (C:=M) ?_) (by linarith)
    intro x hx
    apply hM
    have hu := dist_triangle x v z
    rw [mem_sphere] at hx
    rw [mem_ball] at hv
    have hd := dist_triangle x z 0
    rw [dist_zero_right,dist_zero_right] at hd
    linarith only [hu,hx,hv,hd]
  rw [dist_eq_norm,dist_eq_norm]
  exact (convex_ball z 1).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => hf n y) he (mem_ball_self (by norm_num)) hw

theorem entire (hf : ∀ n, Differentiable ℂ (F n)) (h : LocalBound F) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, Tendsto (fun n => F n z) along (𝓝 (g z)) := by
  choose g hg using cluster h
  refine ⟨g,?_,hg⟩
  have hu : TendstoLocallyUniformlyOn F g along Set.univ := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z _
    obtain ⟨M,hM,hz⟩ := control hf h z
    have hr : 0 < min 1 (ε/3/M) := by positivity
    refine ⟨ball z _,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr),?_⟩
    filter_upwards [(hg z).eventually (ball_mem_nhds _ (show 0 < ε/3 by positivity))] with n hn
    intro y hy
    have ht := lt_min_iff.mp (mem_ball.mp hy)
    have hw := (lt_div_iff₀' hM).mp ht.2
    have he := le_of_tendsto' ((hg y).dist (hg z)) (fun n => hz n y ht.1)
    have hh : dist (F n z) (g z) < ε/3 := hn
    linarith only [ht.2,hw,he,hh,hz n y ht.1,dist_triangle (g y) (g z) (F n y),
      dist_triangle (F n y) (F n z) (g z),dist_comm (F n y) (g z)]
  exact differentiableOn_univ.mp (hu.differentiableOn
    (Eventually.of_forall fun n => (hf n).differentiableOn) isOpen_univ)

theorem regular (hf : ∀ n, Differentiable ℂ (F n)) (h : LocalBound F) {g : ℝ → ℝ}
    (hl : ∀ x : ℝ, Tendsto (fun n => (F n x).re) atTop (𝓝 (g x))) :
    ContDiff ℝ ⊤ g := by
  obtain ⟨v,hv,hc⟩ := entire hf h
  have he : g = Complex.reCLM ∘ v ∘ Complex.ofRealCLM := by
    funext x
    exact tendsto_nhds_unique ((hl x).mono_left Nat.hyperfilter_le_atTop)
      ((Complex.continuous_re.tendsto _).comp (hc x))
  rw [he]
  exact Complex.reCLM.contDiff.comp
    (((hv.contDiff (n:=⊤)).restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)

end HHM.Normal
