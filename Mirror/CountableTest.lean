module

public import Mirror.Abel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Pass an Abel integral through a net. Coarsen the filter using the rational times and the common modulus only. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped ComplexConjugate
open MeasureTheory
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {H : Sq I} {A B : CM I} {s : ℝ}

variable {ι : Type} {F : Filter ι} {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ}

def regular (C : ℝ) (f : ℝ → ℝ) :=
  (∀ s t, |f s - f t| ≤ C*|s-t|) ∧ (∀ s, |f s| ≤ 2)

theorem regular.cont (hc : 0 < C) (h : regular C g) : Continuous g := by
  refine LipschitzWith.continuous (K:=⟨C,hc.le⟩) ?_
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq,Real.dist_eq]; exact h.1 s t

theorem regular_limit [F.NeBot] (hr : ∀ᶠ i in F, regular C (f i))
    (h : ∀ s, Tendsto (fun i => f i s) F (𝓝 (g s))) : regular C g :=
  ⟨fun s t => le_of_tendsto (((h s).sub (h t)).abs) (hr.mono fun _ h' => h'.1 s t),
    fun s => le_of_tendsto (h s).abs (hr.mono fun _ h' => h'.2 s)⟩

theorem dense_times (hc : 0 < C) (hr : ∀ᶠ i in F, regular C (f i))
    (hg : regular C g) (h : ∀ s : ℚ, Tendsto (fun i => f i s) F (𝓝 (g s)))
    (s : ℝ) : Tendsto (fun i => f i s) F (𝓝 (g s)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨r,ha,hb⟩ := exists_rat_btwn (show s < s + (ε/3)/C by
    exact lt_add_of_pos_right _ (by positivity))
  have hm : C*|s-r| < ε/3 := by
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr ha),mul_comm]
    exact (lt_div_iff₀ hc).mp (by linarith)
  filter_upwards [hr,Metric.tendsto_nhds.mp (h r) _ (by positivity : 0 < ε/3)] with i hi hh
  rw [Real.dist_eq] at hh ⊢
  linarith only [hm,hh,hi.1 s r,hg.1 s r,abs_sub_le (f i s) (f i r) (g s),
    abs_sub_le (f i r) (g r) (g s),abs_sub_comm (g r) (g s)]

def damping (η : ℝ) (f : ℝ → ℝ) := ∫ s in Set.Ioi (0:ℝ), Real.exp (-η*s) * f s

theorem damping_limit [F.NeBot] {η : ℝ} {v : ι → ℝ} (he : 0 < η)
    (hv : Tendsto v F (𝓝 η)) (hc : 0 < C) (hr : ∀ᶠ i in F, regular C (f i))
    (h : ∀ s, Tendsto (fun i => f i s) F (𝓝 (g s))) :
    Tendsto (fun i => damping (v i) (f i)) F (𝓝 (damping η g)) := by
  let G : Filter ι := comap v (𝓝 η) ⊓
    comap (fun i (r : ℚ) => f i r) (𝓝 (fun r : ℚ => g r)) ⊓ 𝓟 {i | regular C (f i)}
  have hG : F ≤ G := le_inf (le_inf (tendsto_iff_comap.mp hv)
    (tendsto_iff_comap.mp (tendsto_pi_nhds.mpr fun r => h r))) (le_principal_iff.mpr hr)
  have hv' : Tendsto v G (𝓝 η) := tendsto_iff_comap.mpr (inf_le_left.trans inf_le_left)
  have ht : Tendsto (fun i (r : ℚ) => f i r) G (𝓝 (fun r : ℚ => g r)) :=
    tendsto_iff_comap.mpr (inf_le_left.trans inf_le_right)
  have hr' : ∀ᶠ i in G, regular C (f i) := le_principal_iff.mp inf_le_right
  have h' := dense_times hc hr' (regular_limit hr h) (tendsto_pi_nhds.mp ht)
  refine Tendsto.mono_left ?_ hG
  unfold damping
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s => Real.exp (-(η/2)*s) * 2) ?_ ?_
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos (half_pos he)) 0).integrable.mul_const _) ?_
  · filter_upwards [hr'] with i hi
    exact (Continuous.mul (by fun_prop) (hi.cont hc)).aestronglyMeasurable
  · filter_upwards [hr',hv'.eventually (lt_mem_nhds (half_lt_self he))] with i hi hi'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hi'.le)
      (le_of_lt hs))) (hi.2 s) (abs_nonneg _) (Real.exp_pos _).le
  · exact Eventually.of_forall fun s => ((Real.continuous_exp.tendsto _).comp (hv'.neg.mul_const s)).mul (h' s)

end HHM.RT
