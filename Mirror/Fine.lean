module

public import Mirror.Drift
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The time resolution is fixed before the spatial volume, inverse temperature or Fock section is sent to infinity. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y z : I}

open Filter Topology

def mass (A : Sq (Ph K)) := ∑ j, ∑ k, |A j k|

theorem mass_tr (A : Sq (Ph K)) : mass Aᵀ = mass A := sum_comm

theorem finite_mass (K : ℕ) (r ω ρ a c : ℝ) (h : Summable (fun p : ℕ × ℕ =>
    |drift K r ω ρ a c p.1 p.2|)) :
    mass (bridge K ω r (ρ-a) (a+c) (ρ-c) - rim K ω r ρ) ≤
      ∑' p : ℕ × ℕ, |drift K r ω ρ a c p.1 p.2| := by
  refine le_trans (le_of_eq ?_)
    (h.sum_le_tsum (range (K+1) ×ˢ range (K+1)) (fun _ _ => abs_nonneg _))
  rw [sum_product]
  simp only [mass,drift_eq]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ k : Ph K, |drift K r ω ρ a c j k|)]
  exact sum_congr rfl fun j _ => Fin.sum_univ_eq_sum_range (fun k => |drift K r ω ρ a c j k|) _

theorem fine {ω ρ ε : ℝ} (hw : 0 < ω) (hp : 0 < ρ) (he : 0 < ε) (r : ℝ) :
    ∃ δ > 0, ∀ᶠ K in atTop, ∀ a c : ℝ, 0 ≤ a → a ≤ δ → 0 ≤ c → c ≤ δ →
      mass (bridge K ω r (ρ-a) (a+c) (ρ-c) - rim K ω r ρ) ≤ ε := by
  let f := (atTop : Filter ℕ) ×ˢ (𝓝 (0:ℝ) ×ˢ 𝓝 (0:ℝ))
  let b := fun x : ℕ × ℝ × ℝ => |x.2.1|
  let d := fun x : ℕ × ℝ × ℝ => |x.2.2|
  let v (x : ℕ × ℝ × ℝ) (p : ℕ × ℕ) :=
    |drift x.1 r ω ρ (b x) (d x) p.1 p.2|
  have hk : Tendsto Prod.fst f atTop := tendsto_fst
  have hb : Tendsto b f (𝓝 0) := by
    simpa only [abs_zero] using
      (show Tendsto (fun x => x.2.1) f (𝓝 (0:ℝ)) from tendsto_fst.comp tendsto_snd).abs
  have hd : Tendsto d f (𝓝 0) := by
    simpa only [abs_zero] using
      (show Tendsto (fun x => x.2.2) f (𝓝 (0:ℝ)) from tendsto_snd.comp tendsto_snd).abs
  have bound : ∀ᶠ x in f, ∀ p, ‖v x p‖ ≤ dome ω ρ p := by
    filter_upwards [hb.eventually (ge_mem_nhds (half_pos hp)),
      hd.eventually (ge_mem_nhds (half_pos hp))] with x hx hy
    intro p
    unfold v
    rw [Real.norm_eq_abs,abs_abs]
    exact drift_le _ _ hw.le (abs_nonneg _) hx (abs_nonneg _) hy _ _
  have hv := tendsto_tsum_of_dominated_convergence (f:=v) (g:=fun _ => 0)
    (dome_sum hw hp) (fun p => drift_limit hw.le hk hb hd
      (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) r ρ p.1 p.2) bound
  rw [tsum_zero] at hv
  have hh := (hv.eventually (ge_mem_nhds he)).and bound
  obtain ⟨u,hu,w,hw',huv⟩ := eventually_prod_iff.mp hh
  obtain ⟨l,hl,s,hs,hls⟩ := eventually_prod_iff.mp hw'
  obtain ⟨α,hα,hα'⟩ := Metric.eventually_nhds_iff.mp hl
  obtain ⟨β,hβ,hβ'⟩ := Metric.eventually_nhds_iff.mp hs
  refine ⟨min (α/2) (β/2), lt_min (half_pos hα) (half_pos hβ), ?_⟩
  filter_upwards [hu] with K hK
  intro a c ha ha' hc hc'
  have hm := huv hK (hls (hα' (y:=a) (by rw [Real.dist_eq,sub_zero,abs_of_nonneg ha]; linarith [(le_min_iff.mp ha').1]))
    (hβ' (y:=c) (by rw [Real.dist_eq,sub_zero,abs_of_nonneg hc]; linarith [(le_min_iff.mp hc').2])))
  have ht := (Summable.of_norm_bounded (dome_sum hw hp) hm.2)
  have hg := hm.1
  change ∑' p, v (K,a,c) p ≤ ε at hg
  simp only [v,b,d,abs_of_nonneg ha,abs_of_nonneg hc] at ht hg
  exact (finite_mass K r ω ρ a c ht).trans hg

end HHM.Atom
