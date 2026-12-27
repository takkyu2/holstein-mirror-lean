module

public import Mirror.Coordinates
public import Mirror.Parameters
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The iterated limit, with oscillator rank sent to infinity in each fixed box before taking a local limit along an arbitrary filter. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Mirror Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open Filter Topology
namespace HHM.Ground
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r g γ ξ β : ℝ}

variable {ι : Type} {f : Filter ι} {D : ι → ℕ} {b : ι → ℝ} {q : Params n m} {C : Data n m}

def rankLimit (f : Filter ι) (D : ι → ℕ) (b : ι → ℝ) : Filter Box :=
  ((f.curry atTop : Filter (ι × ℕ))).map (fun p => ⟨D p.1,p.2,b p.1⟩)

theorem rank_event {P : Box → Prop} :
    (∀ᶠ s in rankLimit f D b, P s) ↔ ∀ᶠ i in f, ∀ᶠ k in atTop, P ⟨D i,k,b i⟩ := by
  rw [rankLimit,eventually_map,eventually_curry_iff]

theorem rank_value {g : Box → ℝ} {h : ι → ℝ} {v : ℝ}
    (ha : ∀ᶠ i in f, Tendsto (fun k => g ⟨D i,k,b i⟩) atTop (𝓝 (h i)))
    (hb : Tendsto h f (𝓝 v)) : Tendsto g (rankLimit f D b) (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hp := half_pos he
  rw [rank_event]
  filter_upwards [ha,Metric.tendsto_nhds.mp hb _ hp] with i hi hv
  filter_upwards [Metric.tendsto_nhds.mp hi _ hp] with k hk
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hk hv).trans_eq (add_halves ε))

structure Joint (f : Filter ι) (D : ι → ℕ) (b : ι → ℝ) : Prop where
  proper : f.NeBot
  large : Tendsto D f atTop
  cold : Tendsto b f atTop
  even : ∀ᶠ i in f, Even (D i)

def At (q : Params n m) (f : Filter ι) (D : ι → ℕ) (b : ι → ℝ) (C : Data n m) : Prop :=
  ∀ a v z, Tendsto (fun i => quadrature (D i) q.ω q.r q.t q.γ q.ξ (b i) a v z) f (𝓝 (C a v z))

theorem Joint.slice (h : Joint f D b) (q : Params n m) :
    ∀ᶠ i in f, Shape n (D i) m q.γ q.ξ ∧ 0 < b i := by
  filter_upwards [h.large.eventually (eventually_gt_atTop 0),
    h.cold.eventually (eventually_gt_atTop 0)] with i hd hb
  exact ⟨q.shape hd,hb⟩

theorem Joint.limit (h : Joint f D b) (hc : At q f D b C) : Limit q (rankLimit f D b) C where
  proper := by
    have := h.proper
    refine ⟨fun he => ?_⟩
    have hm : ∀ᶠ _ in rankLimit f D b, False := by rw [he]; simp
    obtain ⟨_,h0⟩ := (rank_event.mp hm).exists
    exact h0.exists.choose_spec
  large := by
    rw [tendsto_atTop]
    intro x
    rw [rank_event]
    exact (tendsto_atTop.mp h.large x).mono fun _ hi => Eventually.of_forall fun _ => hi
  cold := by
    rw [tendsto_atTop]
    intro x
    rw [rank_event]
    exact (tendsto_atTop.mp h.cold x).mono fun _ hi => Eventually.of_forall fun _ => hi
  full := by
    rw [tendsto_atTop]
    intro x
    rw [rank_event]
    exact Eventually.of_forall fun _ => eventually_ge_atTop x
  even := rank_event.mpr (h.even.mono fun _ hi => Eventually.of_forall fun _ => hi)
  corr a v z := rank_value ((h.slice q).mono fun _ hi =>
    to_full hi.1 q.positive hi.2 q.r q.t a v z) (hc a v z)

theorem Joint.physical_limit (h : Joint f D b) (hc : At q f D b C)
    (a v : Fin m) {z : Point n} (hz : z ≠ 0) :
    Tendsto (fun i => physical (D i) q.ω q.r q.t q.γ q.ξ (b i) a v z) f
      (𝓝 (2*Atom.franck q.r ^ 2*C a v z)) := by
  refine ((hc a v z).const_mul _).congr' ?_
  filter_upwards [h.slice q,h.large.eventually (red_faithful hz)] with i hi hy
  rw [map_zero] at hy
  exact (true_pair hi.1 q.hw hi.2 _ _ _ _ hy).symm

end HHM.Ground
