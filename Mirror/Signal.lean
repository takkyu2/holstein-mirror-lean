module

public import Mirror.CubeSignal
public import Mirror.PlaneSignal
public import Mirror.JointLimit
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Simultaneous compactness for the local two-point data and persistence of the signal along an unbounded set of displacements. -/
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

variable {ι : Type} {f : Filter ι} {D : ι → ℕ} {b : ι → ℝ}
    {F : Filter Box} {q : Params n m} {C : Data n m}

theorem converge_interval {U : Ultrafilter ι} {a : ι → ℝ} {M : ℝ}
    (ha : ∀ᶠ i in U, |a i| ≤ M) : ∃ v, Tendsto a U (𝓝 v) := by
  have ht : (U.map a : Filter ℝ) ≤ 𝓟 (Set.Icc (-M) M) := by
    rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
    exact ha.mono fun _ hi => abs_le.mp hi
  obtain ⟨v,_,hv⟩ := isCompact_Icc.ultrafilter_le_nhds _ ht
  exact ⟨v,by rwa [Ultrafilter.coe_map] at hv⟩

theorem Joint.cluster (h : Joint f D b) (q : Params n m) :
    ∃ f' ≤ f, Joint f' D b ∧ ∃ C, At q f' D b C := by
  let := h.proper
  let U := Ultrafilter.of f
  have hu : (U : Filter ι) ≤ f := Ultrafilter.of_le _
  have hh : Joint U D b :=
    ⟨inferInstance,h.large.mono_left hu,h.cold.mono_left hu,h.even.filter_mono hu⟩
  refine ⟨U,hu,hh,?_⟩
  have he (a v : Fin m) (z : Point n) :
      ∃ w, Tendsto (fun i => quadrature (D i) q.ω q.r q.t q.γ q.ξ (b i) a v z) U (𝓝 w) :=
    converge_interval ((hh.slice q).mono fun _ hi => quadrature_cap hi.1 q.positive hi.2 _ _ _ _ _)
  choose C hc using he
  exact ⟨C,hc⟩

theorem Limit.signal (h : Limit q F C) (a b : Fin m) :
    ∃ᶠ z in cofinite, 0.003 ≤ C a b z := by
  have hd : n = 2 ∨ n = 3 := by
    obtain ⟨ω,r,g,γ,ξ,row,_⟩ := q
    cases row <;> simp
  rcases hd with rfl|rfl
  · exact h.plane a b
  exact h.cube a b

theorem Joint.far (h : Joint f D b) (hc : At q f D b C) (a v : Fin m) :
    ∃ᶠ z : Point n in cofinite, ∃ p, 0.006*Atom.franck q.r ^ 2 ≤ p ∧
      Tendsto (fun i => physical (D i) q.ω q.r q.t q.γ q.ξ (b i) a v z) f (𝓝 p) := by
  refine (((h.limit hc).signal a v).and_eventually (eventually_cofinite_ne 0)).mono ?_
  intro z hz
  refine ⟨_,?_,h.physical_limit hc a v hz.2⟩
  linarith only [mul_le_mul_of_nonneg_right hz.1 (sq_nonneg (Atom.franck q.r))]

end HHM.Ground
