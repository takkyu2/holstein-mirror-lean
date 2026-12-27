module

public import Mirror.Peak
public import Mirror.H33
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The minimum at zero wave number persists by rounding both circles. An optical lower bound then gives the ordered static limit. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open Plaquette.Crystal HHM.Ground
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

variable {ι : Type} {f : Filter ι} {D : ι → ℕ} {b : ι → ℝ}
    {F : Filter Box} {q : Params n m} {C : Data n m} {R : Record n}

def Record.steady (R : Record n) (i j : Fin n) (p : ℝ) :=
  sInf (R.kernel i j p '' Set.Ioi 0)

namespace Dynamics
variable (h : Dynamics q F C R) (i j : Fin n) (hn : i ≠ j)
include h hn

theorem minimum (p : ℝ) {η : ℝ} (he : 0 < η) :
    R.kernel i j 0 η ≤ R.kernel i j p η := by
  have := h.proper
  have hv := round_limit h.cold η
  refine le_of_tendsto_of_tendsto (h.optical_limit i j he hv) (h.rounded j i p he hv) ?_
  filter_upwards [h.fits,hv.eventually (lt_mem_nhds he)] with u hu hv'
  have hb : 0 < u.β := by linarith only [hu.late]
  exact box_minimum hu hv' ⟨index u.β η,round_eq hb η⟩ i j hn p

variable {c : ℝ} (ho : ∀ η, 0 < η → c ≤ R.kernel i j 0 η)
include ho

theorem bounded (p : ℝ) : BddBelow (R.kernel i j p '' Set.Ioi 0) := by
  refine ⟨c,?_⟩
  rintro _ ⟨η,hη,rfl⟩
  exact (ho _ hη).trans (h.minimum i j hn p hη)

theorem lower (p : ℝ) : c ≤ R.steady i j p := by
  apply le_csInf (Set.nonempty_Ioi.image _)
  rintro _ ⟨η,hη,rfl⟩
  exact (ho _ hη).trans (h.minimum i j hn p hη)

theorem upper (p : ℝ) {η : ℝ} (he : 0 < η) :
    R.steady i j p ≤ R.kernel i j p η :=
  csInf_le (h.bounded i j hn ho p) ⟨η,he,rfl⟩

theorem static_limit (p : ℝ) :
    Tendsto (R.kernel i j p) (𝓝[>] 0) (𝓝 (R.steady i j p)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact eventually_mem_nhdsWithin.mono fun η he => ha.trans_le (h.upper i j hn ho p he)
  intro a ha
  obtain ⟨_,⟨η,hη,rfl⟩,hl⟩ := exists_lt_of_csInf_lt (Set.nonempty_Ioi.image _) ha
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show 0 < η from hη))] with v hv hv'
  exact (h.mono j i p hv hv'.le).trans_lt hl

theorem transverse : Tendsto (R.steady i j) (𝓝 0) (𝓝 (R.steady i j 0)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun p => ha.trans_le
      (h.lower i j hn (fun _ he => h.upper i j hn ho 0 he) p)
  intro a ha
  obtain ⟨_,⟨η,hη,rfl⟩,hl⟩ := exists_lt_of_csInf_lt (Set.nonempty_Ioi.image _) ha
  filter_upwards [((h.continuous_kernel i j hη).tendsto 0).eventually
    (gt_mem_nhds hl)] with p hp
  exact (h.upper i j hn ho p hη).trans_lt hp

end Dynamics
end HHM.RT
