module

public import Mirror.Samples
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Abel transforms of arbitrary joint limits, with a moving positive rate. -/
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

def localR (q : Params n m) (j k : Fin n) (u : Box) (x : Grid n u.d) (η : ℝ) :=
  traceAbel m u.k q.ω q.r q.t q.γ q.ξ u.β j k x 0 η

def Record.response (R : Record n) (j k : Fin n) (z : Point n) (η : ℝ) :=
  damping η (R.L j k z)

namespace Dynamics
variable (h : Dynamics q F C R) (j k : Fin n) (z : Point n) {η a : ℝ}
include h

theorem bounds : ∀ᶠ u in F, regular (clockRate q) (signal q j k z u) :=
  h.fits.mono fun _ hu => ⟨signal_diff hu j k z,fun _ =>
    traceLine_le _ _ _ _ hu.shape (rate_ht q) _ _ _ _ _⟩

theorem limits : regular (clockRate q) (R.L j k z) := by
  have := h.proper
  exact regular_limit (h.bounds j k z) (h.time j k z)

theorem abel_limit {v : Box → ℝ} (he : 0 < η) (hv : Tendsto v F (𝓝 η)) :
    Tendsto (fun u => localR q j k u (red u.d z) (v u)) F (𝓝 (R.response j k z η)) := by
  have := h.proper
  exact damping_limit he hv (rate_pos q) (h.bounds j k z) (h.time j k z)

theorem decay (ha : 0 < a) (ha' : a ≤ 1) (he : 2*a ≤ η) :
    |R.response j k z η| ≤ (8/a)*tailWeight (a/2) z := by
  have := h.proper
  apply le_of_tendsto (h.abel_limit j k z (by linarith : 0 < η) tendsto_const_nhds).abs
  filter_upwards [h.fits,h.large.eventually (rep_red z)] with u hu hr
  simpa only [sub_zero,hr] using! abel_decay j k (red u.d z) 0 hu.shape q.hw (rate_ht q)
    u.k q.r u.β ha ha' he

theorem time_decay (s : ℝ) :
    |R.L j k z s| ≤ 8*(1/2)^rad z * Real.exp |s| := by
  have := h.proper
  apply le_of_tendsto (h.time j k z s).abs
  filter_upwards [h.fits,h.large.eventually (rep_red z)] with u hu hr
  simpa only [sub_zero,dist0,hr] using! line_decay j k (red u.d z) 0 hu.shape q.hw (rate_ht q)
    u.k q.r u.β s

theorem integrand (ha : 0 < a) (ha' : a ≤ 1) (he : 2*a ≤ η) (s : ℝ) (hs : 0 ≤ s) :
    |Real.exp (-η*s)*R.L j k z s| ≤ (8*tailWeight (a/2) z)*Real.exp (-a*s) := by
  have := h.proper
  apply le_of_tendsto ((h.time j k z s).const_mul (Real.exp (-η*s))).abs
  filter_upwards [h.fits,h.large.eventually (rep_red z)] with u hu hr
  simpa only [sub_zero,dist0,hr,tailWeight] using! signal_bound j k (red u.d z) 0 hu.shape q.hw
    (rate_ht q) u.k q.r u.β ha ha' he s hs

end Dynamics
end HHM.RT
