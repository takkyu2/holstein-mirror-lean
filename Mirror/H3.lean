module

public import Mirror.Optical
public import Mirror.StaticLimit
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! All joint zero-temperature local limits, the static transverse kernel and the optical limit. -/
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

namespace Samples

theorem lift (hr : Samples q f D b R) (h : Joint f D b) :
    ∃ F C, Dynamics q F C R := by
  obtain ⟨g,hg,h',C,hC⟩ := h.cluster q
  have hs : Samples q g D b R :=
    ⟨fun j => (hr.stress j).mono_left hg,fun j k z s => (hr.time j k z s).mono_left hg⟩
  exact ⟨_,C,sample_limit h' hC hs⟩

theorem H3 (hr : Samples q f D b R) (h : Joint f D b) (i j : Fin n) (hn : i ≠ j) :
    (∀ p, Tendsto (R.kernel i j p) (𝓝[>] 0) (𝓝 (R.steady i j p))) ∧
    Tendsto (R.steady i j) (𝓝 0) (𝓝 (R.steady i j 0)) ∧
    (∀ p, 10^(-8:ℤ) * (m*q.J) ≤ R.steady i j p) ∧
    (∀ p η, 0 < η → 10^(-8:ℤ) * (m*q.J) ≤ R.kernel i j 0 η ∧
      R.kernel i j 0 η ≤ R.kernel i j p η) := by
  obtain ⟨F,C,hd⟩ := hr.lift h
  have ho : ∀ η, 0 < η → 10^(-8:ℤ) * (m*q.J) ≤ R.kernel i j 0 η :=
    fun _ he => Rod.optical hd he i j
  exact ⟨hd.static_limit i j hn ho,hd.transverse i j hn ho,hd.lower i j hn ho,
    fun p _ he => ⟨ho _ he,hd.minimum i j hn p he⟩⟩

end Samples
end HHM.RT
