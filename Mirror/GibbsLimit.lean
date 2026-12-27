module

public import Mirror.Strong
public import Mirror.Model
public import Mirror.LinearField
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Gibbs products by the Hilbert-space norm formula. This also
identifies observables that are not products of cut matrices. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
namespace HHM.Full

namespace Tower
variable {M : ℕ → Type} {Ω : Type} (T : Tower M Ω)
variable [DecidableEq Ω] [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
    {A B : ∀ k, Sq (M k)} {k l n : ℕ} {C : ℝ}

variable {H : ∀ k, Sq (M k)} {t : ℝ} {u v w : HS Ω}


theorem mixed_trace (hh : ∀ k, (H k).IsSymm)
    (hv : Tendsto (T.vector (fun k => A k * heat (H k) t)) atTop (𝓝 v))
    (hw : Tendsto (T.vector (fun k => B k * heat (H k) t)) atTop (𝓝 w))
    (hu : Tendsto (T.lifted H t) atTop (𝓝 u)) (hp : 0 < ‖u‖^2) :
    Tendsto (fun k => thermalAvg (H k) (t+t) ((A k)ᵀ * B k)) atTop
      (𝓝 (inner ℝ v w / ‖u‖^2)) := by
  refine ((hv.inner (𝕜:=ℝ) hw).div (T.partitions hh hu) hp.ne').congr ?_
  intro k
  change inner ℝ (put (T.loc k) _) (put (T.loc k) _) / _ = _
  rw [against,cut_put,transpose_mul,heat_tr,(hh k).eq]
  rw [← Matrix.mul_assoc,trace_mul_cycle _ _ (heat (H k) t),← Matrix.mul_assoc]
  change _ = (heat (H k) (t+t) * ((A k)ᵀ * B k)).trace / _
  rw [heat_add,Matrix.mul_assoc _ (A k)ᵀ]
  rfl

theorem linear_trace (hh : ∀ k, (H k).IsSymm)
    (hw : Tendsto (T.vector (fun k => B k * heat (H k) t)) atTop (𝓝 w))
    (hu : Tendsto (T.lifted H t) atTop (𝓝 u)) (hp : 0 < ‖u‖^2) :
    Tendsto (fun k => thermalAvg (H k) (t+t) (B k)) atTop
      (𝓝 (inner ℝ u w / ‖u‖^2)) := by
  simpa only [transpose_one,one_mul] using T.mixed_trace (A:=fun _ => 1)
    (B:=B) hh (by simp only [one_mul]; exact hu) hw hu hp

theorem density_trace (hh : ∀ k, (H k).IsSymm)
    (hw : Tendsto (T.vector (fun k => B k * heat (H k) t)) atTop (𝓝 w))
    (hu : Tendsto (T.lifted H t) atTop (𝓝 u)) (hp : 0 < ‖u‖^2) :
    Tendsto (fun k => thermalAvg (H k) (t+t) ((B k)ᵀ * B k)) atTop
      (𝓝 (‖w‖^2 / ‖u‖^2)) := by
  simpa only [real_inner_self_eq_norm_sq] using T.mixed_trace (A:=B)
    (B:=B) hh hw hw hu hp

end Tower
end HHM.Full
