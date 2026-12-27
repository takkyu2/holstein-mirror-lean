module

public import Mirror.OddWave
public import Mirror.MovingInput
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Existence of the physical current commutator on the full oscillator space at every fixed time and temperature. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
namespace HHM.Full.Tower
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {M : ℕ → Type} {Ω : Type} {T : Tower M Ω}
  [DecidableEq Ω] [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
    {A B H : ∀ k, Sq (M k)} {k l n : ℕ} {C : ℝ}

open HHM.RT
variable [∀ k, Nonempty (M k)] (h : T.Domain H)

theorem Domain.swing (ha : T.Observable A) (s : ℝ) :
    T.Acts (fun k => RT.swing (h.1 k) s (A k)) := by
  have hc : T.Acts (fun k => cosOp (h.1 k) s) :=
    h.func_acts (f:=fun x => Real.cos (s*x)) (by fun_prop) fun _ => Real.abs_cos_le_one _
  have hs : T.Acts (fun k => sinOp (h.1 k) s) :=
    h.func_acts (f:=fun x => Real.sin (s*x)) (by fun_prop) fun _ => Real.abs_sin_le_one _
  exact ((hc.mul ha.acts).mul hs).sub ((hs.mul ha.acts).mul hc)

omit [DecidableEq Ω] [∀ k, Nonempty (M k)] in
theorem Observable.tr (hb : T.Observable B) : T.Observable (fun k => (B k)ᵀ) := by
  obtain ⟨c,hc⟩ := hb.2
  exact ⟨hb.1.tr,c,fun k => (norm_tr _).le.trans (hc k)⟩

include h in
theorem Domain.time {β : ℝ} (ht : 0 < β) (ha : T.Observable A) (hb : T.Observable B)
    (s : ℝ) : ∃ v, Tendsto (fun k => line (H k) β s (A k) (B k)) atTop (𝓝 v) := by
  simp_rw [line_real (h.1 _)]
  have hs := h.swing ha s
  exact h.thermal ht ((hs.mul hb.tr.acts).sub (hb.tr.acts.mul hs))

end HHM.Full.Tower
