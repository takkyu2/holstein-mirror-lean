module

public import Mirror.Differentiate
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The limiting Kubo trace uses only the full half-temperature vector, full current operators and the real and imaginary parts of the group. -/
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
    {A B H : ∀ k, Sq (M k)} {k l n : ℕ} {R : ℝ}

open HHM.RT
variable {X Y : End Ω}

variable [∀ k, Nonempty (M k)] {C S : ℝ → End Ω} {β : ℝ}

theorem Realizes.thermal (h : T.Domain H) (hb : 0 < β) (hx : T.Realizes A X) :
    let U := T.propagator H (β/2)
    Tendsto (fun k => state (H k) β (A k)) atTop (𝓝 (inner ℝ U (X U)/‖U‖^2)) := by
  have ht := half_pos hb
  have hw := hx (B:=fun k => heat (H k) (β/2)) (h.lim ht)
  simpa only [add_halves] using! T.linear_trace (B:=A) h.1 hw (h.lim ht) (h.pos ht)

theorem Realizes.pairing (h : T.Domain H) (hb : 0 < β)
    (hx : T.Realizes A X) (hy : T.Realizes B Y) :
    let U := T.propagator H (β/2)
    Tendsto (fun k => state (H k) β ((A k)ᵀ * B k)) atTop
      (𝓝 (inner ℝ (X U) (Y U)/‖U‖^2)) := by
  have ht := half_pos hb
  have hw := hx (B:=fun k => heat (H k) (β/2)) (h.lim ht)
  have hv := hy (B:=fun k => heat (H k) (β/2)) (h.lim ht)
  simpa only [add_halves] using! T.mixed_trace (A:=A) (B:=B) h.1 hw hv (h.lim ht) (h.pos ht)

def beat (C S X : End Ω) := (C.comp X).comp S - (S.comp X).comp C

theorem Oscillation.line (h : T.Oscillation H C S) (hb : 0 < β)
    (hx : T.Realizes A X) (hy : T.Realizes B Y) (ht : ∀ k, (B k)ᵀ = -B k) (s : ℝ) :
    let U := T.propagator H (β/2)
    let V := beat (C s) (S s) X
    Tendsto (fun k => RT.line (H k) β s (A k) (B k)) atTop
      (𝓝 (inner ℝ U (Y (V U) - V (Y U))/‖U‖^2)) := by
  have hw : T.Realizes (fun k => swing (h.domain.1 k) s (A k)) (beat (C s) (S s) X) :=
    (((h.cos s).mul hx).mul (h.sin s)).sub (((h.sin s).mul hx).mul (h.cos s))
  simp_rw [line_real (h.domain.1 _),lie,ht,Matrix.neg_mul,Matrix.mul_neg,neg_sub_neg]
  exact ((hy.mul hw).sub (hw.mul hy)).thermal h.domain hb

end HHM.Full.Tower
