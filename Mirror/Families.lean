module

public import Mirror.Semigroup
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Full trace identities at positive temperatures. -/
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

variable {H : ∀ k, Sq (M k)} {t s β : ℝ}

def propagator (H : ∀ k, Sq (M k)) (t : ℝ) := limUnder atTop (T.lifted H t)
def times (A : ∀ k, Sq (M k)) (u : HS Ω) :=
  limUnder atTop (fun k => actHS (T.loc k) (A k) u)

def Domain (H : ∀ k, Sq (M k)) : Prop :=
  (∀ k, (H k).IsSymm) ∧ T.MatrixField H ∧
    ∀ t : ℝ, 0 < t → ∃ c, ∀ k, partition (H k) t ≤ c

def Observable (A : ∀ k, Sq (M k)) : Prop :=
  T.MatrixField A ∧ ∃ c, ∀ k, ‖A k‖ ≤ c

variable {T}

theorem Domain.lim (h : T.Domain H) (ht : 0 < t) :
    Tendsto (T.lifted H t) atTop (𝓝 (T.propagator H t)) := by
  obtain ⟨_,hb⟩ := h.2.2 (t+t) (by positivity)
  obtain ⟨v,hv⟩ := T.lifted_converges h.1 h.2.1 hb
  rwa [propagator,hv.limUnder_eq]

theorem Domain.pos [∀ k, Nonempty (M k)] (h : T.Domain H) (ht : 0 < t) :
    0 < ‖T.propagator H t‖^2 :=
  T.nonzero h.1 h.2.1 (h.lim ht)

theorem Domain.trace (h : T.Domain H) (hb : 0 < β) :
    HasSum (fun x => T.propagator H β (x,x)) (‖T.propagator H (β/2)‖^2) :=
  T.diagonal_sum h.1 (h.lim (half_pos hb)) (by rw [add_halves]; exact h.lim hb)

theorem Observable.lim (ha : T.Observable A) (u : HS Ω) :
    Tendsto (fun k => actHS (T.loc k) (A k) u) atTop (𝓝 (T.times A u)) := by
  obtain ⟨_,hb⟩ := ha.2
  obtain ⟨v,hv⟩ := T.action ha.1 hb u
  rwa [times,hv.limUnder_eq]

theorem Observable.sum (ha : T.Observable A) (u : HS Ω) (x y : Ω) :
    HasSum (fun z => T.entry A x z * u (z,y)) (T.times A u (x,y)) := by
  obtain ⟨_,hb⟩ := ha.2
  exact T.product ha.1 hb (ha.lim u) x y

theorem Observable.mark (ha : T.Observable A) (h : T.Domain H) (ht : 0 < t) :
    Tendsto (T.vector (fun k => A k * heat (H k) t)) atTop
      (𝓝 (T.times A (T.propagator H t))) := by
  obtain ⟨_,hb⟩ := ha.2
  exact T.action_limit (B:=fun k => heat (H k) t) hb (ha.lim _) (h.lim ht)

variable [∀ k, Nonempty (M k)]

theorem Domain.pairing (h : T.Domain H) (hb : 0 < β)
    (ha : T.Observable A) (hc : T.Observable B) :
    Tendsto (fun k => thermalAvg (H k) β ((A k)ᵀ * B k)) atTop
      (𝓝 (inner ℝ (T.times A (T.propagator H (β/2))) (T.times B (T.propagator H (β/2))) /
      ‖T.propagator H (β/2)‖^2)) := by
  have ht := half_pos hb
  simpa only [add_halves] using T.mixed_trace (A:=A) (B:=B) h.1 (ha.mark h ht) (hc.mark h ht)
    (h.lim ht) (h.pos ht)

theorem Domain.onepoint (h : T.Domain H) (hb : 0 < β) (ha : T.Observable A) :
    Tendsto (fun k => thermalAvg (H k) β (A k)) atTop
      (𝓝 (inner ℝ (T.propagator H (β/2)) (T.times A (T.propagator H (β/2))) /
      ‖T.propagator H (β/2)‖^2)) := by
  have ht := half_pos hb
  simpa only [add_halves] using T.linear_trace (B:=A) h.1 (ha.mark h ht)
    (h.lim ht) (h.pos ht)

end Tower
end HHM.Full
