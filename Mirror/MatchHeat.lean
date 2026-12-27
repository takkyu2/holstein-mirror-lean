module

public import Mirror.Specification
public import Mirror.Origin
public import Mirror.Partition
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The matrix generator and trace on the infinite countable basis determine the same heat law as the finite compressions. -/
@[expose] public section
noncomputable section
open Matrix Finset Filter Topology
open scoped Kronecker
open scoped Matrix.Norms.L2Operator
open HHM.Full
namespace Mirror
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

theorem heat_of_domain {M : ℕ → Type} {Ω : Type} (T : Tower M Ω)
    [DecidableEq Ω] [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)] [∀ k, Nonempty (M k)]
    {H : ∀ k, Sq (M k)} {Z : ℝ → ℝ} (h : T.Domain H) (c : ℝ)
    (hc : ∀ k i, (H k * H k) i i ≤ H k i i ^ 2 + c)
    (hz : ∀ s, 0 < s → Z s = ‖T.propagator H (s/2)‖^2) :
    HeatLaw (fun k => T.loc k) H Z := by
  refine ⟨T.propagator H,?_,?_,?_⟩
  · intro s hs
    rw [hz s hs]
    exact ⟨h.lim hs,h.trace hs,rfl,h.pos (half_pos hs)⟩
  · intro s t hs ht
    exact T.semigroup (h.lim hs) (h.lim ht) (h.lim (add_pos hs ht))
  intro k x y
  have he := h.generator c hc (T.loc k x) (T.loc k y)
  simp only [EmbeddingLike.apply_eq_iff_eq,T.entry_loc h.2.1] at he
  exact he

theorem zero_trace (sh : HHM.Shape n d m γ ξ) (hw : 0 < ω) (r t : ℝ) (hb : 0 < β) :
    Z m ω r t γ ξ β (0 : Field n d) = ‖boltz n d m ω r t γ ξ (β/2)‖^2 := by
  have h := domain sh hw r t
  have hf := Z_limit sh hw r t hb 0
  simp only [HHM.zero_field,HHM.Wind.trace_real] at hf
  have hp := (tower n d m).partitions h.1 (h.lim (half_pos hb))
  simp only [add_halves] at hp
  exact tendsto_nhds_unique hf hp

theorem uncharged (sh : HHM.Shape n d m γ ξ) (hw : 0 < ω) (r t : ℝ) :
    HeatLaw (Ω:=Basis (Site n d m)) loc (sections n d m ω r t γ ξ)
      (fun β => Z m ω r t γ ξ β (0 : Field n d)) := by
  refine heat_of_domain (tower n d m) (domain sh hw r t)
    ((|t| * ((Fintype.card (HHM.Arc n d m) : ℝ)*16))^2) ?_ (fun _ => zero_trace sh hw r t)
  intro k i
  simpa only [sections,HHM.Arc.identity] using per_state (HHM.Arc.net sh) ω r t i

end Mirror
