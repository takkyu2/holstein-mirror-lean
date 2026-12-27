module

public import Mirror.HeatApprox
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Strong convergence of the two real components of the unitary group, including inputs that themselves have convergent Hilbert–Schmidt lifts. -/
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
def Acts (T : Tower M Ω) (A : ∀ k, Sq (M k)) : Prop :=
  ∀ ⦃B : ∀ k, Sq (M k)⦄ ⦃v : HS Ω⦄, Tendsto (T.vector B) atTop (𝓝 v) →
    ∃ w, Tendsto (T.vector fun i => A i * B i) atTop (𝓝 w)

theorem Observable.acts (h : T.Observable A) : T.Acts A := by
  intro B v hv
  obtain ⟨c,hc⟩ := h.2
  exact ⟨_,T.action_limit hc (h.lim _) hv⟩

omit [∀ k, DecidableEq (M k)] in
theorem Acts.mul (ha : T.Acts A) (hb : T.Acts B) : T.Acts (fun k => A k * B k) := by
  intro D v hv
  obtain ⟨w,hw⟩ := hb hv
  simpa only [Matrix.mul_assoc] using ha hw

omit [∀ k, DecidableEq (M k)] in
theorem Acts.sub (ha : T.Acts A) (hb : T.Acts B) : T.Acts (fun k => A k - B k) := by
  intro D v hv
  obtain ⟨w,hw⟩ := ha hv
  obtain ⟨z,hz⟩ := hb hv
  refine ⟨w-z,?_⟩
  unfold vector
  simpa only [vector,Matrix.sub_mul,put_sub] using hw.sub hz

variable [∀ k, Nonempty (M k)]
theorem Domain.func_acts (h : T.Domain H) {f : ℝ → ℝ} (hf : Continuous f)
    (hc : ∀ x, |f x| ≤ 1) : T.Acts (fun i => func (h.1 i) f) := by
  intro D v hv
  have hm (k : ℕ) := func_norm (h.1 k) hc
  have he : CauchySeq (fun k => actHS (T.loc k) (func (h.1 k) f) v) := by
    apply cauchy_error
    intro ε hε
    obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (T.truncate v) ε hε).exists
    refine ⟨_,fixed_func h hf hc (clip (T.loc n) v),Eventually.of_forall fun k => ?_⟩
    refine (act_dist _ (hm k) _ _).trans ?_
    rw [one_mul,dist_comm]
    exact hn.le
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete he
  exact ⟨w,T.action_limit hm hw hv⟩

theorem Domain.thermal (h : T.Domain H) {β : ℝ} (hb : 0 < β) (ha : T.Acts A) :
    ∃ x, Tendsto (fun k => state (H k) β (A k)) atTop (𝓝 x) := by
  have ht := half_pos hb
  obtain ⟨w,hw⟩ := ha (B:=fun k => heat (H k) (β/2)) (h.lim ht)
  have hu := T.linear_trace (B:=A) h.1 hw (h.lim ht) (h.pos ht)
  rw [add_halves] at hu
  exact ⟨_,hu⟩

end HHM.Full.Tower
