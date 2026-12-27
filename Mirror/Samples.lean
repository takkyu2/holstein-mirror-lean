module

public import Mirror.EquiLine
public import Mirror.CountableTest
public import Mirror.Signal
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The local limit contains the stress and the unequal-time commutator at every fixed displacement and real time. -/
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

structure Record (n : ℕ) where
  T : Fin n → ℝ
  L : Fin n → Fin n → Point n → ℝ → ℝ

structure Samples {ι : Type} (q : Params n m) (f : Filter ι) (D : ι → ℕ) (b : ι → ℝ)
    (R : Record n) : Prop where
  stress : ∀ j, Tendsto (fun i => fullStress (D i) m q.ω q.r q.t q.γ q.ξ (b i) j) f (𝓝 (R.T j))
  time : ∀ j k z s, Tendsto (fun i => fullLine m q.ω q.r q.t q.γ q.ξ (b i)
      j k (red (D i) z) 0 s) f (𝓝 (R.L j k z s))

structure Dynamics (q : Params n m) (F : Filter Box) (C : Data n m)
    (R : Record n) : Prop extends Limit q F C where
  stress : ∀ j, Tendsto (force q j) F (𝓝 (R.T j))
  time : ∀ j k z s, Tendsto (fun u => signal q j k z u s) F (𝓝 (R.L j k z s))

variable {ι : Type} {f : Filter ι} {D : ι → ℕ} {b : ι → ℝ}
    {F : Filter Box} {q : Params n m} {C : Data n m} {R : Record n}

theorem sample_limit (h : Joint f D b) (hc : At q f D b C) (hr : Samples q f D b R) :
    Dynamics q (rankLimit f D b) C R where
  toLimit := h.limit hc
  stress j := rank_value (f:=f) (D:=D) (b:=b) (g:=force q j)
    (h:=fun i => fullStress (D i) m q.ω q.r q.t q.γ q.ξ (b i) j)
    ((h.slice q).mono fun _ hi => stress_limit hi.1 q.positive (rate_ht q) hi.2 q.r j) (hr.stress j)
  time j k z s := rank_value (f:=f) (D:=D) (b:=b) (g:=fun u => signal q j k z u s)
    (h:=fun i => fullLine m q.ω q.r q.t q.γ q.ξ (b i) j k (red (D i) z) 0 s)
    ((h.slice q).mono fun i hi => line_limit hi.1 q.positive (rate_ht q) hi.2 q.r j k
      (red (D i) z) 0 s) (hr.time j k z s)

theorem joint_samples (h : Joint f D b) (q : Params n m) :
    ∃ f' ≤ f, Joint f' D b ∧ ∃ C R, At q f' D b C ∧ Samples q f' D b R := by
  obtain ⟨g,hg,h',C,hC⟩ := h.cluster q
  let := h'.proper
  let U := Ultrafilter.of g
  have hu : (U : Filter ι) ≤ g := Ultrafilter.of_le _
  have hh : Joint U D b :=
    ⟨inferInstance,h'.large.mono_left hu,h'.cold.mono_left hu,h'.even.filter_mono hu⟩
  have ht (j : Fin n) : ∃ v, Tendsto
      (fun i => fullStress (D i) m q.ω q.r q.t q.γ q.ξ (b i) j) U (𝓝 v) := by
    refine converge_interval (M:=1) ?_
    filter_upwards [hh.slice q] with i hi
    apply le_of_tendsto (stress_limit hi.1 q.positive (rate_ht q) hi.2 q.r j).abs
    exact Eventually.of_forall fun K => ((Time.law (hermitian ..) _).bound _).trans
      (stress_norm _ _ _ _ _ _ _ hi.1 (rate_ht q))
  have hl (j k : Fin n) (z : Point n) (s : ℝ) : ∃ v, Tendsto
      (fun i => fullLine m q.ω q.r q.t q.γ q.ξ (b i) j k (red (D i) z) 0 s) U (𝓝 v) := by
    refine converge_interval (M:=2) ?_
    filter_upwards [hh.slice q] with i hi
    apply le_of_tendsto (line_limit hi.1 q.positive (rate_ht q) hi.2 q.r j k _ _ s).abs
    exact Eventually.of_forall fun K => traceLine_le _ _ _ _ hi.1 (rate_ht q) _ _ _ _ _
  choose T hT using ht
  choose L hL using hl
  exact ⟨U,hu.trans hg,hh,C,⟨T,L⟩,fun a v z => (hC a v z).mono_left hu,hT,hL⟩

end HHM.RT
