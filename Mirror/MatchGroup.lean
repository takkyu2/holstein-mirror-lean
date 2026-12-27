module

public import Mirror.Specification
public import Mirror.StrongCore
public import Mirror.Unitary
public import Mirror.KernelTrace
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Identity of the finite wave components and the limiting group in the public statement. -/
@[expose] public section
noncomputable section
open Matrix Finset Filter Topology
open scoped Kronecker
open scoped Matrix.Norms.L2Operator
open HHM.Full HHM.Full.Tower
namespace Mirror
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

variable {M : ℕ → Type} [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
  {Ω : Type} [DecidableEq Ω] {T : Tower M Ω} {A H : ∀ k, Sq (M k)}

omit [∀ k, DecidableEq (M k)] in
theorem strong_of {X : Action Ω} (h : T.Realizes A X) :
    Strong (fun k => T.loc k) A X := h.fixed

theorem parts {I : Type} [Fintype I] [DecidableEq I] {D : Sq I} (hd : D.IsSymm) (s : ℝ) :
    (wave D s).map Complex.re = HHM.RT.cosOp hd s ∧
    (wave D s).map Complex.im = HHM.RT.sinOp hd s := by
  change (HHM.RT.wave D s).map Complex.re = _ ∧ (HHM.RT.wave D s).map Complex.im = _
  rw [HHM.RT.split_wave hd]
  constructor <;> ext i j <;> simp

theorem group_law [∀ k, Nonempty (M k)] {C S : ℝ → Action Ω}
    (h : T.Oscillation H C S)
    (c : ℝ) (hc : ∀ k i, (H k * H k) i i ≤ H k i i ^ 2 + c) :
    GroupLaw (fun k => T.loc k) H C S := by
  refine ⟨?_,h.zero,h.add,h.norm,h.continuous,?_⟩
  · intro s
    simp only [(parts (h.domain.1 _) s).1,(parts (h.domain.1 _) s).2]
    exact ⟨strong_of (h.cos _),strong_of (h.sin _)⟩
  intro k D
  obtain ⟨v,hv⟩ := h.domain.core c hc D
  exact ⟨v,hv,h.der hv⟩

end Mirror
