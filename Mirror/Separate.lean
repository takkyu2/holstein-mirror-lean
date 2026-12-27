module

public import Mirror.Tally
public import Mirror.Pins
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Kernel pairs at a given face can share an electron label. The
adjoints commute across faces because neither slot can coincide. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Surface Plaquette.Surface.Phase
open scoped Kronecker
namespace HHM.Wind
set_option synthInstance.maxSize 8192

variable {J B C T : Type} [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J]
    [Fintype B] [DecidableEq B]
variable {l : List T} {f : J → Bool → Signal C T} {d : ℝ} {p q : J → B}
    {n : ℕ} (h : MatrixSignals l f p q d) (hn : 0 < n)

include h hn
omit [DecidableEq J] in
theorem fee (w : J → ℝ) :
    Fee (takePairs l n f w) (∑ i, w i^2*d^2) := by
  intro x
  rw [Phase.cost_transpose]
  exact (h.algebra hn).upper w x

def Apart (p q : J → B) (v w : J → ℝ) : Prop :=
  ∀ i j, v i ≠ 0 → w j ≠ 0 → p i ≠ p j ∧ q i ≠ q j

omit [Fintype B] in
theorem separated {w v : J → ℝ} (hw : Apart p q w v) :
    Commute (takePairs l n f w) (takePairs l n f v)ᵀ := by
  unfold takePairs Phase.assemble
  rw [transpose_sum]
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
  rw [transpose_smul]
  by_cases hi : w i = 0
  · rw [hi,zero_smul]; exact Commute.zero_left _
  by_cases hj : v j = 0
  · rw [hj,zero_smul]; exact Commute.zero_right _
  obtain ⟨hl,hr⟩ := hw i j hi hj
  have hh := (h.algebra hn).contribution i j
  have hij : i ≠ j := fun he => hl (congrArg p he)
  simp only [hit,ite_eq_right hij,ite_eq_right hl,ite_eq_right hr,zero_smul,sub_zero] at hh
  exact Commute.smul_right (Commute.smul_left (sub_eq_zero.mp hh) _) _

theorem charges {w v : J → ℝ} {u : ℝ} (hw : Apart p q v w)
    (h₁ : ∑ i, w i^2*d^2 ≤ 0.000011*u^2) (h₂ : ∑ i, v i^2*d^2 ≤ 0.000011*u^2) :
    Charges (takePairs l n f w) (takePairs l n f v) u := by
  refine ⟨(fee h hn w).relax h₁,(fee h hn v).relax h₂,?_,separated h hn hw⟩
  rw [show takePairs l n f w - takePairs l n f v = takePairs l n f (w-v)
    from assemble_sub _ _ _]
  apply (fee h hn _).relax
  have hp (i : J) : (w-v) i ^ 2 * d^2 = w i ^ 2 * d^2 + v i ^ 2 * d^2 := by
    rw [Pi.sub_apply]
    by_cases hi : v i = 0
    · rw [hi]; ring
    have hh : w i = 0 := Classical.byContradiction fun e => (hw i i hi e).1 rfl
    rw [hh]; ring
  simp only [hp,sum_add_distrib]
  linarith only [h₁,h₂]

end HHM.Wind
