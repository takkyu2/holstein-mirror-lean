module

public import Mirror.Specification
public import Mirror.MatchFace
public import Mirror.Attain
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The external conventions use N↑−N↓ on all particles, both physical spin ladders and the actual row sums. -/
@[expose] public section
noncomputable section
open Matrix Finset Filter Topology
open scoped Kronecker
open scoped Matrix.Norms.L2Operator

namespace Mirror
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem mag_id (v : States I K) : magnetization v = HHM.Strand.singleSpin v := by
  let p := fun z : Spin I => (z.1,!z.2) ∉ v.1
  have hz : ∑ z ∈ v.1.filter (fun z => ¬p z), HHM.Strand.polarity z = 0 := by
    refine sum_involution (fun z _ => (z.1,!z.2)) ?_ ?_ ?_ ?_
    · rintro ⟨i,b⟩ _
      cases b <;> simp [HHM.Strand.polarity]
    · rintro ⟨i,b⟩ _ _
      cases b <;> simp
    · rintro ⟨i,b⟩ h
      simp only [mem_filter,p,not_not,Bool.not_not] at h ⊢
      exact h.symm
    · rintro ⟨i,b⟩ _
      simp
  have hh := sum_filter_add_sum_filter_not v.1 p HHM.Strand.polarity
  rw [hz,add_zero] at hh
  exact hh.symm

theorem sector_id (I : Type) [Fintype I] [DecidableEq I] (q : ℝ) :
    Sector I q = HHM.Strand.Supported I q := by
  funext K v
  simp only [Sector,HHM.Strand.Supported,mag_id]

theorem ladder_id : @ladder = @HHM.Strand.ladder := by
  funext I hD hF K b
  simp only [HHM.Strand.ladder,HHM.Strand.turn_hop]
  rfl

theorem singlet_id : @Singlet = @HHM.Strand.Singlet := by
  funext I hF hD K v
  simp only [Singlet,HHM.Strand.Singlet,ladder_id]

theorem spin_id : @SpinSpace = @HHM.Strand.SpinSpace := by
  funext I hF hD K v
  simp only [SpinSpace,HHM.Strand.SpinSpace,HHM.Strand.IntegerSpin,singlet_id]

theorem strength_id : @strength = @HHM.Arc.strength := by
  funext n d m γ ξ e
  rcases e with ⟨x,p⟩|⟨i,x,a,b⟩ <;> rfl

theorem row_id : @rowSum = @HHM.Strand.loadAt := by
  funext n d m γ ξ t i
  simp only [rowSum,src_id,dst_id,strength_id,HHM.Strand.loadAt]

theorem attained {H : ∀ k, Sq (States I k)} {y : ℝ} (h : HHM.Strand.Cut.Realized H y) :
    Attained H y := by
  simp only [Attained,singlet_id]
  exact h

end Mirror
