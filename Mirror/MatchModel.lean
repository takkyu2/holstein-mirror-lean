module

public import Mirror.Specification
public import Mirror.MatchAtoms
public import Mirror.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Identify the CAR matrices and each displacement before assembling the Hamiltonian. -/
@[expose] public section
noncomputable section
open Matrix Finset Filter Topology
open scoped Kronecker
open scoped Matrix.Norms.L2Operator

namespace Mirror
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

theorem undress_id : undress = HHM.undress := by
  funext r j k
  simp only [undress,HHM.undress,shift_id]

theorem pair_id : @pair = @HHM.pair := by
  funext I hI hF K r x
  unfold pair HHM.pair bareShift HHM.bareShift
  simp only [undress_id]
  rfl

theorem creation_id : @createW = @HHM.createW := by
  funext I hI hF K r x q
  simp only [createW,HHM.createW,displacement,HHM.displacement,shift_id]
  rfl

theorem move_id : @move = @HHM.move := by
  funext I hI hF K r x y
  simp only [move,HHM.move,creation_id]

theorem bond_id : @bond = @HHM.bond := by
  funext I hI hF K r x y
  rw [bond,HHM.bond,move_id]

theorem local_id : @localSum = @HHM.localSum := by
  funext n d m K ω r t γ x
  simp only [localSum,HHM.localSum,bond_id]
  rfl

theorem directed_id : @directed = @HHM.directed := by
  funext n d m K r t ξ j x
  simp only [directed,HHM.directed,move_id]
  rfl

theorem links_id : @links = @HHM.links := by
  funext n d m K r t ξ i x
  simp only [links,HHM.links,bond_id]
  rfl

theorem ham_id : ham = HHM.ham := by
  funext n d m K ω r t γ ξ
  simp only [ham,HHM.ham,local_id,links_id]

theorem peierls_id : @peierls = @HHM.peierls := by
  funext n d m K ω r t γ ξ A
  simp only [peierls,HHM.peierls,local_id,directed_id]
  rfl

theorem mean_id : meanPair = HHM.meanPair := by
  funext n d m K r
  simp only [meanPair,HHM.meanPair,cellPair,HHM.cellPair,pair_id]

end Mirror
