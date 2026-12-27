module

public import Plaquette.WindSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! The single-slot transform is the transfer gate for the crossing terms. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


variable {d : ℕ} {W P E : Type} [Fintype W] [DecidableEq W]
  [Fintype P] [Fintype E] {α : Type}
set_option synthInstance.maxSize 4096


namespace Phase


variable {κ : Type}

theorem wave_scale (A : Sq κ) (k r : ℝ) :
    wave (r • A) k = (r*r) • wave A k := by
  funext x
  rw [Pi.smul_apply,wave,wave,smul_kronecker,kronecker_smul,smul_smul,liftR_smul,smul_comm]

end Phase
end Surface
end Plaquette
