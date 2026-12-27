module

public import Mirror.Generator
public import Mirror.StateBound
public import Mirror.FockTheory
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Recovery of the specified Hamiltonian, including its signed hops,
from the derivative of the limiting semigroup. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
namespace HHM.Full

open Tower Plaquette.Crystal
set_option synthInstance.maxSize 8192
variable {I : Type} [Fintype I] [DecidableEq I]
  {n d m : ℕ} {γ ξ ω r t β : ℝ}


theorem generator (sh : Shape n d m γ ξ) (hw : 0 < ω) (r t : ℝ) (x y : Basis (Site n d m)) :
    Tendsto (fun s => (boltz n d m ω r t γ ξ s (x,y) - (if x = y then 1 else 0)) / s)
      (𝓝[>] 0) (𝓝 (-(tower n d m).entry (sections n d m ω r t γ ξ) x y)) := by
  apply (domain sh hw r t).generator ((|t| * ((Fintype.card (Arc n d m) : ℝ)*16))^2)
  intro k i
  simpa only [sections,Arc.identity] using per_state (Arc.net sh) ω r t i

end HHM.Full
