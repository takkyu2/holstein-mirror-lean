module

public import Mirror.Specification
public import Mirror.Arcs
public import Mirror.Reflect
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! All signs on the two halves, including the seam at distance L/2. -/
@[expose] public section
noncomputable section
open Matrix Finset Filter Topology
open scoped Kronecker
open scoped Matrix.Norms.L2Operator

namespace Mirror
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

theorem src_id : @src = @HHM.Arc.src := by
  funext n d m e
  rcases e with ⟨x,p⟩|⟨i,x,a,b⟩ <;> rfl

theorem dst_id : @dst = @HHM.Arc.dst := by
  funext n d m e
  rcases e with ⟨x,p⟩|⟨i,x,a,b⟩ <;> rfl

theorem geometry (n m : ℕ) (γ : ℝ) (hd : 0 < d) (he : Even d) (ht : 0 < t) (hx : 0 < ξ) :
    Geometry n d m t γ ξ := by
  rw [Geometry,src_id,dst_id]
  refine ⟨HHM.Arc.diff,fun _ _ h => HHM.Arc.simple hd h,HHM.flux,
    HHM.scattering_pos t ξ ht hx,?_⟩
  exact fun i o y a b => ⟨fun j => HHM.intra_reflect i o j y t γ a b,
    fun j => HHM.lateral_reflect i o j y t ξ a b, HHM.axial_reflect i o y t ξ a b,
    HHM.first_cut i o y t ξ a b,HHM.second_cut i o y t ξ a b he⟩

end Mirror
