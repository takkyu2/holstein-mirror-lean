module

public import Mirror.Specification
public import Mirror.MatchSpin
public import Mirror.MatchModel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Ground-state attainment and uniform gaps for all four families of crystals. -/
@[expose] public section
noncomputable section
open Matrix Finset Filter Topology
open scoped Kronecker
open scoped Matrix.Norms.L2Operator

namespace Mirror
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

theorem floor_all {I : Type} [Fintype I] [DecidableEq I] {H : ∀ k, Sq (States I k)}
    {y : ℝ} (h : HHM.Strand.Floor H y) : IsGLB (Energies H (fun _ _ => True)) y := by
  refine ⟨HHM.Strand.FormBound.bound (H:=H) (P:=fun _ _ => True)
    (fun K v _ => h.1 K v),?_⟩
  intro z hz
  apply h.zero.2
  rintro _ ⟨k,u,v,_,hm,he⟩
  exact hz ⟨k,u,v,fun _ => ⟨trivial,trivial⟩,hm,he⟩

theorem gap (sh : HHM.Shape n d m γ ξ) (hw : 0 < ω) (r : ℝ)
    (ht : 0 < t) (hi : t ≤ 10^(-50:ℤ)) : Gap n d m ω r t γ ξ := by
  have hsmall : |t| ≤ 10^(-50:ℤ) := by rwa [abs_of_pos ht]
  obtain ⟨T,y,hm,hn,hu,hσ,hb,hz,hq,ho,hs⟩ := HHM.Strand.G1 sh hw r hsmall
  rw [abs_of_pos ht] at hu
  have hr := HHM.Strand.Cut.attain_crystal sh hw (fun i => hm.2 ⟨i,rfl⟩) hn
    (by linarith only [hσ]) hb.floor
  simp only [Gap,ham_id,row_id,sector_id,spin_id]
  exact ⟨T,y,hm,hn,hu,hσ,attained hr,floor_all hb.floor,hz,hq,ho,hs⟩

end Mirror
