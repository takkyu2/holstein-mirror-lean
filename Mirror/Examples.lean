module

public import Mirror.Specification
public import Mirror.MatchFull
public import Mirror.MatchGap
public import Mirror.MatchStatic
public import Mirror.CurrentUnits
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The four fixed lattices. All couplings are specified before taking any thermodynamic or frequency limit. -/
@[expose] public section
noncomputable section
open Matrix Finset Filter Topology
open scoped Kronecker
open scoped Matrix.Norms.L2Operator

namespace Mirror
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

theorem crystal (hn : 0 < n) (row : HHM.Cells.Row n m γ (HHM.ratio ω r)) (hw : 1 ≤ ω)
    (hr : r^2 * ω = 1) (hc : 1/20 ≤ HHM.transfer ω r) (hl : 1 ≤ HHM.ratio ω r) :
    Crystal n m ω r γ := by
  intro ξ t hx hu ht hi
  let q : HHM.Ground.Params n m := ⟨ω,r,t,γ,ξ,row,hw,hr,hc,hl,ht,hi,hx,hu⟩
  refine ⟨?_,cold q,?_⟩
  · rw [J,transfer_id]
    exact q.Jpos
  intro d hd he
  have hp : 0 < d := by omega
  have hi' : |t| ≤ 10^(-50:ℤ) := by rwa [abs_of_pos ht]
  exact ⟨geometry n m γ hp he ht hx, gibbs (q.shape hp) q.positive r t hn,
    normalization n d m r t ξ, dynamics (q.shape hp) q.positive hi' r,
    full_law (q.shape hp) q.positive hi' r hn,
    gap (q.shape hp) q.positive r ht hi⟩

theorem three : Crystal 3 3 1024 (1/32) (31/10) := by
  obtain ⟨hc,_,hl,hu⟩ := HHM.fast_oscillator
  exact crystal (by decide) (.three hu.le) (by norm_num) (by norm_num) (by linarith) hl.le

theorem four : Crystal 2 4 1024 (1/32) 4 := by
  obtain ⟨hc,_,hl,hu⟩ := HHM.fast_oscillator
  exact crystal (by decide) (.four hu.le) (by norm_num) (by norm_num) (by linarith) hl.le

theorem unit_crystal (hn : 0 < n) (h : HHM.Cells.Row n 32 γ (HHM.ratio 1 1)) :
    Crystal n 32 1 1 γ := by
  have hc := HHM.unit_oscillator.2.2.2.1
  have hl := HHM.ratio_gt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) ≠ 0)
  exact crystal hn h le_rfl (by norm_num) (by linarith only [hc]) hl.le

theorem unit_cube : Crystal 3 32 1 1 6 :=
  unit_crystal (by decide) (.bigCube HHM.unit_oscillator.2.2.2.2.le)

theorem unit_square : Crystal 2 32 1 1 4 :=
  unit_crystal (by decide) (.bigPlane HHM.unit_oscillator.2.2.2.2.le)

end Mirror
