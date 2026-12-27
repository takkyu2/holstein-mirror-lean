module

public import Mirror.Specification
public import Mirror.MatchModel
public import Mirror.Thermal
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! After removing the cutoff, identify the free-energy curves before taking derivatives. First cubic theorem in isolation. -/
@[expose] public section
noncomputable section
open Matrix Finset Filter Topology
open scoped Kronecker
open scoped Matrix.Norms.L2Operator

namespace Mirror
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

variable {c : ℝ}

theorem part_eq (h : HHM.Shape n d m γ ξ) (hw : 0 < ω) (r t : ℝ) (hb : 0 < β) (A : Field n d) :
    part m ω r t γ ξ β A = HHM.Full.Z m ω r t γ ξ β A := by
  simp only [part,peierls_id]
  exact (HHM.Full.Z_limit h hw r t hb A).limUnder_eq

theorem free_eq (h : HHM.Shape n d m γ ξ) (hw : 0 < ω) (r t : ℝ) (hb : 0 < β) (A : Field n d) :
    free m ω r t γ ξ β A = HHM.Full.free β (HHM.Full.line m ω r t γ ξ β A) := by
  funext s
  rw [free,part_eq h hw r t hb]
  rfl

theorem match_warm (h : HHM.Full.Superconducts m ω r γ c)
    (row : HHM.Cells.Row 3 m γ (HHM.ratio ω r)) (hw : 0 < ω) : Warm m ω r γ c := by
  intro ξ t hx hx' ht ht' β hb
  rw [J,transfer_id] at hb
  have hβ := HHM.Full.positive_temp hw ht hb
  refine ⟨hβ,?_⟩
  intro d hd he
  have sh : HHM.Shape 3 d m γ ξ := ⟨le_rfl,by omega,
    lt_of_lt_of_le (by decide : 0 < 3) row.params.2.2.2.1,
    row.params.2.2.2.2.1,row.params.2.1,
    by rw [abs_of_pos hx]; exact hx'.trans (by norm_num)⟩
  constructor
  · refine ⟨_,h.1 d hd he ξ t β hx hx' ht ht' hb,?_⟩
    simp only [cutDensity,ham_id,mean_id]
    exact HHM.Full.density_limit sh hw r t hβ
  intro hl i
  obtain ⟨hp,hf⟩ := h.2 d hd he ξ t β hx hx' ht ht' hb hl i
  constructor
  · rw [winding,free_eq sh hw r t hβ,J,transfer_id]
    exact hp
  intro f hflat
  rw [winding,free_eq sh hw r t hβ,free_eq sh hw r t hβ]
  exact hf f hflat

theorem warm_three : Warm 3 1024 (1/32) (31/10) 0.0038 :=
  match_warm HHM.Full.H2 (.three HHM.fast_oscillator.2.2.2.le) (by norm_num)

theorem warm_unit : Warm 32 1 1 6 0.00003 :=
  match_warm HHM.Full.H2_unit (.bigCube HHM.unit_oscillator.2.2.2.2.le) one_pos

end Mirror
