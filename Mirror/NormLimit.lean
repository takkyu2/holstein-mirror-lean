module

public import Mirror.OverlapStep
public import Mirror.AlongBox
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Normalized translated overlaps converge pointwise to a rank-one projection on the distinguished spatial axis. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open Plaquette.Crystal HHM.Ground
namespace HHM.RT.Rod
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d R W : ℕ}

variable {F : Filter Box} {m : ℕ} {q : Params n m} {C : Data n m}

def lagged (j i k : Fin n) (z : Point n) (s : Run) :=
  normalized j i k s.2.d s.1 (width s.1) (red s.2.d z)

theorem small_run {f : Run → ℝ} (h : ∀ᶠ s in sequence F, |f s| ≤ 2/(s.1:ℝ)) :
    Tendsto f (sequence F) (𝓝 0) :=
  (tendsto_zero_iff_abs_tendsto_zero _).mpr (squeeze_zero'
    (Eventually.of_forall fun _ => abs_nonneg _) h (distance F))

theorem diff_run (h : Limit q F C) (j i : Fin n) (z : Point n) :
    Tendsto (fun s => lagged j j j (z+unit i) s - lagged j j j z s) (sequence F) (𝓝 0) := by
  apply small_run
  filter_upwards [good h] with s hs
  rw [lagged,lagged,map_add]
  exact hs.normalized_step j i _

theorem same_run (h : Limit q F C) (j : Fin n) (z : Point n) :
    Tendsto (lagged j j j z) (sequence F) (𝓝 1) := by
  refine grid_induct (fun y => Tendsto (lagged j j j y) (sequence F) (𝓝 1)) ?_ ?_ ?_ z
  · apply tendsto_const_nhds.congr'
    filter_upwards [good h] with s hs
    rw [lagged,map_zero,normalized,overlap_zero,(longitudinal j hs.line hs.fits).2]
    exact (div_self (hs.norm_pos n).ne').symm
  · intro y i ih
    simpa only [sub_add_cancel,zero_add] using (diff_run h j i y).add ih
  intro y i ih
  simpa only [sub_add_cancel,sub_sub_cancel,sub_zero] using ih.sub (diff_run h j i (y-unit i))

def hit (j i k : Fin n) : ℝ := if i = j ∧ k = j then 1 else 0

theorem lagged_limit (h : Limit q F C) (j i k : Fin n) (z : Point n) :
    Tendsto (lagged j i k z) (sequence F) (𝓝 (hit j i k)) := by
  rw [hit]
  split
  · next he => rw [he.1,he.2]; exact same_run h j z
  · next he =>
    rw [not_and_or] at he
    apply small_run
    filter_upwards [good h] with s hs
    exact hs.norm_other he (red s.2.d z)

theorem squared_limit (h : Limit q F C) (j i : Fin n) :
    Tendsto (fun s : Run => squareSum (grad (test j s) i) / scale n s.1 (width s.1))
      (sequence F) (𝓝 (hit j i i)) := by
  apply (lagged_limit h j i i 0).congr'
  exact Eventually.of_forall fun s => by rw [lagged,normalized,map_zero,overlap_zero]; rfl

end HHM.RT.Rod
