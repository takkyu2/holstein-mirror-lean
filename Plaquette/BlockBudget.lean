module

public import Plaquette.LabelBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! A time-ordered trace costs the product of the individual label integrals. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open Plaquette.Lattice Plaquette.Lattice.Time
open NormedSpace Filter Topology


variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Fintype ι]

variable {α : Type} [Nonempty κ]


variable {H : Sq κ} {p q : ι → ℝ} {t w : ℝ} {Y : Table κ ι}

theorem Envelope.block (h : Envelope H t p Y) (hp : ∀ i, 0 ≤ p i) (o : ι → ℕ)
    {F : ι → Sq κ} (hf : ∀ i, Estimate H 0 (q i) (F i)) (hw : 0 ≤ w) :
    Envelope H (w+t) (fun i => p i+q i) (integrate (driving ((-w) • H) o F) Y) := by
  intro s
  refine Estimate.closed (c := fun _ => (∏ i ∈ s, (p i+q i))) ?_ tendsto_const_nhds
    ((snap_limit _ _ _ _).apply_nhds s)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have ht := h.nsteps hp o hf hw (show 0 ≤ dt n by unfold dt; positivity) n s
  simpa only [dt,← mul_assoc,mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),one_mul] using ht

omit [Fintype ι] in
theorem origin_bound (H : Sq κ) :
    Envelope H 0 (fun _ : ι => 0) (origin κ ι) := by
  intro s
  rw [origin]
  by_cases he : s = ∅
  · rw [ite_eq_left he,he,prod_empty,← heat_zero H]
    exact Estimate.free H le_rfl
  · rw [ite_eq_right he]
    exact (Estimate.zero H _).mono (prod_nonneg fun _ _ => le_rfl)


end Surface
end Plaquette
