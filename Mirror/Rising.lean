module

public import Mirror.Hilbert
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A Hilbert-space convergence test from pairwise overlaps. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
namespace HHM.Full

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {u : ℕ → E}

def Rising (u : ℕ → E) : Prop :=
  ∀ ⦃n m⦄, n ≤ m → ‖u n‖^2 ≤ inner ℝ (u n) (u m)

omit [CompleteSpace E] in
theorem Rising.distance (h : Rising u) {n m : ℕ} (hn : n ≤ m) :
    dist (u n) (u m)^2 ≤ ‖u m‖^2 - ‖u n‖^2 := by
  rw [dist_eq_norm, norm_sub_sq_real]
  linarith only [h hn]

omit [CompleteSpace E] in
theorem Rising.mono (h : Rising u) : Monotone (fun n => ‖u n‖^2) := by
  intro n m hn
  exact sub_nonneg.mp ((sq_nonneg _).trans (h.distance hn))

theorem Rising.converges (h : Rising u) {B : ℝ} (hb : ∀ n, ‖u n‖^2 ≤ B) :
    ∃ v, Tendsto u atTop (𝓝 v) := by
  let d (n : ℕ) := ‖u n‖^2
  have he : BddAbove (Set.range d) := ⟨B,by rintro _ ⟨i,rfl⟩; exact hb i⟩
  have hv : Tendsto d atTop (𝓝 (⨆ i, d i)) := tendsto_atTop_ciSup h.mono he
  have hh : Tendsto (fun n => Real.sqrt ((⨆ i, d i) - d n)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=⨆ i, d i)).sub hv).sqrt
  have hf (i j n : ℕ) (hn : n ≤ i) (hi : i ≤ j) :
      dist (u i) (u j) ≤ Real.sqrt ((⨆ k, d k) - d n) := by
    apply Real.le_sqrt_of_sq_le
    exact (h.distance hi).trans (sub_le_sub (le_ciSup he j) (h.mono hn))
  apply cauchySeq_tendsto_of_complete
  refine cauchySeq_of_le_tendsto_0 _ ?_ hh
  intro i j n hi hj
  rcases le_total i j with h'|h'
  · exact hf i j n hi h'
  rw [dist_comm]
  exact hf j i n hj h'

end
end HHM.Full
