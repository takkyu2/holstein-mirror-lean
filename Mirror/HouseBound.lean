module

public import Mirror.ColumnLimit
public import Mirror.Floors
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A uniform tail bound at every finite rank passes to the selected column. Its norm tends to one. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open scoped Kronecker
open Filter Topology HHM.Full Plaquette.Lattice.Time
namespace HHM.Strand.Cut
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {G : Net I E} {ω r t y : ℝ}
    {a : ℕ → ℝ} {v : ∀ k, States I k → ℝ} {U : Filter ℕ} [U.NeBot]

theorem at_block {k : ℕ} (hw : 0 < ω) (ha : ∀ l, Lowest (G.full l ω r t) (a l) (v l))
    (hu : U ≤ atTop) (hy : Tendsto a U (𝓝 y)) {x : States I k → ℝ}
    (hx : Tendsto (projected (fockTower I) v k) U (𝓝 x)) :
    x ⬝ᵥ x ≤ 1 ∧ ((k:ℝ)+1)*ω*(1-x ⬝ᵥ x) ≤ y + kineticCost E t ∧
    discrepancy (G.full k ω r t) x y ≤ (kineticCost E t)^2 * (1-x ⬝ᵥ x) := by
  have hp := (eventually_ge_atTop k).filter_mono hu
  have hm := mass_limit hx
  have hn := tendsto_const_nhds (x:=(1:ℝ)) |>.sub hm
  refine ⟨le_of_tendsto hm ?_,le_of_tendsto_of_tendsto (hn.const_mul _) (hy.add_const _) ?_,
    le_of_tendsto_of_tendsto (error_limit hx _ hy) (hn.const_mul _) ?_⟩
  · filter_upwards [hp] with l hl
    rw [projected_eq _ _ hl]
    exact (norm_restrict _ _).trans_eq (ha l).unit
  · filter_upwards [hp] with l hl
    rw [projected_eq _ _ hl]
    exact lost (ha l) hw.le hl
  filter_upwards [hp] with l hl
  rw [projected_eq _ _ hl]
  exact residual _ (graph ω r t G hl) (B₀:=Net.base l ω I) (fun _ _ h => base_off h ω)
    (kinetic_bound G l ω r t) (ha l).eigen (ha l).unit

theorem to_one {D : ℝ} {m : ℕ → ℝ} (hw : 0 < ω) (hm : ∀ k, m k ≤ 1)
    (h : ∀ k : ℕ, ((k:ℝ)+1)*ω*(1-m k) ≤ D) : Tendsto m atTop (𝓝 1) := by
  have ht : Tendsto (fun k : ℕ => ((k:ℝ)+1)*ω) atTop atTop :=
    (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop).atTop_mul_const hw
  have hv : Tendsto (fun k => 1-m k) atTop (𝓝 0) :=
    squeeze_zero (fun k => sub_nonneg.mpr (hm k))
      (fun k => (le_div_iff₀ (by positivity : 0 < ((k:ℝ)+1)*ω)).mpr
        ((mul_comm ..).le.trans (h k))) (tendsto_const_nhds.div_atTop ht)
  simpa only [sub_sub_cancel,sub_zero] using hv.const_sub 1

end HHM.Strand.Cut
