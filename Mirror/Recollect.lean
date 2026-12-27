module

public import Mirror.SpatialTrace
public import Mirror.CenteredPair
public import Mirror.RowSum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Put the local replacement outside the sum over spatial scales. The mixed form is tested on two different real vectors. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Mirror Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open Filter Topology
namespace HHM.Test
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Word Walk
variable {d K N P m : ℕ} {ω δ r β : ℝ} {H : Sq (States (Site 2 d m) K)}
    {V : Board d → Sq (States (Site 2 d m) K)}

theorem residue_smooth (d N : ℕ) : Smoothing (residue d N) := by
  have hs : (residue d N)ᵀ = residue d N := by
    simp only [residue,cloud,transpose_sum,transpose_smul,transpose_pow,P_tr]
  refine ⟨fun _ _ => residue_nn ..,fun _ => residue_sum ..,fun y => ?_⟩
  rw [← hs]
  simp only [Matrix.transpose_apply,residue_sum]

theorem aggregate {I : Type} [Fintype I] [DecidableEq I]
    (H : Sq I) (B A : Board d → Sq I) (β s : ℝ) (N : ℕ) :
    (avg fun z => Time.pair H β s (mix B (fast d N z)) (mix A (slow d N z))) =
    (avg fun x => Time.pair H β s (B x) (A x)) -
      spreadCorr (residue d N) (fun x y => Time.pair H β s (B x) (A y)) := by
  have hh (z : Board d) :
      Time.pair H β s (mix B (fast d N z)) (mix A (slow d N z)) =
        ∑ x, ∑ y, (fast d N z x * slow d N z y) * Time.pair H β s (B x) (A y) := by
    rw [mix_time]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm ..
  simp only [hh,avg,spreadCorr,Cells.collapse,fast_tr,residue_eq,Matrix.sub_apply,sub_mul,
    sum_sub_distrib,Matrix.one_apply,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,
    smul_sub]

theorem recollect (hr : Ready ω r H site) (hs : Sampled ω r P δ) (ha : Adjusted K site V)
    (hH : H.IsSymm) (hb : 20000000 ≤ β) (N : ℕ) :
    let B := centeredPair P ω δ r H site
    moment (state H β) V -
      spreadCorr (residue d N) (fun x y => state H β (V x * V y)) ≤
    (avg fun z => Time.pair H β 131072 (mix B (fast d N z)) (mix V (slow d N z))) +
        131072 * debit (state H β) H V + 10^(-11:ℤ) := by
  intro B
  have he := pad_law hr hs ha hH (β:=β) (s:=131072)
    (by norm_num [span]) (by norm_num [span]; linarith)
  have hh (x : Board d) : state H β (V x * V x) ≤
      Time.pair H β 131072 (B x) (V x) +
        65536 * state H β (double H (V x)) + 10^(-13:ℤ) := by
    unfold B
    linarith only [loss hH (ha.sym x) β 131072,(abs_le.mp (he x x)).1]
  have hz := avg_mono hh
  rw [avg_add,avg_add,avg_const,avg_mul,← moment,← debit] at hz
  have ho := (residue_smooth d N).lower
    (q:=fun x y => Time.pair H β 131072 (B x) (V y))
    (p:=fun x y => Time.pair H β 131072 (V x) (V y)) (ε:=10^(-13:ℤ))
    (fun x y => sub_le_iff_le_add'.mp (abs_le.mp (he x y)).2)
  have ht := (residue_smooth d N).loss hH ha.sym
    (show (0:ℝ) ≤ 131072 by norm_num) (by linarith : 131072 ≤ β)
  rw [aggregate]
  norm_num at hz ho ht ⊢
  linarith only [hz,ho,ht]

end HHM.Test
