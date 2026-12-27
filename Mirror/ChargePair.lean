module

public import Mirror.InkCharge
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A signed lower signal tested in the Gibbs state. Cancellations and norm bounds are taken before either free half-window is removed. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open Plaquette.Local HHM.Word HHM.Test
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I X : Type} [Fintype I] [DecidableEq I] {m K N P : ℕ}
    {ω r w β : ℝ} {H Z M : Sq (States I K)} {σ : X → Fin m → I} {x : X}

variable {v A D : ℝ}

theorem wrap_mean {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {H Y : Sq J} (h : H.IsSymm) (hb : 2*span ≤ β)
    (hy : Estimate H (2*span) A (wrap H span Y)) :
    |state H β Y| ≤ A := by
  have hh := (Estimate.free H (sub_nonneg.mpr hb)).times hy
  rw [sub_add_cancel,one_mul] at hh
  have ht := hh.trace_ratio h
  rw [wrap,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm _ (heat H span),
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← heat_add,← heat_add,
    show span+(β-2*span)+span = β by ring] at ht
  exact ht

theorem mixed_fee_cap (hu : m ≤ 32) (ha : 0 ≤ A) (hd : 0 ≤ D) (v : ℝ) :
    12*span * mixedFee m v A D ≤ 10^10 * (A+|v| * D) + 10^(-12:ℤ) * |v| := by
  have hm : (m:ℝ) ≤ 32 := by exact_mod_cast hu
  have hh : mixedFee m v A D ≤ 2*(32*A)*32 + |v| * (32*(32*D)) +
      |v| * (32*(32*10^(-28:ℤ))*3) := by unfold mixedFee rowPrice; gcongr
  apply (mul_le_mul_of_nonneg_left hh (by norm_num [span] : (0:ℝ) ≤ 12*span)).trans
  norm_num [span]
  linarith only [ha,mul_nonneg (abs_nonneg v) hd,abs_nonneg v]

theorem Legs.average (h : Legs H Z M r σ x v A D) (hr : Ready ω r H σ)
    (hs : Sampled ω r P w) (hH : H.IsSymm) (hb : 2*span ≤ β) (ha : 0 ≤ A) (hd : 0 ≤ D) :
    |state H β (lie Z (centeredPair P ω w r H σ x)) - v * state H β (probeY K σ x * M)| ≤
      10^10 * (A+|v| * D) + 10^(-12:ℤ) * |v| := by
  rw [← smul_eq_mul,← map_smul,← map_sub]
  exact (wrap_mean hH hb (h.window hr hs ha hd)).trans (mixed_fee_cap hr.cap ha hd v)

end HHM.RT
