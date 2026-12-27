module

public import Mirror.MixedClock
public import Mirror.Resolution
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Passing from the time dipole to an equal-time dipole. We only need the double commutator of the spatially averaged measuring field. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Mirror Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open Filter Topology
namespace HHM.Test
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Word Time.Band
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {H A B V : Sq I} {β t p L ε : ℝ}

omit [Nonempty I] in
theorem quad_pair (h : H.IsSymm) (ha : Aᵀ = A) (hb : Bᵀ = B) (β t l : ℝ) :
    Time.pair H β t (B-l • A) (B-l • A) =
      Time.pair H β t B B - 2*l*Time.pair H β t B A + l^2*Time.pair H β t A A := by
  have hh := pair_flip h ha hb β t
  simp only [Time.pair,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    trace_sub,trace_smul,smul_eq_mul,div_eq_mul_inv] at hh ⊢
  linarith only [congrArg (l*·) hh]

theorem mixed_loss (h : H.IsSymm) (ha : Aᵀ = A) (hb : Bᵀ = B)
    (ht : 0 ≤ t) (hu : t ≤ β) (hn : ‖B‖ ≤ 2) (l : ℝ) :
    2*l * (state H β (B*A) - Time.pair H β t B A) ≤ 4 + l^2*(t/2)*state H β (double H A) := by
  have hv := time_upper h ht hu (show (B-l • A)ᵀ = B-l • A by
    rw [transpose_sub,transpose_smul,ha,hb])
  rw [← pair_zero,quad_pair h ha hb,quad_pair h ha hb,pair_zero,pair_zero,pair_zero] at hv
  have hh := (abs_le.mp (((law h β).bound (B*B)).trans (product_le hn hn))).2
  linarith only [hv,hh,time_lower h hb β t,
    mul_le_mul_of_nonneg_left (loss h ha β t) (sq_nonneg l)]

theorem cheap_dipole (h : H.IsSymm) (ha : Aᵀ = A) (hn : ‖A‖ ≤ 1)
    (hb : 20000000 ≤ β) (hp : Priced H β V p) (he : 0 < ε)
    (hc : 2*p ≤ β*ε^2) (hl : 0 < L) (hl' : |p|+10 ≤ L*ε)
    (hd : L^2*65536*state H β (double H A) ≤ 1) :
    |Time.pair H β 131072 V A| ≤ 2*ε := by
  have hβ : 0 < β := by linarith only [hb]
  have hx := hp.mix_mid h ha hβ.le hn
  rw [one_pow,mul_one] at hx
  have hm : |Time.pair H β (β/2) V A| ≤ ε :=
    le_of_sq_le_sq (by rw [sq_abs]; exact le_of_mul_le_mul_left (hx.trans hc) hβ) he.le
  have hv := hp.quantum h ha L
  have hu := hp.quantum h ha (-L)
  rw [fluctuating] at hv hu
  have hg := le_abs_self p
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_left _ hl <;>
    linarith only [hv,hu,hg,hl',hd,mul_le_mul_of_nonneg_left (abs_le.mp hm).1 hl.le,
      mul_le_mul_of_nonneg_left (abs_le.mp hm).2 hl.le,mul_pos hl he]

theorem equal_dipole (h : H.IsSymm) (ha : Aᵀ = A) (hn : ‖A‖ ≤ 1)
    (hb : 20000000 ≤ β) (hp : Priced H β V p) (he : 0 < ε)
    (hc : 2*p ≤ β*ε^2) (hl : 0 < L) (hl' : |p|+10 ≤ L*ε)
    (hd : L^2*65536*state H β (double H A) ≤ 1)
    (hu : Bᵀ = B) (hn' : ‖B‖ ≤ 2)
    (hv : Estimate H (2*span) (ε+ε) (wrap H span V-wrap H span B)) :
    |state H β (B*A)| ≤ 5*ε := by
  have ho := cheap_dipole h ha hn hb hp he hc hl hl' hd
  have hr := hold_cost (β:=β) h (by norm_num [span] : 2*span ≤ 131072)
    (by rw [span]; linarith only [hb]) hv (wrap_cost H hn)
  rw [show holding H β 131072 (wrap H span V-wrap H span B) (wrap H span A) =
      Time.pair H β 131072 V A - Time.pair H β 131072 B A by
    rw [← center,← center H β 131072 B,holding,holding,holding,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,trace_sub,sub_div]] at hr
  have hx (l : ℝ) := mixed_loss h ha hu (by norm_num : (0:ℝ) ≤ 131072)
    (by linarith only [hb]) hn' l
  have hh : |state H β (B*A)-Time.pair H β 131072 B A| ≤ ε := by
    apply abs_le.mpr
    constructor <;> apply le_of_mul_le_mul_left _ hl <;>
      linarith only [hx L,hx (-L),abs_nonneg p,hl',hd]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp ho).1,(abs_le.mp ho).2,(abs_le.mp hr).1,(abs_le.mp hr).2,
    (abs_le.mp hh).1,(abs_le.mp hh).2]

end HHM.Test
