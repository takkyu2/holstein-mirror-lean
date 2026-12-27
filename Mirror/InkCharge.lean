module

public import Mirror.CountLegs
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Restore the signed component in the same heat norm that controls the propagated commutator. -/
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

def mixedFee (m : ℕ) (v A D : ℝ) :=
  2*(m*A)*m + |v| * (m*(m*D)) + |v| * (rowPrice m*3)

theorem fee_pos (m : ℕ) (v : ℝ) (ha : 0 ≤ A) (hd : 0 ≤ D) : 0 ≤ mixedFee m v A D := by
  unfold mixedFee rowPrice; positivity

theorem slip_restore (H Z M B Y : Sq (States I K)) (v p : ℝ) :
    slip H Z M span (-span) 0 B - v • ((p • Y) * evolve H (-span) M) =
    slip H Z M span (-span) (v*p) B + (v*p) • ((B-Y) * evolve H (-span) M) := by
  simp only [slip_eq,Matrix.smul_mul,Matrix.sub_mul,zero_smul,sub_zero,smul_smul,smul_sub]
  abel

theorem Legs.entry (h : Legs H Z M r σ x v A D) (hr : Ready ω r H σ)
    (hs : Sampled ω r P w) (hd : 0 ≤ D)
    (β : ℝ) (i : Fin N) (a : Ink P) :
    Estimate H (2*span) (|ink m ω r w a| * mixedFee m v A D)
      (ink m ω r w a • (slip H Z M span (-span) 0 (wrap H (span/2) (Test.parcel H β w r σ x i a)) -
        v • ((polarity a.1 • desired H σ x ω r w a) * evolve H (-span) M))) := by
  by_cases he : a.2.1 = a.2.2
  · have hh : ink m ω r w a = 0 := by simp [ink,sample,he]
    rw [hh,abs_zero,zero_mul,zero_smul]; exact Estimate.zero ..
  rw [slip_restore]
  have ht := ((hr.parcel_cap hs β x i a he).times (Estimate.insert H h.last)).smul (v*polarity a.1)
  rw [add_zero,abs_mul,Atom.sign_abs,mul_one] at ht
  exact ((h.parcel hs hd β i a he).plus ht).smul _

theorem Legs.window (h : Legs H Z M r σ x v A D) (hr : Ready ω r H σ)
    (hs : Sampled ω r P w) (ha : 0 ≤ A) (hd : 0 ≤ D) :
    Estimate H (2*span) (12*span * mixedFee m v A D)
      (wrap H span (lie Z (centeredPair P ω w r H σ x) - v • (probeY K σ x * M))) := by
  have ht := Estimate.many (d:=univ) fun a _ => h.entry hr hs hd 0 (0:Fin 1) a
  have hb := ht.mono (b:=12*span * mixedFee m v A D) (by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (ink_cap hr.pos hs) (fee_pos m v ha hd))
  have hw : wrap H span (lie Z (centeredPair P ω w r H σ x) - v • (probeY K σ x * M)) =
      slip H Z M span (-span) 0 (bunch P ω w r H 0 σ x (0:Fin 1)) -
      v • (wrap H span (probeY K σ x) * evolve H (-span) M) := by
    rw [recenter,slip_wrap,zero_smul,sub_zero,wrap,wrap,wrap]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
    rw [show heat H span * evolve H (-span) M = M * heat H span by
      rw [evolve,neg_neg,← Matrix.mul_assoc,← Matrix.mul_assoc,← heat_add,add_neg_cancel,
        heat_zero,one_mul]]
  rw [hw,← recovered_Y H σ x hr.pos hs]
  simp only [bunch,map_sum,map_smul,Finset.sum_mul,Finset.smul_sum,← sum_sub_distrib]
  simp only [smul_sub,smul_comm v,Matrix.smul_mul] at hb ⊢
  exact hb

end HHM.RT
