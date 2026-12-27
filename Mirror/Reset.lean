module

public import Mirror.Probe
public import Mirror.Smear
import Mathlib.Tactic.Positivity

/-! Window replacement and finite-section two-point comparison.
No translation invariance of the test functions is used. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Local Plaquette.Lattice Plaquette.Lattice.Time
open scoped Matrix.Norms.L2Operator
namespace HHM.Test
open Word
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
variable {I X : Type} [Fintype I] [DecidableEq I] {m K N P : ℕ}
    {ω r δ : ℝ} {H : Sq (States I K)} {σ : X → Fin m → I} {x : X}

structure Ready (ω r : ℝ) (H : Sq (States I K)) (σ : X → Fin m → I) : Prop where
  phonon : 1 ≤ ω
  unit : r^2 * ω = 1
  large : Atom.Accurate K ω r
  cut : ∀ x, Atom.Sliceable ω x H
  inj : ∀ x, Function.Injective (σ x)
  pos : 0 < m
  cap : m ≤ 32

def rowPrice (m : ℕ) := (m:ℝ)*(m*10^(-28:ℤ))

namespace Ready
variable (hr : Ready ω r H σ) (hs : Sampled ω r P δ)
include hr hs

theorem parcel_cap (β : ℝ) (x : X) (i : Fin N) (a : Ink P) (hne : a.2.1 ≠ a.2.2) :
    Estimate H (2*span) (rowPrice m)
      (wrap H (span/2) (parcel H β δ r σ x i a) - desired H σ x ω r δ a) := by
  obtain ⟨q,hq,hg⟩ := arranged hne
  obtain ⟨hl,ht,hu,hf,hb⟩ := times hq hs.fine.le
  have he (b c : Fin m) := Atom.binned (hr.cut (σ x b)) hr.phonon hr.unit hr.large
    (σ x c) q a.1 hl ht hu (hf.trans hs.covers) hs.fine.le hs.small
  have ha := (Estimate.many (d:=univ) fun b _ =>
    Estimate.many (d:=univ) fun c _ => he b c).smul (polarity q)
  rw [hb,← hg,← show sample ω r δ a.2.1 a.2.2 =
    timePair ω r ((gapBins a.2.1.val a.2.2.val:ℝ)*δ) by rw [sample,ite_eq_right hne]] at ha
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Atom.sign_abs,one_mul,
    sum_sub_distrib,smul_sub,collapse H σ x (hr.inj x)] at ha
  rw [parcel_eq H β δ r σ x i a q hq,burst_expand]
  simp only [wrap_smul,wrap_sum]
  exact ha

theorem single_window (β : ℝ) (x : X) (i : Fin N) :
    Estimate H (2*span) (10^(-18:ℤ))
      (bunch P ω δ r H β σ x i - wrap H span (probe K σ x)) := by
  have he (a : Ink P) :
      Estimate H (2*span) (|ink m ω r δ a| * rowPrice m)
        (ink m ω r δ a • (wrap H (span/2) (parcel H β δ r σ x i a) -
          desired H σ x ω r δ a)) := by
    by_cases h : a.2.1 = a.2.2
    · have hh : ink m ω r δ a = 0 := by simp [ink,sample,h]
      rw [hh,abs_zero,zero_mul,zero_smul]; exact Estimate.zero ..
    exact (hr.parcel_cap hs β x i a h).smul _
  have ht := Estimate.many (d:=univ) fun a _ => he a
  simp only [smul_sub,sum_sub_distrib,recovered H σ x hr.pos hs,← Finset.sum_mul] at ht
  refine ht.mono ((mul_le_mul_of_nonneg_right (ink_cap hr.pos hs)
    (by unfold rowPrice; positivity)).trans ?_)
  have hm : (m:ℝ) ≤ 32 := by exact_mod_cast hr.cap
  have ha := mul_le_mul hm (mul_le_mul_of_nonneg_right hm
    (show (0:ℝ) ≤ 10^(-28:ℤ) by norm_num)) (by positivity) (by norm_num)
  exact (mul_le_mul_of_nonneg_left ha (by norm_num [span] : (0:ℝ) ≤ 12*span)).trans (by norm_num [span])

theorem compare_blocks {β : ℝ} (hH : H.IsSymm) (hb : N*span ≤ β)
    (hn : 0 < N) (x y : X) :
    |blocks m N P ω r δ H β σ x y -
      Lag.average H β span N (probe K σ x) (probe K σ y)| ≤
      10^(-17:ℤ) + 5*(contactFee m+1)/N := by
  have hv (z : X) : ‖probe K σ z‖ ≤ 1 := (probe_norm hr.pos ..).trans (by norm_num)
  exact (batch_error hH hs hb hr.pos hn (by norm_num : (0:ℝ) ≤ 10^(-18:ℤ))
    (hv x) (hv y) (probe_sym ..) (probe_sym ..) (hr.single_window hs β x)
      (hr.single_window hs β y)).trans (add_le_add (by norm_num) le_rfl)

end Ready
end HHM.Test
