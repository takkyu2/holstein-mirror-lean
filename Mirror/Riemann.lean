module

public import Mirror.Bins
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-! Quantitative normalization on a finite uniform mesh. -/
@[expose] public section
noncomputable section
open Finset Real MeasureTheory
namespace HHM
variable {ω r R δ u v : ℝ} {P : ℕ}

def ramp (ω r R u : ℝ) := (R-u) * timePair ω r u ^ 2

theorem ramp_integral (hw : 0 ≤ ω) (hR : 0 < R) :
    R * window ω r R 0 = 2 * ∫ u in (0:ℝ)..R, ramp ω r R u := by
  have hi := tap_integrable (r:=r) hw (le_refl 0) hR
  have hdj : Disjoint (Set.Ioc (0:ℝ) R) (Set.Ioi R) :=
    Set.disjoint_left.mpr fun _ h h' => (not_lt_of_ge h.2) h'
  have ht : (∫ u in Set.Ioi R, max (1-u/R) 0 * timePair ω r u ^ 2) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    rw [max_eq_right (sub_nonpos.mpr ((one_le_div hR).mpr (le_of_lt hu))),zero_mul]
  rw [window,← Set.Ioc_union_Ioi_eq_Ioi hR.le,
    setIntegral_union hdj measurableSet_Ioi (hi.mono_set Set.Ioc_subset_Ioi_self)
      (hi.mono_set (Set.Ioi_subset_Ioi hR.le)),ht,add_zero,mul_left_comm,← integral_const_mul,
    intervalIntegral.integral_of_le hR.le]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  dsimp only
  rw [max_eq_left (sub_nonneg.mpr ((div_le_one hR).mpr hu.2)),← mul_assoc,ramp,mul_sub,mul_one,
    mul_div_cancel₀ _ hR.ne']

theorem ramp_change (hw : 0 ≤ ω) (hr : r^2*ω=1) (hu : 0 ≤ u)
    (huv : u ≤ v) (hv : v ≤ R) :
    ramp ω r R u ≤ ramp ω r R v + (1 + 4*R)*(v-u) := by
  have h₁ := time_sq_lip hw hr hu (hu.trans huv)
  rw [abs_sub_comm u v,abs_of_nonneg (sub_nonneg.mpr huv)] at h₁
  have h₂ := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans h₁) (sub_nonneg.mpr hv)
  have h₃ := mul_le_mul_of_nonneg_left
    (pow_le_one₀ (time_pos ω r u).le (time_le_one ω r hu) (n:=2))
    (sub_nonneg.mpr huv)
  unfold ramp
  nlinarith only [h₂,h₃,mul_nonneg (hu.trans huv) (sub_nonneg.mpr huv)]

theorem ramp_cell (hw : 0 ≤ ω) (hr : r^2*ω=1) (hd : 0 < δ)
    (hu : 0 ≤ u) (hv : u + δ ≤ R) :
    (∫ x in u..(u+δ), ramp ω r R x) ≤
      δ * ramp ω r R (u+δ) + δ * ((1+4*R)*δ) := by
  have hh : Continuous (ramp ω r R) := by unfold ramp timePair; fun_prop
  have hm := intervalIntegral.integral_mono_on (μ:=volume) (le_add_of_nonneg_right hd.le)
    (hh.intervalIntegrable _ _) (intervalIntegrable_const (c:=ramp ω r R (u+δ) + (1+4*R)*δ))
    fun x hx => (ramp_change hw hr (hu.trans hx.1) hx.2 hv).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith [hx.1])
        (by have : 0 ≤ R := by linarith
            positivity)))
  simpa only [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul,mul_add] using hm

theorem mesh_loss (hw : 0 ≤ ω) (hr : r^2*ω=1) (hd : 0 < δ)
    (hR : 0 < R) (hs : (P:ℝ)*δ = R) :
    R * window ω r R 0 ≤ δ^2 * mass P ω r δ + 2*R*(1+4*R)*δ := by
  have hh : Continuous (ramp ω r R) := by unfold ramp timePair; fun_prop
  let a (k : ℕ) := (k:ℝ)*δ
  have hi := intervalIntegral.sum_integral_adjacent_intervals (a:=a) (n:=P) (μ:=volume)
    (fun _ _ => hh.intervalIntegrable _ _)
  have he (k : ℕ) (hk : k ∈ range P) :
      (∫ x in a k..a (k+1), ramp ω r R x) ≤
      δ^2 * (((P:ℝ)-(k+1)) * timePair ω r ((k+1)*δ) ^ 2) + δ * ((1+4*R)*δ) := by
    have hu : a (k+1) = a k + δ := by simp [a,add_mul]
    have hv : a k + δ ≤ R := by
      rw [← hu,← hs]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast mem_range.mp hk) hd.le
    rw [hu]
    refine le_trans (ramp_cell hw hr hd (show 0 ≤ a k by unfold a; positivity) hv) ?_
    rw [← hu,ramp]
    simp only [a,Nat.cast_succ,← hs]
    exact le_of_eq (by ring)
  have hz := sum_le_sum he
  rw [hi,sum_add_distrib,← Finset.mul_sum,sum_const,card_range,nsmul_eq_mul] at hz
  rw [show a 0 = 0 by simp [a],show a P = R from hs] at hz
  rw [ramp_integral hw hR,mass_exact]
  rw [← mul_assoc (P:ℝ),hs] at hz
  linear_combination 2*hz


def span : ℝ := 65536

theorem span_pos : 0 < span := by norm_num [span]

structure Sampled (ω r : ℝ) (P : ℕ) (δ : ℝ) : Prop where
  fine : 0 < δ
  small : δ ≤ 10^(-30:ℤ)
  covers : P * δ = span
  large : span/12 ≤ δ^2 * mass P ω r δ
  price : span * transfer ω r ≤ 0.502 * (δ^2 * mass P ω r δ)

theorem sampling (hw : 0 ≤ ω) (hr : r^2*ω=1) (hc : 1/20 ≤ transfer ω r)
    (hd : 0 < δ) (hm : δ ≤ 10^(-30:ℤ)) (hs : (P:ℝ)*δ=span) : Sampled ω r P δ := by
  have he := mesh_loss hw hr hd span_pos hs
  have hi := window_lower (r:=r) hw (le_refl 0) span_pos
  refine ⟨hd,hm,hs,?_,?_⟩ <;> unfold span at * <;> norm_num at hm ⊢ <;> linarith

theorem mesh_exists (hw : 0 ≤ ω) (hr : r^2*ω=1) (hc : 1/20 ≤ transfer ω r) :
    ∃ (P : ℕ) (δ : ℝ), Sampled ω r P δ :=
  ⟨65536 * 10^30,10^(-30:ℤ),sampling hw hr hc (by norm_num) le_rfl (by norm_num [span])⟩

theorem Sampled.mass_pos (h : Sampled ω r P δ) : 0 < mass P ω r δ :=
  pos_of_mul_pos_right (lt_of_lt_of_le (div_pos span_pos (by norm_num)) h.large) (sq_nonneg _)

theorem Sampled.count_pos (h : Sampled ω r P δ) : 0 < P := by
  have hs := h.covers
  by_contra! hp
  simp [Nat.eq_zero_of_le_zero hp,span] at hs

end HHM
