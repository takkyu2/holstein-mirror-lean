module

public import Mirror.Coefficients
import Mathlib.Tactic.FunProp

/-! Two-time normalization, expressed in the relative time. -/
@[expose] public section
noncomputable section
open Real Finset Filter Topology MeasureTheory
namespace HHM

def window (ω r R δ : ℝ) :=
  2 * ∫ u in Set.Ioi δ, max (1-u/R) 0 * timePair ω r u ^ 2

def price (ω r R δ : ℝ) := transfer ω r / (2 * window ω r R δ)

variable {ω r R δ u : ℝ}

theorem pair_kernel (ω r u : ℝ) : timePair ω r u ^ 2 = kernel ω r (-r) u := by
  rw [timePair,sq (exp _),← exp_add,kernel]
  congr 1; ring

theorem tap_integrable (hw : 0 ≤ ω) (hd : 0 ≤ δ) (hR : 0 < R) :
    IntegrableOn (fun u => max (1-u/R) 0 * timePair ω r u ^ 2) (Set.Ioi δ) := by
  refine (decay_one.mono_set (Set.Ioi_subset_Ioi hd)).mono'
    (Continuous.aestronglyMeasurable (by unfold timePair; fun_prop)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  have hup : 0 ≤ u := hd.trans (le_of_lt hu)
  rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _)),pair_kernel]
  exact (mul_le_of_le_one_left (exp_pos _).le
    (max_le (sub_le_self _ (div_nonneg hup hR.le)) zero_le_one)).trans (kernel_le hw hup)

theorem contact_loss (hw : 0 ≤ ω) (hu : 0 ≤ u) (hR : 0 < R) :
    timePair ω r u ^ 2 ≤
      max (1-u/R) 0 * timePair ω r u ^ 2 + 2/R * exp ((-1/2) * u) := by
  have h : u * timePair ω r u ^ 2 ≤ 2 * exp ((-1/2) * u) := by
    rw [pair_kernel]
    refine (mul_le_mul_of_nonneg_left (kernel_le hw hu) hu).trans ?_
    have he : u ≤ 2 * exp (u/2) := by linarith only [add_one_le_exp (u/2)]
    refine (mul_le_mul_of_nonneg_right he (exp_pos (-u)).le).trans_eq ?_
    rw [mul_assoc,← exp_add]; congr 2; ring
  have hd := div_le_div_of_nonneg_right h hR.le
  have hm := mul_le_mul_of_nonneg_right (le_max_left (1-u/R) 0) (sq_nonneg (timePair ω r u))
  linear_combination hd + hm

theorem window_lower (hw : 0 ≤ ω) (hd : 0 ≤ δ) (hR : 0 < R) :
    2 * (transfer ω r - δ - 4/R) ≤ window ω r R δ := by
  have hi : IntegrableOn (fun u => timePair ω r u ^ 2) (Set.Ioi 0) := by
    simp only [pair_kernel]; exact kernel_int hw
  have hs : ∫ u in Set.Ioc 0 δ, timePair ω r u ^ 2 ≤ δ := by
    have ha := setIntegral_mono_on (hi.mono_set (Set.Ioc_subset_Ioi_self (a := δ)))
      (integrableOn_const (μ := volume) (C := (1:ℝ)) (by simp)) measurableSet_Ioc
      fun u hu => by
        rw [pair_kernel]
        exact (kernel_le hw hu.1.le).trans (exp_le_one_iff.mpr (by linarith [hu.1]))
    simpa [setIntegral_const,Real.volume_real_Ioc_of_le hd] using ha
  have hrest := hi.mono_set (Set.Ioi_subset_Ioi hd)
  have ie := (integrableOn_exp_mul_Ioi (show (-1/2:ℝ) < 0 by norm_num) δ).const_mul (2/R)
  have ht := tap_integrable (r:=r) hw hd hR
  have hc := setIntegral_mono_on hrest (ht.add ie) measurableSet_Ioi
    fun u hu => contact_loss hw (hd.trans (le_of_lt hu)) hR
  simp only [Pi.add_apply,integral_add ht ie,integral_const_mul,
    integral_exp_mul_Ioi (show (-1/2:ℝ)<0 by norm_num)] at hc
  have he := mul_le_mul_of_nonneg_left
    (exp_le_one_iff.mpr (show -1/2*δ ≤ 0 by linarith)) (by positivity : 0 ≤ 4/R)
  have hdj : Disjoint (Set.Ioc (0:ℝ) δ) (Set.Ioi δ) :=
    Set.disjoint_left.mpr fun _ h h' => (not_lt_of_ge h.2) h'
  rw [transfer_time _ _ hw,← Set.Ioc_union_Ioi_eq_Ioi hd,
    setIntegral_union hdj measurableSet_Ioi (hi.mono_set Set.Ioc_subset_Ioi_self) hrest,window]
  linear_combination 2*hc + 2*he + 2*hs

theorem price_bound (hw : 0 ≤ ω) (hm : 1/20 ≤ transfer ω r) :
    0.09 < window ω r 65536 (1/65536) ∧
    0 < price ω r 65536 (1/65536) ∧ price ω r 65536 (1/65536) < 0.251 := by
  have h := window_lower (r:=r) (δ:=1/65536) (R:=65536) hw (by norm_num) (by norm_num)
  have hl : 0.09 < window ω r 65536 (1/65536) := by linarith
  have hh := transfer_pos hw r
  have hp : 0 < 2 * window ω r 65536 (1/65536) := by linarith
  exact ⟨hl,div_pos hh hp,(div_lt_iff₀ hp).mpr (by linarith)⟩

theorem both_prices :
    price 1024 (1/32) 65536 (1/65536) < 0.251 ∧ price 1 1 65536 (1/65536) < 0.251 :=
  ⟨(price_bound (by norm_num) (by linarith [fast_oscillator.1])).2.2,
   (price_bound (by norm_num) (by linarith [unit_oscillator.2.2.2.1])).2.2⟩

end HHM
