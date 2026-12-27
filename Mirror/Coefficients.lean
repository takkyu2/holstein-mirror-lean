module

public import Mirror.Propagation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-! No instantaneous interaction replacement in either numerical example. -/
@[expose] public section
noncomputable section
open Real Finset Filter Topology MeasureTheory
namespace HHM
variable {ω r s u : ℝ}

theorem decay_one : IntegrableOn (fun u : ℝ => exp (-u)) (Set.Ioi 0) := by
  simpa using integrableOn_exp_mul_Ioi (show (-1:ℝ)<0 by norm_num) 0

theorem decay_mass : ∫ u in Set.Ioi (0:ℝ), exp (-u) = 1 := by
  simpa using integral_exp_mul_Ioi (show (-1:ℝ)<0 by norm_num) 0

theorem kernel_le (hw : 0 ≤ ω) (hu : 0 ≤ u) :
    kernel ω r s u ≤ exp (-u) := by
  apply Real.exp_le_exp.mpr
  have he : Real.exp (-ω*u) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  nlinarith only [mul_le_mul_of_nonneg_right
    (show 2*r*s ≤ r^2+s^2 by nlinarith only [sq_nonneg (r-s)]) (exp_pos (-ω*u)).le,
    mul_le_mul_of_nonneg_left he (add_nonneg (sq_nonneg r) (sq_nonneg s))]

theorem kernel_int (hw : 0 ≤ ω) : IntegrableOn (kernel ω r s) (Set.Ioi 0) := by
  refine decay_one.mono' (Continuous.aestronglyMeasurable (by unfold kernel; fun_prop)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (show 0 ≤ kernel ω r s u from (exp_pos _).le)]
  exact kernel_le hw (le_of_lt hu)

theorem kernel_lower (hw : 0 ≤ ω) (hu : 0 ≤ u) :
    exp (-4*r^2) * exp (-u) ≤ kernel ω r (-r) u := by
  rw [← exp_add,kernel,exp_le_exp]
  have he : Real.exp (-ω*u) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg r)]

theorem coeff_upper (hw : 0 ≤ ω) :
    ∑' p, propagation ω r s p ≤ 1 := by
  rw [spectral_integral _ _ _ hw,← decay_mass]
  exact setIntegral_mono_on (kernel_int hw) decay_one measurableSet_Ioi fun _ hu =>
    kernel_le hw (le_of_lt hu)

theorem transfer_lower (hw : 0 ≤ ω) :
    exp (-4*r^2) ≤ transfer ω r := by
  rw [transfer,spectral_integral _ _ _ hw]
  have hi : IntegrableOn (fun u : ℝ => exp (-4*r^2) * exp (-u)) (Set.Ioi 0) :=
    decay_one.const_mul _
  have hh := setIntegral_mono_on hi (kernel_int (r:=r) (s:=-r) hw)
    measurableSet_Ioi fun _ hu => kernel_lower hw (le_of_lt hu)
  rwa [integral_const_mul,decay_mass,mul_one] at hh

theorem transfer_pos (hw : 0 ≤ ω) (r : ℝ) : 0 < transfer ω r :=
  (exp_pos _).trans_le (transfer_lower hw)

theorem strict_retardation (hw : 0 ≤ ω) (hr : r ≠ 0) :
    transfer ω r < backtrack ω r := by
  have h (p : ℕ × ℕ) : propagation ω r (-r) p ≤ propagation ω r r p := by
    have hp : 0 < denom ω p := zero_lt_one.trans_le (denom_ge ω hw _)
    refine div_le_div_of_nonneg_right ?_ hp.le
    have he : (amp (-r) p)^2 = (amp r p)^2 := by
      rw [sq,sq,amp_mul,amp_mul,neg_sq,neg_mul_neg]
    nlinarith only [he,sq_nonneg (amp r p - amp (-r) p)]
  refine (prop_summable ω r (-r) hw).tsum_lt_tsum (i:=(1,0)) h ?_ (prop_summable ω r r hw)
  refine div_lt_div_of_pos_right ?_ (zero_lt_one.trans_le (denom_ge ω hw _))
  rw [amp_mul,amp_mul]
  norm_num
  nlinarith only [mul_pos (exp_pos (-r^2-r^2)) (sq_pos_of_ne_zero hr)]

theorem ratio_gt (hw : 0 ≤ ω) (hr : r ≠ 0) : 1 < ratio ω r :=
  (one_lt_div (transfer_pos hw r)).mpr (strict_retardation hw hr)

theorem ratio_upper (hw : 0 ≤ ω) (r : ℝ) : ratio ω r ≤ exp (4*r^2) := by
  apply (div_le_iff₀ (transfer_pos hw r)).mpr
  have hh := mul_le_mul_of_nonneg_left (transfer_lower (r := r) hw) (exp_pos (4*r^2)).le
  rw [← exp_add,show 4*r^2 + -4*r^2 = 0 by ring,exp_zero] at hh
  exact coeff_upper hw |>.trans hh

theorem fast_oscillator :
    0.996 < transfer 1024 (1/32) ∧ transfer 1024 (1/32) ≤ 1 ∧
    1 < ratio 1024 (1/32) ∧ ratio 1024 (1/32) < 1.01 := by
  have hw : (0:ℝ) ≤ 1024 := by norm_num
  refine ⟨lt_of_lt_of_le ?_ (transfer_lower hw),coeff_upper hw,ratio_gt hw (by norm_num),
    lt_of_le_of_lt (ratio_upper hw _) ?_⟩
  · exact lt_of_lt_of_le (by norm_num) (add_one_le_exp _)
  exact lt_of_le_of_lt (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
    (by norm_num)

theorem unit_coefficient {b : ℝ} (hb : b^2 = 1) :
    ∑' p, propagation 1 1 b p = exp (-2) * (exp (2*b)-1) / (2*b) := by
  let F (x : ℝ) := -exp (-2) * exp (2*b*exp (-x)) / (2*b)
  have hn : b ≠ 0 := by intro h; nlinarith
  have hd (x : ℝ) : HasDerivAt F (kernel 1 1 b x) x := by
    have hh := ((((hasDerivAt_id' x).neg.exp.const_mul (2*b)).exp.const_mul
      (-exp (-2))).div_const (2*b))
    unfold F
    convert hh using 1
    rw [show kernel 1 1 b x = exp (-2) * exp (2*b*exp (-x)) * exp (-x) by
      rw [kernel,hb,neg_one_mul,← exp_add,← exp_add]; congr 1; ring]
    simp only [Pi.neg_apply]
    field_simp
  have he := (tendsto_exp_neg_atTop_nhds_zero.const_mul (2*b)).rexp
  have ht : Tendsto F atTop (𝓝 (-exp (-2) * exp (2*b*0) / (2*b))) :=
    (he.const_mul (-exp (-2))).div_const _
  rw [spectral_integral _ _ _ zero_le_one,integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x _ => hd x) (kernel_int zero_le_one) ht]
  simp only [F,neg_zero,mul_zero,exp_zero,mul_one]
  ring

theorem unit_oscillator :
    transfer 1 1 = exp (-2) * (1-exp (-2)) / 2 ∧
    backtrack 1 1 = (1-exp (-2)) / 2 ∧ ratio 1 1 = exp 2 ∧
    0.05 < transfer 1 1 ∧ ratio 1 1 < 8 := by
  have tm : transfer 1 1 = exp (-2) * (1-exp (-2)) / 2 := by
    rw [transfer,unit_coefficient (by norm_num)]
    norm_num; ring
  have bm : backtrack 1 1 = (1-exp (-2)) / 2 := by
    rw [backtrack,unit_coefficient (by norm_num),mul_one,mul_sub,← exp_add]
    norm_num
  have dr : ratio 1 1 = exp 2 := by
    rw [ratio,div_eq_iff (transfer_pos zero_le_one _).ne',tm,bm]
    conv_rhs => rw [← mul_div_assoc,← mul_assoc,← exp_add]
    norm_num
  have hr : 7 < exp 2 ∧ exp 2 < 8 := by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    constructor <;> nlinarith only [exp_one_lt_d9,exp_one_gt_d9]
  refine ⟨tm,bm,dr,?_,dr.trans_lt hr.2⟩
  rw [tm,exp_neg]
  have hp : 0 < exp 2 := exp_pos _
  field_simp
  nlinarith only [hr.1,hr.2,mul_nonneg (sub_nonneg.mpr hr.1.le) (sub_nonneg.mpr hr.2.le)]

end HHM
