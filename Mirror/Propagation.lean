module

public import Mirror.Oscillator
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Spectral and time-domain expressions for both virtual processes. -/
@[expose] public section
noncomputable section
open Real Finset Filter Topology MeasureTheory
namespace HHM

variable (ω r s : ℝ)

def denom (p : ℕ × ℕ) : ℝ := 1 + ω * ((p.1:ℝ) + p.2)

def spread (u : ℝ) (p : ℕ × ℕ) := amp r p * amp s p * exp (-denom ω p * u)

def kernel (u : ℝ) := exp (-u - r^2 - s^2 + 2*r*s*exp (-ω*u))

theorem denom_ge (hw : 0 ≤ ω) (p : ℕ × ℕ) : 1 ≤ denom ω p := by
  exact le_add_of_nonneg_right (by positivity)

theorem amp_mul (p : ℕ × ℕ) :
    amp r p * amp s p = exp (-r^2-s^2) *
      ((r*s)^p.1 / (p.1.factorial:ℝ) * ((r*s)^p.2 / (p.2.factorial:ℝ))) := by
  rw [amp,amp,mul_mul_mul_comm,vacuum_product,vacuum_product,neg_sq,neg_sq,neg_mul_neg,
    mul_mul_mul_comm (exp _) _ (exp _),← Real.exp_add]
  congr 2
  ring

theorem amp_summable : Summable (fun p => amp r p * amp s p) := by
  simp only [amp_mul]
  exact (summable_mul_of_summable_norm (exp_series (r*s)).summable.norm
    (exp_series (r*s)).summable.norm).mul_left _

theorem prop_summable (hw : 0 ≤ ω) : Summable (propagation ω r s) := by
  refine Summable.of_norm_bounded (amp_summable r s).norm fun p => ?_
  change ‖amp r p * amp s p / denom ω p‖ ≤ _
  rw [norm_div,Real.norm_of_nonneg (zero_le_one.trans (denom_ge ω hw p))]
  exact div_le_self (norm_nonneg _) (denom_ge ω hw p)

theorem spectral (u : ℝ) : HasSum (spread ω r s u) (kernel ω r s u) := by
  let x := r*s*exp (-ω*u)
  have hs := exp_series x
  have hh := summable_mul_of_summable_norm hs.summable.norm hs.summable.norm
  have ea : HasSum (fun p : ℕ × ℕ =>
      (x^p.1 / (p.1.factorial:ℝ)) * (x^p.2 / (p.2.factorial:ℝ))) (exp x * exp x) := by
    rw [← hs.tsum_eq,tsum_mul_tsum_of_summable_norm hs.summable.norm hs.summable.norm]
    exact hh.hasSum
  convert ea.mul_left (exp (-r^2-s^2) * exp (-u)) using 1
  · funext p
    have e : exp (-denom ω p * u) = exp (-u) * (exp (-ω*u))^p.1 * (exp (-ω*u))^p.2 := by
      rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,denom]
      congr 1; ring
    rw [spread,amp_mul,e]
    dsimp only [x]; rw [mul_pow,mul_pow (r*s) (exp _) p.2]
    ring
  · rw [kernel,← exp_add,← exp_add,← exp_add]
    dsimp only [x]; congr 1; ring

theorem spread_integrable (hw : 0 ≤ ω) (p : ℕ × ℕ) :
    IntegrableOn (fun u => spread ω r s u p) (Set.Ioi 0) := by
  have ha : -denom ω p < 0 := neg_neg_of_pos (zero_lt_one.trans_le (denom_ge ω hw _))
  exact (integrableOn_exp_mul_Ioi ha 0).const_mul _

theorem spread_integral (hw : 0 ≤ ω) (p : ℕ × ℕ) :
    ∫ u in Set.Ioi (0:ℝ), spread ω r s u p = propagation ω r s p := by
  have ha : -denom ω p < 0 := neg_neg_of_pos (zero_lt_one.trans_le (denom_ge ω hw _))
  simp only [spread,integral_const_mul,integral_exp_mul_Ioi ha,mul_zero,Real.exp_zero]
  change _ = amp r p * amp s p / denom ω p
  ring

theorem spread_abs (hw : 0 ≤ ω) (p : ℕ × ℕ) :
    ∫ u in Set.Ioi (0:ℝ), ‖spread ω r s u p‖ = ‖propagation ω r s p‖ := by
  have ha : -denom ω p < 0 := neg_neg_of_pos (zero_lt_one.trans_le (denom_ge ω hw _))
  simp only [spread,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,
    integral_const_mul,integral_exp_mul_Ioi ha,mul_zero,Real.exp_zero]
  change _ = ‖amp r p * amp s p / denom ω p‖
  rw [norm_div,norm_mul,Real.norm_of_nonneg (zero_le_one.trans (denom_ge ω hw p))]
  ring

theorem spectral_integral (hw : 0 ≤ ω) :
    ∑' p, propagation ω r s p = ∫ u in Set.Ioi (0:ℝ), kernel ω r s u := by
  have hi : ∀ p, Integrable (fun u => spread ω r s u p)
      (volume.restrict (Set.Ioi 0)) := spread_integrable ω r s hw
  have ha : Summable fun p => ∫ u in Set.Ioi (0:ℝ), ‖spread ω r s u p‖ := by
    simp only [spread_abs ω r s hw]
    exact (prop_summable ω r s hw).norm
  simpa only [spread_integral ω r s hw,fun u => (spectral ω r s u).tsum_eq] using
    integral_tsum_of_summable_integral_norm hi ha

theorem transfer_time (hw : 0 ≤ ω) :
    transfer ω r = ∫ u in Set.Ioi (0:ℝ), timePair ω r u ^ 2 := by
  rw [transfer,spectral_integral ω r (-r) hw]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [kernel,timePair,sq (exp _),← exp_add]
  congr 1; ring

theorem time_pair_exact (u : ℝ) :
    HasSum (fun n => shift r 0 n * shift (-r) 0 n * exp ((-1/2-ω*n)*u)) (timePair ω r u) := by
  convert (exp_series (r*(-r)*exp (-ω*u))).mul_left (exp (-(r^2+(-r)^2)/2) * exp (-u/2)) using 1
  · funext n
    rw [vacuum_product,mul_pow (r*(-r)) (exp _) n,← exp_nat_mul]
    rw [show (-1/2-ω*n)*u = -u/2 + ↑n * (-ω*u) by ring,Real.exp_add]
    ring
  · rw [timePair,← Real.exp_add,← Real.exp_add]
    congr 1; ring

def boxCoeff (K : ℕ) :=
  ∑ i : Fin (K+1), ∑ j : Fin (K+1), propagation ω r s (i,j)

theorem box_limit (hw : 0 ≤ ω) : Tendsto (boxCoeff ω r s)
    atTop (𝓝 (∑' p, propagation ω r s p)) := by
  have h : Tendsto (fun k : ℕ => range (k+1)) atTop atTop :=
    tendsto_finset_range.comp (tendsto_add_atTop_nat 1)
  have ha : Tendsto (fun k : ℕ => (range (k+1), range (k+1))) atTop atTop := by
    rw [← Filter.prod_atTop_atTop_eq]
    exact h.prodMk h
  have hb : Tendsto (fun k : ℕ => range (k+1) ×ˢ range (k+1)) atTop atTop :=
    tendsto_finsetProd_atTop.comp ha
  have hc : Tendsto (fun q : Finset (ℕ × ℕ) => ∑ p ∈ q, propagation ω r s p) atTop _ :=
    (prop_summable ω r s hw).hasSum
  refine (hc.comp hb).congr (fun k => ?_)
  dsimp [boxCoeff]
  rw [sum_product]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (k+1), propagation ω r s (i,j))]
  exact sum_congr rfl fun i _ =>
    (Fin.sum_univ_eq_sum_range (fun j => propagation ω r s (i,j)) _).symm

end HHM
