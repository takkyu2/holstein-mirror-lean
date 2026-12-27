module

public import Mirror.Bins
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-! A discrete time-average inequality without a mesh loss. Each
new time contributes the square of a scalar innovation. -/
@[expose] public section
noncomputable section
open Finset Real
namespace HHM
namespace Lag

def geom (n : ℕ) (r : ℝ) := ∑ i : Fin n, r ^ i.val

def correlation (n : ℕ) (r : ℝ) := ∑ i : Fin n, ∑ j : Fin n, r ^ gapBins i.val j.val

theorem geom_step (n : ℕ) (r : ℝ) : geom (n+1) r = 1 + r * geom n r := by
  simp only [geom,Fin.sum_univ_succ,Fin.val_zero,pow_zero,Fin.val_succ,pow_succ',Finset.mul_sum]

theorem corr_step (n : ℕ) (r : ℝ) :
    correlation (n+1) r = 1 + 2*r*geom n r + correlation n r := by
  simp only [correlation,geom,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,gapBins,
    Nat.add_sub_add_right,Nat.zero_sub,Nat.sub_zero,Nat.zero_add,Nat.add_zero,pow_zero,pow_succ',
    Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem tangent (x : ℝ) (hx : 0 ≤ x) :
    1 - exp (-x) ≤ x/2 * (1 + exp (-x)) := by
  let f (y : ℝ) := y-2+(y+2)*exp (-y)
  have hh (y : ℝ) : HasDerivAt f (1-(y+1)*exp (-y)) y := by
    have ht := hasDerivAt_id' y
    convert (ht.sub_const 2).add ((ht.add_const 2).mul (ht.neg.exp)) using 1
    dsimp; ring
  have hm : Monotone f := by
    refine monotone_of_deriv_nonneg (fun y => (hh y).differentiableAt) (fun y => ?_)
    rw [(hh y).deriv,sub_nonneg]
    exact (mul_le_mul_of_nonneg_right (add_one_le_exp y) (exp_pos (-y)).le).trans_eq
      (by rw [← exp_add,add_neg_cancel,exp_zero])
  have h := hm hx
  simp only [f,neg_zero,exp_zero] at h
  linarith only [h]

theorem increment {r c : ℝ} (hp : 0 ≤ r) (hq : r ≤ 1) (ht : 1-r ≤ c*(1+r)) (w z : ℝ) :
    (1+r*w-z)^2 + 2*z ≤ (w-z)^2 + (1+2*r*w) + z^2*c := by
  have h := mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg ((1+r)*w-z))
  have k := mul_le_mul_of_nonneg_right ht (sq_nonneg z)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+r)
  linarith only [h,k]

theorem chain (x : ℝ) (hx : 0 ≤ x) (z : ℝ) (n : ℕ) :
    (geom n (exp (-x))-z)^2 + 2*z*n ≤ correlation n (exp (-x)) + z^2*(1+n*(x/2)) := by
  induction n with
  | zero => simp [geom,correlation]
  | succ n ih =>
    have h := increment (exp_pos (-x)).le (exp_le_one_iff.mpr (neg_nonpos.mpr hx))
      (tangent _ hx) (geom n (exp (-x))) z
    rw [geom_step,corr_step,Nat.cast_succ]
    linarith only [h,ih]

def delay {n : ℕ} (s : ℝ) (i j : Fin n) := (gapBins i.val j.val:ℝ) * s

def mean (n : ℕ) (f : Fin n → Fin n → ℝ) := (∑ i, ∑ j, f i j) / (n:ℝ)^2

theorem lower {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (a : ℝ) {n : ℕ} (hn : 0 < n) :
    2*a - a^2 * (1+n*s*x/2) ≤ mean n (fun i j => exp (-delay s i j*x)) := by
  have he (i j : Fin n) : exp (-delay s i j*x) = exp (-(s*x)) ^ gapBins i.val j.val := by
    rw [← exp_nat_mul,delay]; congr 1; ring
  simp only [mean,he,le_div_iff₀ (show (0:ℝ)<(n:ℝ)^2 by positivity)]
  have h := chain (s*x) (mul_nonneg hs hx) (a*n) n
  change _ ≤ correlation n (exp (-(s*x)))
  linarith only [h,sq_nonneg (geom n (exp (-(s*x))) - a*n)]

end Lag
end HHM
