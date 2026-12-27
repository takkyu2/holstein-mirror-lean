module

public import Mirror.Compression
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform scalar and spectral bounds for the right derivative at the origin. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
namespace HHM.Full

open Real
variable {I : Type} [Fintype I] [DecidableEq I] {H : Sq I} (h : H.IsSymm)

theorem exp_err (x : ℝ) {c : ℝ} (hc : 1 ≤ c) (he : exp x ≤ c) :
    |exp x - 1 - x| ≤ x^2*c := by
  rw [abs_of_nonneg (by linarith only [add_one_le_exp x] : 0 ≤ exp x - 1 - x)]
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hh
  have hp : exp x - 1 - x ≤ x*(exp x - 1) := by linarith only [hh]
  rcases le_total x 0 with hx|hx
  · refine hp.trans (le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) hc))
    rw [sq]
    exact mul_le_mul_of_nonpos_left (by linarith only [add_one_le_exp x]) hx
  refine hp.trans (le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg _)))
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hh]) hx

theorem decompose {A : Sq I} {v : I → ℝ} (he : fourier h A = diagonal v) (i j : I) :
    A i j = ∑ k, Q h i k * Q h j k * v k := by
  conv_lhs => rw [← inverse_fourier h A,he,Tensor.inverse,act,Matrix.mul_apply]
  exact sum_congr rfl fun k _ => by rw [mul_diagonal,transpose_apply]; ring

theorem square (i : I) :
    (H*H) i i = ∑ k, Q h i k ^ 2 * level h k ^ 2 := by
  simp only [sq]
  exact decompose h (by rw [fourier_mul,fourier_base,diagonal_mul_diagonal]) _ _

include h
theorem mode_cap (i : I) : exp (-level h i) ≤ partition H 1 := by
  rw [partition,← trace_fourier h,fourier_heat]
  simp only [trace,diag_apply,diagonal_apply_eq,neg_mul,one_mul]
  exact single_le_sum (f:=fun j => exp (-level h j)) (fun _ _ => (exp_pos _).le) (mem_univ _)

theorem remainder (i j : I) {s B : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1)
    (hb : partition H 1 ≤ B) :
    |heat H s i j - (1 : Sq I) i j + s * H i j| ≤
      s^2 * (1+B) * ((H*H) i i + (H*H) j j) := by
  have h1 := (mode_cap h i).trans hb
  have hB := (exp_pos _).le.trans h1
  have he (k : I) : exp (-s*level h k) ≤ 1+B := by
    rcases le_total (level h k) 0 with hx|hx
    · exact (exp_le_exp.mpr (by nlinarith : -s*level h k ≤ -level h k)).trans
        (((mode_cap h k).trans hb).trans (by linarith))
    exact (exp_le_one_iff.mpr (by nlinarith : -s*level h k ≤ 0)).trans (by linarith)
  have h0 : fourier h 1 = diagonal (fun _ => 1) := by
    rw [fourier,act,mul_one,transpose_transpose,unitL,diagonal_one]
  rw [decompose h (fourier_heat h s),decompose h h0,decompose h (fourier_base h),
    square h,square h,← sum_add_distrib,Finset.mul_sum,← sum_sub_distrib,
    Finset.mul_sum,← sum_add_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ => ?_)
  have hp : |Q h i k * Q h j k| ≤ Q h i k ^ 2 + Q h j k ^ 2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (Q h i k + Q h j k)],
      by nlinarith [sq_nonneg (Q h i k - Q h j k)]⟩
  have hx := mul_le_mul hp (exp_err _ (by linarith) (he k)) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hx
  convert hx using 1
  · congr 1; ring
  ring

end HHM.Full
