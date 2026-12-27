module

public import Mirror.Reset
public import Mirror.Green
import Mathlib.Tactic.Positivity

/-! From matrix elements at pairs of sites to arbitrary spatial
sources. Taking absolute values here costs their squared ℓ¹ norm. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice Plaquette.Lattice.Time
open scoped Matrix.Norms.L2Operator
namespace HHM
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]

def mix (A : X → Sq I) (f : X → ℝ) := ∑ x, f x • A x

omit [Fintype I] [DecidableEq I] in
theorem mix_sym {A : X → Sq I} (ha : ∀ x, (A x)ᵀ = A x) (f : X → ℝ) :
    (mix A f)ᵀ = mix A f := by
  simp only [mix,transpose_sum,transpose_smul,ha]

theorem mix_bound {A : X → Sq I} {a : ℝ} (ha : ∀ x, ‖A x‖ ≤ a) (f : X → ℝ) :
    ‖mix A f‖ ≤ (∑ x, |f x|)*a := by
  refine (norm_sum_le ..).trans ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (ha _) (abs_nonneg _)

theorem mix_time (H : Sq I) (β t : ℝ) (A B : X → Sq I) (f g : X → ℝ) :
    Time.pair H β t (mix A f) (mix B g) =
      ∑ x, ∑ y, Time.pair H β t (A x) (B y) * (f x * g y) := by
  simp only [mix,Time.pair,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    trace_sum,trace_smul,smul_eq_mul,Finset.sum_div]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem mix_average (H : Sq I) (β s : ℝ) (N : ℕ) (A B : X → Sq I) (f g : X → ℝ) :
    Lag.average H β s N (mix A f) (mix B g) =
      ∑ x, ∑ y, f x * g y * Lag.average H β s N (A x) (B y) := by
  simp only [Lag.average,mix_time,Lag.mean_sum,Lag.mean_times]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem quad_cost {A B : X → X → ℝ} {ε : ℝ} (f : X → ℝ) (h : ∀ x y, |A x y - B x y| ≤ ε) :
    |(∑ x, ∑ y, f x * f y * A x y) - ∑ x, ∑ y, f x * f y * B x y| ≤
    (∑ x, |f x|)^2 * ε := by
  simp only [← sum_sub_distrib,← mul_sub,sq,Finset.sum_mul,Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul,abs_mul,mul_comm |f x|]
  exact mul_le_mul_of_nonneg_left (h _ _) (by positivity)

namespace Test
set_option synthInstance.maxSize 8192
variable {m K N P : ℕ} {ω r δ β : ℝ} {H : Sq (States I K)} {σ : X → Fin m → I}

theorem H13 (hr : Ready ω r H σ) (hs : Sampled ω r P δ) (hH : H.IsSymm)
    (hb : N*span ≤ β) (hn : 0 < N) (f : X → ℝ) :
    |observe H (train N P) β δ r σ (filterWeight m ω r δ) f -
        Lag.average H β span N (mix (probe K σ) f) (mix (probe K σ) f)| ≤
    (∑ x, |f x|)^2 * (10^(-17:ℤ) + 5*(contactFee m+1)/N) := by
  rw [expand,mix_average]
  exact quad_cost f (hr.compare_blocks hs hH hb hn)

end Test
end HHM
