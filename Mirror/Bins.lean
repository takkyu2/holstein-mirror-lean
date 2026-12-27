module

public import Mirror.TimeKernel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-! Discrete off-diagonal kernel. A lower Riemann estimate controls
the entire loss from sampling times and dropping the diagonal bins. -/
@[expose] public section
noncomputable section
open Finset Real MeasureTheory
namespace HHM
variable {ω r R δ u v : ℝ} {P : ℕ}

theorem exp_down {x y : ℝ} (hy : y ≤ 0) :
    exp y - exp x ≤ |y-x| := by
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (x-y)) (exp_pos y).le
  rw [← exp_add,show y+(x-y)=x by ring] at he
  have h := mul_le_mul (le_abs_self (y-x)) (exp_le_one_iff.mpr hy)
    (exp_pos y).le (abs_nonneg _)
  nlinarith only [he,h]

theorem exp_lip {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) : |exp x-exp y| ≤ |x-y| := by
  rw [abs_le]
  exact ⟨by linarith only [exp_down (x:=x) hy,abs_sub_comm x y],exp_down hx⟩

theorem time_le_one (ω r : ℝ) (hu : 0 ≤ u) : timePair ω r u ≤ 1 := by
  rw [timePair,exp_le_one_iff]
  exact sub_nonpos.mpr ((show -u/2 ≤ 0 by linarith).trans (by positivity))

theorem time_pos (ω r u : ℝ) : 0 < timePair ω r u := exp_pos _

theorem time_lip (hw : 0 ≤ ω) (hr : r^2*ω = 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |timePair ω r u - timePair ω r v| ≤ 2 * |u-v| := by
  have h := exp_lip (neg_nonpos.mpr (mul_nonneg hw hu)) (neg_nonpos.mpr (mul_nonneg hw hv))
  rw [show -(ω*u) - -(ω*v) = -(ω*(u-v)) by ring,abs_neg,abs_mul,abs_of_nonneg hw,
    ← neg_mul,← neg_mul] at h
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg r)
  rw [← mul_assoc,hr,one_mul] at hh
  refine (exp_lip (exp_le_one_iff.mp (time_le_one ω r hu))
    (exp_le_one_iff.mp (time_le_one ω r hv))).trans ?_
  rw [show -u / 2 - r ^ 2 * (1 + exp (-ω * u)) - (-v / 2 - r ^ 2 * (1 + exp (-ω * v))) =
    -(u-v)/2 - r^2*(exp (-ω*u)-exp (-ω*v)) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_neg,abs_of_pos (show (0:ℝ)<2 by norm_num),abs_mul,abs_of_nonneg (sq_nonneg r)]
  linarith only [hh,abs_nonneg (u-v)]

theorem time_sq_lip (hw : 0 ≤ ω) (hr : r^2*ω = 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |timePair ω r u ^ 2 - timePair ω r v ^ 2| ≤ 4 * |u-v| := by
  rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos (time_pos ..) (time_pos ..)),mul_comm]
  have h := mul_le_mul (time_lip hw hr hu hv)
    (add_le_add (time_le_one ω r hu) (time_le_one ω r hv))
    (add_pos (time_pos ..) (time_pos ..)).le (by positivity)
  linarith only [h]

def gapBins (i j : ℕ) := i - j + (j - i)
theorem gap_flip (i j : ℕ) : gapBins i j = gapBins j i := by unfold gapBins; omega

def sample (ω r δ : ℝ) (i j : Fin P) :=
  if i = j then 0 else timePair ω r ((gapBins i.val j.val:ℝ) * δ)

def mass (P : ℕ) (ω r δ : ℝ) :=
  ∑ i : Fin P, ∑ j : Fin P, sample ω r δ i j ^ 2

theorem triangle_count (f : ℕ → ℝ) (P : ℕ) :
    (∑ i ∈ range P, ∑ j ∈ range P, if i = j then 0 else f (gapBins i j)) =
      2 * ∑ k ∈ range P, ((P:ℝ) - (k+1)) * f (k+1) := by
  induction P with
  | zero => simp
  | succ P ih =>
    have ha : (∑ i ∈ range P, if i = P then 0 else f (gapBins i P)) =
        ∑ k ∈ range P, f (k+1) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun i hi => ?_
      have hj := mem_range.mp hi
      rw [ite_eq_right (by omega)]
      congr 1; unfold gapBins; omega
    have hb : (∑ i ∈ range P, if P = i then 0 else f (gapBins P i)) =
        ∑ k ∈ range P, f (k+1) := by
      rw [← ha]
      exact sum_congr rfl fun i _ => by rw [gap_flip P i]; exact if_congr eq_comm rfl rfl
    rw [sum_range_succ]
    simp only [sum_range_succ,sum_add_distrib,ite_true,add_zero,ih,ha,hb]
    rw [Nat.cast_succ,sub_self,zero_mul,add_zero,Finset.mul_sum,Finset.mul_sum,
      ← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring

theorem mass_exact (P : ℕ) (ω r δ : ℝ) :
    mass P ω r δ = 2 * ∑ k ∈ range P, ((P:ℝ)-(k+1)) * timePair ω r ((k+1)*δ) ^ 2 := by
  have hh := triangle_count (fun k => timePair ω r ((k:ℝ)*δ) ^ 2) P
  simp only [mass,sample,ite_pow,zero_pow (by decide : 2 ≠ 0),← Fin.val_inj]
  simpa only [← Fin.sum_univ_eq_sum_range,Nat.cast_add,Nat.cast_one] using hh

end HHM
