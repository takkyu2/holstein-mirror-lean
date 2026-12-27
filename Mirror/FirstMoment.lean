module

public import Mirror.Pack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The unweighted first moment of the sampled kernel, without
a loss proportional to the length of the time window. -/
@[expose] public section
noncomputable section
open Finset Real Plaquette Plaquette.Local Plaquette.Crystal
namespace HHM.Test
variable {m N P : ℕ} {ω r δ : ℝ}

theorem first_total (ω r : ℝ) (P : ℕ) (hd : 0 < δ) :
    δ * (∑ i : Fin P, ∑ j, sample ω r δ i j) ≤ 4*P := by
  have hh := triangle_count (fun k => timePair ω r ((k:ℝ)*δ)) P
  simp only [← Fin.sum_univ_eq_sum_range,Nat.cast_add,Nat.cast_one] at hh
  simp only [sample,← Fin.val_inj]
  rw [hh,mul_left_comm,Finset.mul_sum]
  let f (k : ℕ) := exp (-(k*δ)/2)
  have ht (k : ℕ) : δ * timePair ω r ((k+1)*δ) ≤ 2*(f k-f (k+1)) := by
    have hx : timePair ω r ((k+1)*δ) ≤ f (k+1) := by
      simp only [f,timePair,Nat.cast_succ]
      exact exp_le_exp.mpr (sub_le_self _ (by positivity))
    have hp : f (k+1) * exp (δ/2) = f k := by
      simp only [f,← exp_add,Nat.cast_succ]; congr 1; ring
    have hu := mul_le_mul_of_nonneg_left (add_one_le_exp (δ/2))
      (show 0 ≤ f (k+1) from (exp_pos _).le)
    rw [hp] at hu
    linarith only [hu,mul_le_mul_of_nonneg_left hx hd.le]
  have he (k : ℕ) :
      δ * ((P-(k+1)) * timePair ω r ((k+1)*δ)) ≤ (P:ℝ) * (2 * (f k-f (k+1))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ht k) (Nat.cast_nonneg _))
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity))
      (mul_nonneg hd.le (time_pos ..).le)
  have hs := sum_le_sum (s:=range P) (fun k _ => he k)
  conv_rhs at hs => rw [← Finset.mul_sum,← Finset.mul_sum,sum_range_sub',
    show f 0 = 1 by simp [f]]
  rw [← Fin.sum_univ_eq_sum_range] at hs
  linarith only [hs, mul_nonneg (Nat.cast_nonneg (α:=ℝ) P) (show 0 ≤ f P from (exp_pos _).le)]

theorem first_mass (hs : Sampled ω r P δ) :
    (∑ i : Fin P, ∑ j, sample ω r δ i j) ≤ 48*mass P ω r δ := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs.fine)
  linarith only [mul_le_mul_of_nonneg_left (first_total ω r P hs.fine) hs.fine.le,
    hs.covers,hs.large]

theorem absolute {X : Type} [Fintype X] (f : X → ℝ) (m N P : ℕ) (ω r δ : ℝ) :
    (∑ j, |weight (filterWeight (N:=N) (P:=P) m ω r δ) f j|) =
      ∑ x, ∑ _ : Fin N, ∑ a : Ink P, |f x * ink m ω r δ a / N| := by
  simp only [Fintype.sum_prod_type,weight,filterWeight]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => sum_congr rfl fun u _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · refine sum_congr rfl fun v _ => ?_
    simp only [ite_true,ink,scale,divisor,div_eq_mul_inv,_root_.mul_inv_rev]
    congr 1; ring
  intro j _ hj
  simp [hj.symm]


theorem ink_sum (hm : 0 < m) (hs : Sampled ω r P δ) :
    ∑ a : Ink P, |ink m ω r δ a| ≤ 48/m := by
  have hu : 0 < scale m P ω r δ := by
    have := hs.mass_pos; unfold scale; positivity
  have he (a : Ink P) : |ink m ω r δ a| = sample ω r δ a.2.1 a.2.2 / scale m P ω r δ := by
    have h : |polarity a.1| = 1 := by unfold polarity; split <;> norm_num
    have hx (i j : Fin P) : 0 ≤ sample ω r δ i j := by
      unfold sample; split
      · exact le_rfl
      exact (time_pos ..).le
    rw [ink,abs_div,abs_mul,h,one_mul,abs_of_pos hu,abs_of_nonneg (hx ..)]
  simp only [he,Fintype.sum_prod_type,← Finset.sum_div,sum_const,card_univ,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_ofNat]
  rw [div_le_div_iff₀ hu (by positivity),scale]
  linarith only [mul_le_mul_of_nonneg_right (first_mass hs) (Nat.cast_nonneg (α:=ℝ) m)]

theorem weight_sum {X : Type} [Fintype X] (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hh : ∑ x, f x = 1) (hm : 0 < m) (hn : 0 < N) (hs : Sampled ω r P δ) :
    ∑ i, |weight (filterWeight (N:=N) (P:=P) m ω r δ) f i| ≤ 48/m := by
  rw [absolute]
  simp only [abs_div,abs_mul,abs_of_nonneg (hf _),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N),
    ← Finset.sum_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have he (x : ℝ) : ((N:ℝ)*x)/N = x := by field_simp
  simp only [← Finset.mul_sum,← Finset.sum_mul,hh,one_mul]
  rw [he]
  exact ink_sum hm hs

end HHM.Test
