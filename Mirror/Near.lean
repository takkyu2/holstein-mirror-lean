module

public import Mirror.Pack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Contact intervals and pairs too close to admit a one-block buffer.
Their fraction is bounded on the time circle, including the wrap. -/
@[expose] public section
noncomputable section
open Finset Matrix Plaquette Plaquette.Tensor Plaquette.Local Plaquette.Crystal
open Plaquette.Lattice.Time
namespace HHM.Test
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 500000
variable {X I : Type} [Fintype I] [DecidableEq I] {N P K m : ℕ}
    {ω r δ : ℝ}

theorem ink_cap (hm : 0 < m) (hs : Sampled ω r P δ) :
    ∑ a : Ink P, |ink m ω r δ a| ≤ 12*span := by
  have hr := span_pos
  have hp := hs.mass_pos
  have hd := hs.fine
  have hu : 0 < scale m P ω r δ := by unfold scale; positivity
  have hw (i j : Fin P) : |sample ω r δ i j| ≤ 1 := by
    unfold sample
    split
    · simp
    rw [abs_of_pos (time_pos ..)]
    exact time_le_one _ _ (by positivity)
  have he (a : Ink P) : |ink m ω r δ a| ≤ 1 / scale m P ω r δ := by
    have h : |polarity a.1| = 1 := by unfold polarity; split <;> norm_num
    rw [ink,abs_div,abs_mul,h,one_mul,abs_of_pos hu]
    exact div_le_div_of_nonneg_right (hw ..) hu.le
  refine le_trans (sum_le_sum (fun i _ => he i)) ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hu]
  simp only [Ink,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,
    scale]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  have hl : span ≤ 12*((m:ℝ)*(δ^2 * mass P ω r δ)) := by
    have h := le_mul_of_one_le_left (by positivity : 0 ≤ δ^2*mass P ω r δ)
      (by exact_mod_cast hm : (1:ℝ) ≤ m)
    linarith only [hs.large,h]
  have hr' := congrArg (· ^ 2) hs.covers
  linarith only [mul_le_mul_of_nonneg_left hl hr.le,hr']

def contactFee (m : ℕ) := (12*span)^2 * Real.exp (4*m)

theorem piece_bound (hm : 0 < m) (hs : Sampled ω r P δ)
    (H : Sq (States I K)) (hH : H.IsSymm) (β : ℝ) (hb : N*span ≤ β)
    (σ : X → Fin m → I) (x y : X) (i j : Fin N) :
    |piece m N P ω r δ H β σ x y i j| ≤ contactFee m := by
  let c := ink (P:=P) m ω r δ
  have hi := ink_cap hm hs
  have he : 0 ≤ ∑ a, |c a| := sum_nonneg (fun _ _ => abs_nonneg _)
  unfold piece
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he hi 2) (Real.exp_pos (4*m)).le
  refine le_trans ?_ h
  rw [sq,Finset.sum_mul,Finset.sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun b _ => ?_)
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (entry_cap H (train N P) β δ r σ hH (train_unique ..)
    train_at (allotted hs hb) hs.fine.le _ _) (by positivity)

def apart (i j : Fin N) := 2 ≤ gapBins i.val j.val ∧ gapBins i.val j.val + 2 ≤ N

open Classical in
theorem contact_count (i : Fin N) :
    (univ.filter (fun j => ¬ apart i j)).card ≤ 5 := by
  let close : Finset ℕ := {i.val, i.val+1, i.val-1, 0, N-1}
  have h : (univ.filter (fun j => ¬ apart i j)).image Fin.val ⊆ close := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have hh := (mem_filter.mp hj).2
    simp only [close,mem_insert,mem_singleton]
    unfold apart gapBins at hh
    omega
  rw [← card_image_of_injective _ Fin.val_injective]
  refine (card_le_card h).trans ?_
  unfold close
  exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
    (Nat.succ_le_succ ((card_insert_le ..).trans
      (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))))))


theorem average_cap {X Y : Fin N → Fin N → ℝ} {a c : ℝ}
    (hN : 0 < N) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (near : ∀ i j, |X i j - Y i j| ≤ c)
    (far : ∀ i j, apart i j → |X i j - Y i j| ≤ a) :
    |Lag.mean N X - Lag.mean N Y| ≤ a + 5*c/N := by
  classical
  have hr (i : Fin N) : |∑ j, (X i j - Y i j)| ≤ N*a+5*c := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hf (j : Fin N) :
        |X i j - Y i j| ≤ a + if ¬ apart i j then c else 0 := by
      split
      · exact (near i j).trans (le_add_of_nonneg_left ha)
      · next h => rw [add_zero]; exact far i j (not_not.mp h)
    refine (sum_le_sum (fun j _ => hf j)).trans ?_
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_filter,
      sum_const,nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast contact_count i) hc)
  rw [Lag.mean,Lag.mean,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<(N:ℝ)^2),
    div_le_iff₀ (by positivity)]
  simp only [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hr i)).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by field_simp)

end HHM.Test
