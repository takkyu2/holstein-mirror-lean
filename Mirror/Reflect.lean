module

public import Mirror.Geometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Every cut, including the wrap. The reversal of an axial link
interchanges its two orbital labels. -/
@[expose] public section
noncomputable section
open Finset Plaquette.Crystal
namespace HHM

variable {n d m : ℕ} (i : Fin n) (o : Cycle d) (j : Fin (d+1)) (y : Slice i d)
    (t γ ξ : ℝ) (a b : Fin m)

theorem channel_flip : channel ξ a b = channel ξ b a := by
  simp [channel,eq_comm]

theorem flux (k : Fin n) (hi : i ≠ k) (x : Grid n d) :
    direction i x * direction k (step i x) * direction i (step k x) * direction k x = -1 := by
  rw [transverse,transverse]
  have h₁ : direction i x * direction i x = 1 := symbol_sq _ _
  have h₂ : direction k x * direction k x = 1 := symbol_sq _ _
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with h|h
  · rw [ite_eq_left h,ite_eq_right h.not_gt]
    linear_combination -direction k x ^ 2 * h₁ - h₂
  · rw [ite_eq_right h.not_gt,ite_eq_left h]
    linear_combination -direction k x ^ 2 * h₁ - h₂

theorem face_square : faceSign i j y * faceSign i j y = 1 := by
  simp only [faceSign,mul_mul_mul_comm (_^_) _ (_^_),← mul_pow,neg_mul_neg,one_mul,one_pow,s_sq]

theorem intra_reflect :
    -(faceSign i j y * faceSign i j y) * inside t γ (faceL i o j y) a b =
    inside t γ (faceR i o j y) b a := by
  rw [face_square]
  by_cases h : a = b
  · simp [inside,h]
  · simp [inside,h,Ne.symm h,faceR,faceL,color_flip]

theorem lateral_reflect (k : Trans i) :
    -(faceSign i j y * faceSign i j (step k y)) * link t ξ k.val (faceL i o j y) a b =
      link t ξ k.val (faceR i o j y) a b := by
  have hh : faceSign i j y * faceSign i j (step k y) = s i y * s i (step k y) := by
    rw [faceSign,faceSign,mul_mul_mul_comm,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  rw [hh,link,link,faceL,faceR,← flip_link]
  ring

theorem axial_reflect (l : Fin d) :
    -(faceSign i l.castSucc y * faceSign i l.succ y) * link t ξ i (faceL i o l.castSucc y) a b =
      link t ξ i (faceR i o l.succ y) b a := by
  have hr : faceSign i l.succ y = -faceSign i l.castSucc y := by
    simp [faceSign,pow_succ]
  rw [hr,mul_neg,face_square,neg_neg,one_mul,link,link,faceL,faceR,normal,normal,channel_flip]

theorem first_cut :
    step i (faceR i o 0 y) = faceL i o 0 y ∧
    link t ξ i (faceR i o 0 y) b a = faceSign i 0 y * faceAmp t ξ a b := by
  constructor
  · rw [faceL,faceR,along,behind,in_front]
  rw [link,faceSign,faceR,normal,channel_flip]
  simp [faceAmp,mul_div_assoc,mul_assoc]

theorem second_cut (he : Even d) :
    step i (faceL i o (Fin.last d) y) = faceR i o (Fin.last d) y ∧
    link t ξ i (faceL i o (Fin.last d) y) a b =
      faceSign i (Fin.last d) y * faceAmp t ξ a b := by
  constructor
  · rw [faceL,faceR,along,middle]
  rw [link,faceL,normal,faceSign,Fin.val_last,he.neg_one_pow]
  simp [faceAmp,mul_div_assoc,mul_assoc]

theorem scattering (v : Fin m → ℝ) :
    ∑ a, ∑ b, v a * faceAmp t ξ a b * v b =
      t / Real.sqrt m * ((∑ a, v a)^2 + ξ * ∑ a, v a ^ 2) := by
  have h (a b : Fin m) : v a * faceAmp t ξ a b * v b =
      (t / Real.sqrt m) * (v a * v b + if a = b then ξ * v b ^ 2 else 0) := by
    unfold faceAmp channel
    by_cases hab : a = b
    · rw [hab,ite_eq_left rfl,ite_eq_left rfl]; ring
    · rw [ite_eq_right hab,ite_eq_right hab]; ring
  simp only [h,← Finset.mul_sum,Finset.sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  rw [← Finset.sum_mul,sq]

theorem scattering_pos (ht : 0 < t) (hx : 0 < ξ) (v : Fin m → ℝ) (hv : v ≠ 0) :
    0 < ∑ a, ∑ b, v a * faceAmp t ξ a b * v b := by
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hv
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt r.isLt)
  have hs : 0 < ∑ a, v a ^ 2 := sum_pos' (fun _ _ => sq_nonneg _)
    ⟨r,mem_univ _,sq_pos_of_ne_zero hr⟩
  rw [scattering]
  positivity

theorem scattering_action (v : Fin m → ℝ) :
    ∑ b, faceAmp t ξ a b * v b =
      t / Real.sqrt m * ((∑ b, v b) + ξ*v a) := by
  have h (b : Fin m) : faceAmp t ξ a b * v b =
      (t / Real.sqrt m) * (v b + if a = b then ξ * v b else 0) := by
    unfold faceAmp channel
    split <;> ring
  simp only [h,← Finset.mul_sum,Finset.sum_add_distrib,sum_ite_eq,mem_univ,ite_true]

theorem scattering_top :
    ∑ b, faceAmp t ξ a b = (m + ξ) * t / Real.sqrt m := by
  simpa [mul_comm,mul_div_assoc',div_mul_eq_mul_div] using scattering_action t ξ a (fun _ => 1)

theorem scattering_lower (v : Fin m → ℝ) (hv : ∑ b, v b = 0) :
    ∑ b, faceAmp t ξ a b * v b = (ξ * t / Real.sqrt m) * v a := by
  rw [scattering_action,hv]
  ring

end HHM
