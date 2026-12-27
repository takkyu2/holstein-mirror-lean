module

public import Mirror.Track
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The unresolved hopping transition is a sum of two contractions up to the bond norm. No expansion of the spectator electrons is needed. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open scoped Kronecker
namespace HHM.Strand
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}

variable {x y : I} {b : Bool} {s : Finset (Spin I)} {M : Sq (States I K)} {c : ℝ}

def Resolved (M : Sq (States I K)) (L R : Finset (Spin I)) (c : ℝ) :=
  Passive flags polarity (⟨M,L,R,c,reserve L R⟩ : Piece _ _)

structure Fork (s : Finset (Spin I)) (x y : I) (b : Bool) (M : Sq (States I K)) : Prop where
  diff : x ≠ y
  free : Fresh s x
  entries : ∀ v u, M v u ≠ 0 →
    (insert (x,b) s ⊆ flags v) ∧ s ⊆ flags u ∧ Route x y b v u

namespace Fork
variable (h : Fork s x y b M)
include h

omit [Fintype I] in
theorem neighbor (hne : M ≠ 0) : Fresh s y := by
  obtain ⟨v,u,hvu⟩ : ∃ v u, M v u ≠ 0 := by
    by_contra! hh
    exact hne (Matrix.ext hh)
  obtain ⟨hv,hu,_,_,hr⟩ := h.entries v u hvu
  intro a ha
  rcases hr with h|h
  · exact h.2 a (hv (mem_insert_of_mem ha))
  exact h.2 a (hu ha)

theorem forward (hn : ‖M‖ ≤ c) (he : Fresh s y) :
    Resolved (M * mark K (y,b)) (insert (x,b) s) (insert (y,b) s) c := by
  refine ⟨?_,(product_le hn (short (pin_proj flags (y,b)))).trans_eq (mul_one _),rfl,?_⟩
  · simp only [total,sum_insert (h.free b),sum_insert (he b),polarity]
  intro v u hvu
  change (M * mark K (y,b)) v u ≠ 0 at hvu
  rw [mark,pin,mul_diagonal] at hvu
  split at hvu
  · next hue =>
    rw [mul_one] at hvu
    obtain ⟨hv,hu,ho,hx,hr⟩ := h.entries v u hvu
    have hy := (hr.resolve_right (fun h' => h'.2 b hue)).2
    refine ⟨hv,insert_subset hue hu,?_⟩
    rintro ⟨i,a⟩
    by_cases hi : i = x
    · subst i
      have hh : (x,a) ∈ flags v → a = b := fun h' =>
        flags_exclude h' (hv (mem_insert_self ..))
      simp only [hx a,false_and,iff_false,not_and,not_not,mem_insert,Prod.mk.injEq]
      exact fun h' => Or.inl ⟨trivial,hh h'⟩
    by_cases hj : i = y
    · subst i
      have hh : (y,a) ∈ flags u → a = b := fun h' => flags_exclude h' hue
      simp only [hy a,false_and,false_iff,not_and,not_not,mem_insert,Prod.mk.injEq]
      exact fun h' => Or.inl ⟨trivial,hh h'⟩
    simp [hi,hj,ho (i,a) hi hj]
  simp at hvu

theorem backward (hn : ‖M‖ ≤ c) (he : Fresh s y) :
    Resolved ((1-mark K (y,b)) * Mᵀ)ᵀ (insert (y,!b) (insert (x,b) s)) s c := by
  refine ⟨?_,?_,rfl,?_⟩
  · have hn' : (y,!b) ∉ insert (x,b) s := by simp [h.diff.symm,he (!b)]
    simp only [total,sum_insert hn',sum_insert (h.free b),polarity]
    cases b <;> norm_num
  · rw [norm_tr]
    exact (product_le (short (pin_proj flags (y,b)).compl)
      ((norm_tr _).le.trans hn)).trans_eq (one_mul _)
  intro v u hvu
  change ((1-mark K (y,b)) * Mᵀ)ᵀ v u ≠ 0 at hvu
  rw [transpose_apply,sub_mul,one_mul,Matrix.sub_apply,mark,pin,diagonal_mul,
    transpose_apply] at hvu
  split at hvu
  · simp at hvu
  next hue =>
    rw [zero_mul,sub_zero] at hvu
    obtain ⟨hv,hu,ho,hx,hr⟩ := h.entries v u hvu
    obtain ⟨hy,hy'⟩ := hr.resolve_left (fun h' => hue h'.1)
    refine ⟨insert_subset hy hv,hu,?_⟩
    rintro ⟨i,a⟩
    by_cases hi : i = x
    · subst i
      have hh : (x,a) ∈ flags v → a = b := fun h' =>
        flags_exclude h' (hv (mem_insert_self ..))
      simp only [hx a,false_and,iff_false,not_and,not_not,mem_insert,Prod.mk.injEq]
      exact fun h' => Or.inr (Or.inl ⟨trivial,hh h'⟩)
    by_cases hj : i = y
    · subst i
      have hh : (y,a) ∈ flags v → a = (!b) := fun h' => flags_exclude h' hy
      simp only [hy' a,false_and,iff_false,not_and,not_not,mem_insert,Prod.mk.injEq]
      exact fun h' => Or.inl ⟨trivial,hh h'⟩
    simp [hi,hj,ho (i,a) hi hj]

theorem pay (hn : ‖M‖ ≤ c) (A D : Sq (States I K)) (u : ℝ) (hu : 0 ≤ u)
    (hp : ∀ B l r, Resolved B l r c → ‖A * B * D‖ ≤ u*c) :
    ‖A * M * D‖ ≤ u * (2*c) := by
  by_cases hz : M = 0
  · have hc := (norm_nonneg M).trans hn
    rw [hz,mul_zero,zero_mul,norm_zero]
    positivity
  have he := h.neighbor hz
  have ha := hp _ _ _ (h.forward hn he)
  have hb := hp _ _ _ (h.backward hn he)
  have hc := plus_cap ha hb
  rw [← Matrix.add_mul,← Matrix.mul_add,transpose_mul,transpose_transpose,
    transpose_sub,transpose_one,show (mark K (y,b))ᵀ = mark K (y,b) from
      (pin_proj flags (y,b)).symm.eq,← Matrix.mul_add,add_sub_cancel,Matrix.mul_one] at hc
  exact hc.trans_eq (by ring)

end Fork
end HHM.Strand
