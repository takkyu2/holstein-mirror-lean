module

public import Mirror.Bell
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The sum of twice the Bell projectors at a star of degree D is
bounded by D+1, including all single-electron sectors. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y z : I}

theorem bell_off (h₁ : x ≠ z) (h₂ : y ≠ z) : Skip z (bell K x y) := by
  have hh (a b : Bool) : Skip z (bUnit K x y a b) :=
    (qu_off h₁.symm _ _).mul (qu_off h₂.symm _ _)
  exact (((hh _ _).add (hh _ _)).add (hh _ _)).add (hh _ _)

theorem bell_middle (K : ℕ) (h : x ≠ y) (h₁ : x ≠ z) (h₂ : y ≠ z) (a b : Bool) :
    bell K x y * bUnit K x z a b * bell K x y =
      if a = b then bell K x y * qu K z (!a) (!b) else 0 := by
  have hc : Commute (bell K x y) (qu K z (!a) (!b)) := bell_off h₁ h₂ _ _ _
  rw [bUnit,← Matrix.mul_assoc,Matrix.mul_assoc _ (qu K z _ _),hc.symm.eq,
    ← Matrix.mul_assoc,bell_center K h]
  split <;> simp

theorem bell_triple (K : ℕ) (h : x ≠ y) (h₁ : x ≠ z) (h₂ : y ≠ z) :
    bell K x y * bell K x z * bell K x y = bell K x y * evenP K z := by
  conv_lhs => lhs; rhs; unfold bell
  simp only [mul_add,add_mul,bell_middle K h h₁ h₂]
  simp [evenP,mul_add,add_comm]

variable {μ : Sq (States I K) →ₗ[ℝ] ℝ} (hk : Law μ)
include hk

theorem bell_drop (h : x ≠ y) (h₁ : x ≠ z) (h₂ : y ≠ z) :
    μ (bell K x y * bell K x z * bell K x y) ≤ μ (bell K x y) := by
  have hp := (even_proj K z).compl
  have hh := hk.square ((1 - evenP K z) * bell K x y)
  have hc : Commute (bell K x y) (1-evenP K z) :=
    (Commute.one_right _).sub_right (((bell_off h₁ h₂) _ _ _).add_right
      ((bell_off h₁ h₂) _ _ _))
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (1-evenP K z)ᵀ,hp.square,
    bell_tr K h,← hc.eq,← Matrix.mul_assoc,bell_sq K h,Matrix.smul_mul,map_smul,
    smul_eq_mul,mul_sub,mul_one,map_sub] at hh
  rw [bell_triple K h h₁ h₂]
  linarith only [hh]

theorem splitting {A B : Sq (States I K)} (ha : Aᵀ = A) (hb : Bᵀ = B)
    (hs : B*B = (2:ℝ) • B) (hc : μ (A*B*A) ≤ μ A) :
    2 * μ (A*B) ≤ μ A + μ B := by
  have hu := hk.square (B*A-B)
  have he := hk.swap A B
  rw [ha,hb] at he
  rw [transpose_sub,transpose_mul,hb,ha,sub_mul,mul_sub,mul_sub,
    ← Matrix.mul_assoc,Matrix.mul_assoc A,
    ← Matrix.mul_assoc B B,hs,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul] at hu
  simp only [map_sub,map_smul,smul_eq_mul,← he] at hu
  linarith only [hu,hc]


variable {α : Type} [Fintype α] [DecidableEq α]

theorem star_bound (A : α → Sq (States I K)) (ha : ∀ i, (A i)ᵀ = A i)
    (hs : ∀ i, A i * A i = (2:ℝ) • A i)
    (hh : ∀ i j, i ≠ j → 2 * μ (A i * A j) ≤ μ (A i) + μ (A j)) :
    (∑ i, μ (A i)) ≤ (Fintype.card α:ℝ) + 1 := by
  have ht (i j : α) :
      2 * μ (A i * A j) ≤ μ (A i) + μ (A j) + (if i=j then 2*μ (A i) else 0) := by
    by_cases h : i = j
    · subst j; rw [ite_eq_left rfl,hs,map_smul,smul_eq_mul]; exact le_of_eq (by ring)
    · rw [ite_eq_right h,add_zero]; exact hh i j h
  have he := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => ht i j
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← Finset.mul_sum,
    sum_ite_eq,mem_univ,ite_true] at he
  have hu := hk.cauchy_sq 1 (∑ i, A i)
  rw [transpose_one,one_mul,one_mul,hk.one,one_mul,transpose_sum] at hu
  simp only [ha,Matrix.sum_mul,Matrix.mul_sum,map_sum] at hu
  rw [sum_comm] at hu
  by_contra! hn
  have hp := mul_lt_mul_of_pos_right hn (show 0 < ∑ i, μ (A i) by
    linarith only [hn,Nat.cast_nonneg (α := ℝ) (Fintype.card α)])
  linarith only [he,hu,hp]


theorem bell_star (i : I) (j : α → I) (h : Function.Injective j) (hne : ∀ a, i ≠ j a) :
    (∑ a, μ (bell K i (j a))) ≤ (Fintype.card α:ℝ) + 1 :=
  star_bound hk _ (fun a => bell_tr K (hne a)) (fun a => bell_sq K (hne a))
    (fun a b hab => splitting hk (bell_tr K (hne a)) (bell_tr K (hne b)) (bell_sq K (hne b))
      (bell_drop hk (hne a) (hne b) (h.ne hab)))

end HHM.Atom
