module

public import Mirror.Mesh
public import Mirror.Reset
import Mathlib.Tactic.Module

/-! Identification of the simple graph with the original hopping sums. -/
@[expose] public section
noncomputable section
open Finset Matrix Plaquette Plaquette.Tensor Plaquette.Crystal
namespace HHM
variable {n d m K : ℕ} {γ ξ ω r t : ℝ}

theorem tri_sum {A : Type} [AddCommMonoid A] (F : Fin m → Fin m → A) :
    ∑ p : Triangle m, F p.val.1 p.val.2 = ∑ i, ∑ j, if i < j then F i j else 0 := by
  have he := Finset.sum_subtype (F:=inferInstanceAs (Fintype (Triangle m)))
    (p:=fun p : Fin m × Fin m => p.1 < p.2)
    (univ.filter (fun p => p.1 < p.2)) (fun _ => by simp) (fun p => F p.1 p.2)
  rw [sum_filter,Fintype.sum_prod_type] at he
  exact he.symm

theorem tri_twice {A : Type} [AddCommMonoid A] (F : Fin m → Fin m → A)
    (hs : ∀ i j, F i j = F j i) (hz : ∀ i, F i i = 0) :
    (∑ p : Triangle m, F p.val.1 p.val.2) + (∑ p : Triangle m, F p.val.1 p.val.2) =
      ∑ i, ∑ j, F i j := by
  let U (i j : Fin m) := if i < j then F i j else 0
  have he : (∑ j, ∑ i, U i j) = ∑ i, ∑ j, U i j := sum_comm
  rw [tri_sum]
  change (∑ i, ∑ j, U i j) + _ = _
  conv_lhs => lhs; rw [← he]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|rfl|h
  · simp [U,h,h.not_gt]
  · simp [U,hz]
  simp [U,h,h.not_gt,hs j i]

theorem half_tri {A : Type} [AddCommGroup A] [Module ℝ A] (F : Fin m → Fin m → A)
    (hs : ∀ i j, F i j = F j i) (hz : ∀ i, F i i = 0) :
    ∑ p : Triangle m, F p.val.1 p.val.2 = ∑ i, ∑ j, (1/2:ℝ) • F i j := by
  simp only [← Finset.smul_sum,← tri_twice F hs hz]
  module

namespace Arc

theorem unfold_in (h : Shape n d m γ ξ) (K : ℕ) (r t : ℝ) (x : Grid n d) :
    t • ∑ p, (net h).T K r (.inl (x,p)) =
      -(∑ a, ∑ b, (inside t γ x a b / 2) • bond K r (x,a) (x,b)) := by
  let F (a b : Fin m) := inside 1 γ x a b • bond K r (x,a) (x,b)
  have he : ∀ a b, F a b = F b a := by
    intro a b
    unfold F
    rw [bond_swap]
    simp only [inside,eq_comm]
  have hz (a : Fin m) : F a a = 0 := by simp [F,inside]
  have hh (p : Triangle m) : (net h).T K r (.inl (x,p)) = -F p.val.1 p.val.2 := by
    simp only [Net.T,net,strength,src,dst,F,neg_smul]
  simp only [hh,sum_neg_distrib,smul_neg,half_tri F he hz,Finset.smul_sum]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [F,smul_smul,inside]
  split <;> congr 1 <;> ring

theorem unfold_out (h : Shape n d m γ ξ) (K : ℕ) (r t : ℝ) (i : Fin n) (x : Grid n d) :
    t • ∑ p, (net h).T K r (.inr (i,x,p)) = -links m K r t ξ i x := by
  simp only [links,Net.T,net,Fintype.sum_prod_type,strength,src,dst,neg_smul,
    sum_neg_distrib,smul_neg,Finset.smul_sum,smul_smul]
  congr 1
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [link,link]; congr 1; ring

theorem identity (h : Shape n d m γ ξ) (K : ℕ) (ω r t : ℝ) :
    (net h).full K ω r t = ham n d m K ω r t γ ξ := by
  rw [Net.full,Fintype.sum_sum_type,smul_add,
    Fintype.sum_prod_type (fun z => (net h).T K r (.inl z)),
    Fintype.sum_prod_type (fun z => (net h).T K r (.inr z))]
  have hu (i : Fin n) :
      t • ∑ z, (net h).T K r (.inr (i,z)) = -(∑ x, links m K r t ξ i x) := by
    rw [Fintype.sum_prod_type,Finset.smul_sum]
    simp only [unfold_out,sum_neg_distrib]
  conv_lhs => rhs; rhs; rw [Finset.smul_sum]
  rw [Finset.smul_sum]
  simp only [hu]
  simp only [unfold_in,Net.base,Site,Fintype.sum_prod_type,ham,localSum,sum_sub_distrib,
    sum_neg_distrib]
  abel

end Arc

theorem Shape.ready (h : Shape n d m γ ξ) (hw : 1 ≤ ω) (hr : r^2*ω = 1)
    (hk : Atom.Accurate K ω r) (ht : |t| ≤ 10^(-50:ℤ)) :
    Test.Ready ω r (ham n d m K ω r t γ ξ) Test.site := by
  refine ⟨hw,hr,hk,?_,fun _ _ _ e => congrArg Prod.snd e,h.pos,h.cap⟩
  rw [← Arc.identity h]
  exact (Arc.net h).clean K ω r t ht

end HHM
