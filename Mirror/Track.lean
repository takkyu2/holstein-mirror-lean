module

public import Mirror.Single
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A specified singly occupied output of a hop has exactly two alternatives. It came from the other end, or the hop created two opposite single occupations. -/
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

variable {x y : I} {r : ℝ} {v u : States I K}

def ExchangeAt (x y : I) (a b : Fock (Spin I)) :=
  ∃ q c, (x,q) ∉ c ∧ (y,q) ∉ c ∧ a = insert (x,q) c ∧ b = insert (y,q) c

theorem jump (h : move K r y x v u ≠ 0) : ExchangeAt x y v.1 u.1 := by
  rw [move,Matrix.sum_apply] at h
  obtain ⟨q,_,hq⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.mul_apply] at hq
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero hq
  cases v; cases u; cases a
  simp only [createW,transpose_apply,kronecker_apply,create,of_apply] at ha
  split at ha
  · next hx =>
    split at ha
    · next hy => exact ⟨q,_,hx.1,hy.1,hx.2,hy.2⟩
    simp at ha
  simp at ha

theorem alternatives (h : bond K r x y v u ≠ 0) :
    ExchangeAt x y v.1 u.1 ∨ ExchangeAt y x v.1 u.1 := by
  rw [bond,Matrix.add_apply] at h
  by_cases hn : move K r y x v u = 0
  · rw [hn,add_zero] at h
    exact Or.inr (jump h)
  exact Or.inl (jump hn)

def Route (x y : I) (b : Bool) (v u : States I K) :=
  (∀ z : Spin I, z.1 ≠ x → z.1 ≠ y → (z ∈ flags v ↔ z ∈ flags u)) ∧
  (∀ c, (x,c) ∉ flags u) ∧
  (((y,b) ∈ flags u ∧ ∀ c, (y,c) ∉ flags v) ∨
    ((y,!b) ∈ flags v ∧ ∀ c, (y,c) ∉ flags u))

omit [Fintype I] in
theorem other_site (h : ExchangeAt x y v.1 u.1) (z : Spin I) (hx : z.1 ≠ x)
    (hy : z.1 ≠ y) : z ∈ flags v ↔ z ∈ flags u := by
  obtain ⟨i,c⟩ := z
  obtain ⟨q,p,_,_,hv,hu⟩ := h
  change i ≠ x at hx
  change i ≠ y at hy
  simp [flag_mem,hv,hu,hx,hy]

theorem route (hxy : x ≠ y) (h : bond K r x y v u ≠ 0) {b : Bool}
    (hv : (x,b) ∈ flags v) : Route x y b v u := by
  have hx := hxy.symm
  obtain ha|ha := alternatives h
  · refine ⟨other_site ha,?_⟩
    obtain ⟨q,p,h₁,h₂,h₃,h₄⟩ := ha
    have he : b = q := by
      by_contra hn
      have : (!b) = q := by cases b <;> cases q <;> simp_all
      exact (flag_mem .. |>.mp hv).2 (by simp [h₃,this])
    subst q
    by_cases hh : (y,!b) ∈ p <;>
      cases b <;> simp_all [flag_mem,Bool.forall_bool]
  refine ⟨fun z hi hj => other_site ha z hj hi,?_⟩
  obtain ⟨q,p,h₁,h₂,h₃,h₄⟩ := ha
  have he : (!b) = q := by
    by_contra hn
    have : b = q := by cases b <;> cases q <;> simp_all
    have hm := (flag_mem .. |>.mp hv).1
    simp [h₃,hxy,this,h₂] at hm
  subst q
  by_cases hh : (y,b) ∈ p <;>
    cases b <;> simp_all [flag_mem,Bool.forall_bool]

end HHM.Strand
