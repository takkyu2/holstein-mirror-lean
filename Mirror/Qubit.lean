module

public import Mirror.Symmetry
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Matrix units on the empty and doubly occupied states with all
oscillator numbers included. Single electrons span the complement. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y z : I}

def label (a : Bool) : Fin 4 := if a then 3 else 0
def qu (K : ℕ) (x : I) (a b : Bool) := tile x (label a) (label b) (1 : Sq (Ph K))

theorem qu_mul (K : ℕ) (x : I) (a b c d : Bool) :
    qu K x a b * qu K x c d = if b=c then qu K x a d else 0 := by
  cases b <;> cases c <;> norm_num [qu,tile_mul,label]

theorem qu_tr (K : ℕ) (x : I) (a b : Bool) : (qu K x a b)ᵀ = qu K x b a := by
  rw [qu,qu,tile_tr,transpose_one]

theorem qu_off (h : x ≠ y) (a b : Bool) : Skip x (qu K y a b) := by
  have hl : Skip x (qu K y true false) := off_tau h false
  have hr : Skip x (qu K y false true) := off_tau h true
  cases a <;> cases b
  · simpa only [qu_mul,ite_true] using hr.mul hl
  · exact hr
  · exact hl
  simpa only [qu_mul,ite_true] using hl.mul hr

theorem qu_comm (h : x ≠ y) (a b c d : Bool) : Commute (qu K x a b) (qu K y c d) :=
  qu_off h.symm a b _ _ _

def evenP (K : ℕ) (x : I) := qu K x false false + qu K x true true

theorem even_proj (K : ℕ) (x : I) : Projection (evenP K x) where
  symm := by simp only [IsSymm,evenP,transpose_add,qu_tr]
  idem := by simp [evenP,Matrix.add_mul,Matrix.mul_add,qu_mul]

theorem even_off (h : x ≠ y) : Skip x (evenP K y) := (qu_off h _ _).add (qu_off h _ _)

theorem even_comm (h : x ≠ y) : Commute (evenP K x) (evenP K y) :=
  ((even_off h.symm) _ _ _).add_right ((even_off h.symm) _ _ _)

theorem even_P (K : ℕ) (x : I) : evenP K x * P x K = P x K := by
  norm_num [evenP,qu,label,P_tile,Matrix.add_mul,Matrix.mul_add,tile_mul]

theorem even_le {μ : Sq (States I K) →ₗ[ℝ] ℝ} (h : Law μ) (x : I) :
    μ (1-evenP K x) ≤ μ (1-P x K) := by
  have he := even_P K x
  have hf := congrArg Matrix.transpose he
  rw [transpose_mul,(even_proj ..).symm.eq,(P_proj ..).symm.eq] at hf
  have hp := h.square (evenP K x - P x K)
  rw [transpose_sub,(even_proj ..).symm.eq,(P_proj ..).symm.eq,sub_mul,mul_sub,mul_sub,he,hf,
    (even_proj ..).idem,(P_proj ..).idem,sub_self,sub_zero,map_sub] at hp
  rw [map_sub,map_sub]; linarith

theorem even_XX (K : ℕ) (x : I) : evenP K x = axisX x K * axisX x K := by
  change _ = (qu K x true false + qu K x false true) * (qu K x true false + qu K x false true)
  simp [evenP,Matrix.add_mul,Matrix.mul_add,qu_mul,add_comm]

theorem even_ZZ (K : ℕ) (x : I) : evenP K x = axisZ x K * axisZ x K := by
  rw [even_XX,axis_2,ZZ]

end HHM.Atom
