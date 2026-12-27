module

public import Mirror.Sparse
public import Plaquette.Vector
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The aligned trial is constructed in the actual Fock space without
selecting an ordering of the sites. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

open Plaquette.Beads

def setX (x : I) (i : Fin 4) (n : Ph K) :=
  u x 0 i 0 n + u x 3 i 0 n

theorem setX_P (x : I) (i : Fin 4) (n : Ph K) :
    Atom.P x K * setX x i n = setX x i n := by
  norm_num [Atom.P,setX,Matrix.add_mul,Matrix.mul_add,u_mul]

theorem setX_X (x : I) (i : Fin 4) (n : Ph K) :
    axisX x K * setX x i n = setX x i n := by
  norm_num [axisX,τ,setX,u,Matrix.add_mul,Matrix.mul_add,tile_mul]
  exact add_comm _ _

theorem setX_survive (x : I) {v : States I K → ℝ} (hv : v ≠ 0) :
    ∃ i n, setX x i n *ᵥ v ≠ 0 := by
  by_contra! hh
  have he (i : Fin 4) (n : Ph K) : u x i i n n *ᵥ v = 0 := by
    have hl : u x i 0 n 0 * setX x i n = u x i i n n := by
      norm_num [setX,Matrix.mul_add,u_mul]
    rw [← hl,← mulVec_mulVec,hh,mulVec_zero]
  have hw := congrArg (fun A => A *ᵥ v) (u_sum x K)
  simp only [sum_mulVec,he,sum_const_zero,one_mulVec] at hw
  exact hv hw.symm

theorem trial_vec (K : ℕ) (s : Finset I) :
    ∃ v : States I K → ℝ, v ≠ 0 ∧
      ∀ i ∈ s, Atom.P i K *ᵥ v = v ∧ axisX i K *ᵥ v = v := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨v,hv,hs⟩ := ih
    obtain ⟨i,n,hn⟩ := setX_survive x hv
    refine ⟨_,hn,?_⟩
    intro j hj
    rw [mem_insert] at hj
    rcases hj with rfl | hj
    · rw [mulVec_mulVec,mulVec_mulVec,setX_P,setX_X]
      exact ⟨rfl,rfl⟩
    have h : x ≠ j := fun he => hx (he.symm ▸ hj)
    have hp : Commute (Atom.P j K) (setX x i n) :=
      (off_P h ..).add_right (off_P h ..)
    have hu : Commute (axisX j K) (setX x i n) :=
      (off_X h ..).add_right (off_X h ..)
    rw [mulVec_mulVec,mulVec_mulVec,hp.eq,hu.eq,← mulVec_mulVec,← mulVec_mulVec,
      (hs j hj).1,(hs j hj).2]
    exact ⟨rfl,rfl⟩

structure Aligned (μ : Sq (States I K) →ₗ[ℝ] ℝ) : Prop where
  vac : ∀ i A, μ (A * Atom.P i K) = μ A
  along : ∀ i A, μ (A * axisX i K) = μ A

theorem trial (I : Type) [Fintype I] [DecidableEq I] (K : ℕ) :
    ∃ μ : Sq (States I K) →ₗ[ℝ] ℝ, Law μ ∧ Aligned μ := by
  obtain ⟨v,hv,hs⟩ := trial_vec K (univ : Finset I)
  refine ⟨_,vector_law hv,?_,?_⟩
  · intro i A
    simp only [vector,line,LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,
      ← mulVec_mulVec,(hs i (mem_univ _)).1]
  intro i A
  simp only [vector,line,LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,
    ← mulVec_mulVec,(hs i (mem_univ _)).2]

end HHM.System
