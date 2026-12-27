module

public import Mirror.TripleLimit
public import Mirror.Thread
public import Mirror.Blocks
public import Plaquette.Facet
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Particle–hole conjugation reverses a directed hop on the right.
Complex conjugation reverses the phase by exactly the same amount. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator ComplexConjugate
namespace HHM.Transverse
set_option synthInstance.maxSize 8192

open Plaquette.Crystal

theorem bar_phase (p x : ℝ) : conj (phase p x) = phase (-p) x := by
  simp [phase,← Complex.exp_conj]

theorem bar_tilt {I : Type} (A : Sq I) (x : ℝ) : bar (Wind.tilt A x) = Wind.tilt Aᵀ x := by
  ext i j
  simp only [bar_apply,Wind.tilt,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_add,map_mul,map_sub,
    map_one,liftR_apply,Complex.conj_ofReal,bar_phase,neg_neg,transpose_transpose,add_comm]

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    (s : Signed (I × I) J)

theorem pad_tilt (A : Sq I) (x : ℝ) :
    s.pushC (Wind.tilt A x ⊗ₖ (1 : CM I)) = Wind.tilt (s.push (A ⊗ₖ 1)) x := by
  simp only [Wind.tilt,add_kronecker,smul_kronecker,← liftR_one,← real_kron,
    map_add,map_smul,Signed.real,← Signed.push_transpose,← kroneckerMap_transpose,transpose_one]

theorem other_tilt (A : Sq I) (x : ℝ) :
    s.pushC ((1 : CM I) ⊗ₖ bar (Wind.tilt A x)) = Wind.tilt (s.push ((1:Sq I) ⊗ₖ A))ᵀ x := by
  rw [bar_tilt]
  simp only [Wind.tilt,kronecker_add,kronecker_smul,← liftR_one,← real_kron,
    map_add,map_smul,Signed.real,← Signed.push_transpose,← kroneckerMap_transpose,transpose_one]

variable {n d : ℕ} (a : Fin n) (b : Cycle d) (m K : ℕ) (r t ξ : ℝ)
open Axis (leftHalf rightHalf left_at right_at sign_at signs foldBox faceL_side faceR_side)

def parallel (k : Trans a) (v : Half a d) : Sq (States (Axis.Half a d m) K) :=
  ∑ i, ∑ j, link t ξ k.val (faceL a b v.1 v.2) i j •
    move K r (v.1,v.2,i) (v.1,step k v.2,j)

theorem left_parallel (k : Trans a) (v : Half a d) :
    leftHalf a b m K (parallel a b m K r t ξ k v) =
    directed m K r t ξ k.val (cells a b false v) := by
  simp only [parallel,leftHalf,map_sum,map_smul,putL_move,left_at,directed]
  change _ = ∑ i, ∑ j, link t ξ k.val (faceL a b v.1 v.2) i j • move K r
    (faceL a b v.1 v.2,i) (step k.val (faceL a b v.1 v.2),j)
  rw [faceL_side]

theorem right_parallel (k : Trans a) (v : Half a d) :
    (rightHalf a b m K (parallel a b m K r t ξ k v))ᵀ =
    directed m K r t ξ k.val (cells a b true v) := by
  change _ = ∑ i, ∑ j, link t ξ k.val (faceR a b v.1 v.2) i j • move K r
    (faceR a b v.1 v.2,i) (step k.val (faceR a b v.1 v.2),j)
  simp only [parallel,rightHalf,map_sum,map_smul,faceR_side,transpose_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hn : (v.1,v.2,i) ≠ (v.1,step k v.2,j) := by simp [(step_ne k v.2).symm]
  rw [putR_move _ _ _ _ hn,sign_at,sign_at,right_at,right_at,smul_smul,mul_comm,
    lateral_reflect,transpose_smul,move_T]

end HHM.Transverse
