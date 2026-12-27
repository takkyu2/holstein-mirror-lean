module

public import Mirror.CycleBar
public import Mirror.WardFinite
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Factorization of spatial norms on a periodic rectangular block, with a signed profile along one distinguished axis. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open Plaquette.Crystal HHM.Ground
namespace HHM.RT.Rod
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d R W : ℕ}

variable {j i : Fin n} {w : Fin n → ℕ} {F : Cycle d → ℝ}

def tensor (p : Fin n → Cycle d → ℝ) (x : Grid n d) := ∏ i, p i (x i)

def pattern (j : Fin n) (w : Fin n → ℕ) (F : Cycle d → ℝ) : Fin n → Cycle d → ℝ :=
  fun i => if i = j then F else strip (w i)

def tube (j : Fin n) (w : Fin n → ℕ) (F : Cycle d → ℝ) := tensor (pattern j w F)

def base (j : Fin n) (w : Fin n → ℕ) := ∏ i ∈ univ.erase j, (w i:ℝ)

theorem base_nonneg (j : Fin n) (w : Fin n → ℕ) : 0 ≤ base j w := prod_nonneg fun _ _ => by positivity

theorem separate_axis (j : Fin n) (p : Fin n → Cycle d → ℝ) (x : Grid n d) :
    tensor p x = p j (x j) * ∏ i ∈ univ.erase j, p i (x i) :=
  (mul_prod_erase _ (fun i => p i (x i)) (mem_univ j)).symm

theorem tube_value (j : Fin n) (w : Fin n → ℕ) (F : Cycle d → ℝ) (x : Grid n d) :
    tube j w F x = F (x j) * ∏ i ∈ univ.erase j, strip (w i) (x i) := by
  rw [tube,separate_axis j,pattern,ite_eq_left rfl]
  congr 1
  exact prod_congr rfl fun i hi => by rw [pattern,ite_eq_right (mem_erase.mp hi).1]

theorem cross_mask (j : Fin n) (w : Fin n → ℕ) (F : Cycle d → ℝ) (x : Grid n d) :
    tube j w F x =
      if ∀ i, i ≠ j → (x i).val < w i then F (x j) else 0 := by
  rw [tube_value]
  simp only [strip,prod_boole,mem_erase,mem_univ,and_true,mul_ite,mul_one,mul_zero]

theorem tensor_l1 (p : Fin n → Cycle d → ℝ) :
    ∑ x, |tensor p x| = ∏ i, ∑ y, |p i y| := by
  rw [Fintype.prod_sum (fun i y => |p i y|)]
  simp only [tensor,Finset.abs_prod]

theorem tensor_l2 (p : Fin n → Cycle d → ℝ) :
    squareSum (tensor p) = ∏ i, ∑ y, p i y ^ 2 := by
  rw [Fintype.prod_sum (fun i y => p i y ^ 2)]
  simp only [squareSum,tensor,prod_pow]

theorem tube_l1 (hw : ∀ i, w i ≤ 2*(d+1)) (j : Fin n) (F : Cycle d → ℝ) :
    ∑ x, |tube j w F x| = (∑ y, |F y|)*base j w := by
  rw [tube,tensor_l1,← mul_prod_erase _ _ (mem_univ j)]
  have he : pattern j w F j = F := by simp [pattern]
  rw [he,base]
  congr 1
  exact prod_congr rfl fun i hi => by
    simp only [pattern,ite_eq_right (mem_erase.mp hi).1,strip_abs,strip_sum (hw _)]

theorem tube_l2 (hw : ∀ i, w i ≤ 2*(d+1)) (j : Fin n) (F : Cycle d → ℝ) :
    squareSum (tube j w F) = (∑ y, F y ^ 2)*base j w := by
  rw [tube,tensor_l2,← mul_prod_erase _ _ (mem_univ j)]
  have he : pattern j w F j = F := by simp [pattern]
  rw [he,base]
  congr 1
  exact prod_congr rfl fun i hi => by
    simp only [pattern,ite_eq_right (mem_erase.mp hi).1,strip_sq,strip_sum (hw _)]

end HHM.RT.Rod
