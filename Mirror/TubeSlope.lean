module

public import Mirror.ClockLine
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! First differences of a rectangular test, resolved into the longitudinal direction and its transverse edges. -/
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

def increment (F : Cycle d → ℝ) (x : Cycle d) := F (x+1) - F x

theorem axis_grad (j : Fin n) (W : ℕ) (F : Cycle d → ℝ) :
    grad (slab j W F) j = slab j W (increment F) := by
  funext x
  rw [grad,slab,slab,tube_value,tube_value,tube_value,increment,sub_mul]
  have ht : step j x j = x j+1 := by simp [step]
  rw [ht]
  congr 2
  exact prod_congr rfl fun i hi => by rw [step,ite_eq_right (mem_erase.mp hi).1]

theorem slope_tensor (p : Fin n → Cycle d → ℝ) (i : Fin n) :
    grad (tensor p) i = tensor (Function.update p i (increment (p i))) := by
  funext x
  rw [grad,separate_axis i,separate_axis i,separate_axis i,Function.update_self,increment]
  have he : (∏ a ∈ univ.erase i, p a (step i x a)) = ∏ a ∈ univ.erase i, p a (x a) :=
    prod_congr rfl fun a ha => by rw [step,ite_eq_right (mem_erase.mp ha).1]
  have hh : (∏ a ∈ univ.erase i, Function.update p i (increment (p i)) a (x a)) =
      ∏ a ∈ univ.erase i, p a (x a) :=
    prod_congr rfl fun a ha => by rw [Function.update_of_ne (mem_erase.mp ha).1]
  rw [he,hh,step,ite_eq_left rfl,sub_mul]

theorem slope_l1 (p : Fin n → Cycle d → ℝ) (i : Fin n) :
    (∑ x, |grad (tensor p) i x|) * (∑ t, |p i t|) =
      slope (p i) * ∑ x, |tensor p x| := by
  rw [slope_tensor,tensor_l1,tensor_l1,← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ (fun j => ∑ t, |p j t|) (mem_univ i),Function.update_self]
  rw [mul_assoc,mul_comm _ (∑ t, |p i t|)]
  have hh : (∏ a ∈ univ.erase i, ∑ t, |Function.update p i (increment (p i)) a t|) =
      ∏ a ∈ univ.erase i, ∑ t, |p a t| :=
    prod_congr rfl fun a ha => by rw [Function.update_of_ne (mem_erase.mp ha).1]
  rw [hh]; rfl

theorem cross_change {i j : Fin n} (hi : i ≠ j) (hw : W ≤ 2*(d+1)) (F : Cycle d → ℝ) :
    (∑ x, |grad (slab j W F) i x|) * W ≤ 2 * ∑ x, |slab j W F x| := by
  have he := slope_l1 (pattern j (fun _ => W) F) i
  have hv : pattern j (fun _ => W) F i = strip W := by rw [pattern,ite_eq_right hi]
  rw [hv] at he
  simp only [strip_abs,strip_sum hw] at he
  exact he.le.trans (mul_le_mul_of_nonneg_right (strip_change hw)
    (sum_nonneg fun _ _ => abs_nonneg _))

theorem longitudinal (j : Fin n) (hr : 4*R ≤ 2*(d+1)) (hw : W ≤ 2*(d+1)) :
    (∑ x, |grad (trial j d R W) j x|) = 4*R*breadth n W ∧
      squareSum (grad (trial j d R W) j) = 4*R*breadth n W := by
  rw [trial,axis_grad,slab_l1 hw,slab_l2 hw]
  exact ⟨congrArg (· * breadth n W) (crest_l1 hr),congrArg (· * breadth n W) (crest_l2 hr)⟩

theorem longitudinal_change (j : Fin n) (hr : 4*R ≤ 2*(d+1)) (hw : W ≤ 2*(d+1)) :
    (∑ x, |grad (grad (trial j d R W) j) j x|) ≤ 8 * breadth n W := by
  rw [trial,axis_grad,axis_grad,slab_l1 hw]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold breadth; positivity)
  simp only [increment,diff_bipolar]
  have he : (∑ x : Cycle d, |crest R (x+1+1)-crest R (x+1)|) = slope (crest R (d:=d)) :=
    Equiv.sum_comp (Equiv.addRight 1) (fun x : Cycle d => |crest R (x+1)-crest R x|)
  rw [he]; exact crest_change (by omega)

end HHM.RT.Rod
