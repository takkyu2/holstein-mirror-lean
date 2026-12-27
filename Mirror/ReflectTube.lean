module

public import Mirror.BoxProduct
public import Mirror.SideWindow
public import Mirror.Slab
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Doubling an interval normal to a reflection plane does not decrease the quadratic response per transverse site, even for signed longitudinal profiles. -/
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

open Crystal.Layer
variable {j i : Fin n} {w : Fin n → ℕ} {F : Cycle d → ℝ}
  {Q : (Grid n d → ℝ) → ℝ}

def faceValue (i j : Fin n) (w : Fin n → ℕ) (F : Cycle d → ℝ) (b : Half i d) :=
  ∏ k ∈ univ.erase i, pattern j w F k (cell i 0 b.2 k)

theorem face_eq (hij : i ≠ j) (w : Fin n → ℕ) (F : Cycle d → ℝ) (b : Half i d)
    (z : Cycle d) (W : ℕ) :
    tube j (Function.update w i W) F (cell i z b.2) = strip W z * faceValue i j w F b := by
  rw [tube,separate_axis i,cell_ax]
  have he : pattern j (Function.update w i W) F i = strip W := by simp [pattern,hij]
  rw [he,faceValue]
  congr 1
  refine prod_congr rfl fun k hk => ?_
  have hn := (mem_erase.mp hk).1
  rw [cell_idx _ _ _ hn,cell_idx _ _ _ hn,pattern,pattern,Function.update_of_ne hn]

theorem mirror_step (hij : i ≠ j) (w : Fin n → ℕ) (F : Cycle d → ℝ) (hw : W ≤ d+1) :
    let f := tube j (Function.update w i W) F
    let g := tube j (Function.update w i (2*W)) F
    Opposed i (W:Cycle d) (g-f) f := by
  intro f g
  have hf (b : Half i d) : f (cells i W false b) = 0 := by
    change tube _ _ _ (cell i (ahead (W:Cycle d) b.1) b.2) = _
    rw [face_eq hij w F b,side_l hw,zero_mul]
  refine ⟨funext fun b => ?_,funext fun b => ?_,funext hf⟩
  · change g (cells i W false b) - f (cells i W false b) = f (cells i W true b)
    rw [hf,sub_zero]
    unfold f g
    simp only [cells,Bool.false_eq_true,ite_false,ite_true,face_eq hij w F b,side_eq hw]
  change g (cells i W true b) - f (cells i W true b) = 0
  unfold f g
  simp only [cells,ite_true,face_eq hij w F b,side_r hw,sub_self]

theorem double_strip (hq : Reflections Q) (hij : i ≠ j) (w : Fin n → ℕ)
    (F : Cycle d → ℝ) (hw : W ≤ d+1) :
    2 * Q (tube j (Function.update w i W) F) ≤
      Q (tube j (Function.update w i (2*W)) F) := by
  let f := tube j (Function.update w i W) F
  let g := tube j (Function.update w i (2*W)) F
  have ho : Opposed i (W:Cycle d) (g-f) f := mirror_step hij w F hw
  have hh := hq.turn _ _ _ _ ho.exchange
  have ht := hq.plus (g-f) f
  rw [sub_add_cancel] at ht
  change 2*Q f ≤ Q g
  linarith only [hh,ht,hq.pos _ _ _ _ ho]

end HHM.RT.Rod
