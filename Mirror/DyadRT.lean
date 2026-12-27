module

public import Mirror.ReflectTube
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Iterate the spatial comparisons on the finite set of transverse axes. The initial line and the final block share one signed longitudinal profile. -/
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
variable {j i : Fin n} {Q : (Grid n d → ℝ) → ℝ} {k : ℕ}

theorem repeat_strip (hq : Reflections Q) (hij : i ≠ j) (w : Fin n → ℕ)
    (F : Cycle d → ℝ) (hw : 2^k ≤ 2*(d+1)) :
    ((2^k:ℕ):ℝ) * Q (tube j (Function.update w i 1) F) ≤
      Q (tube j (Function.update w i (2^k)) F) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    rw [pow_succ'] at hw
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)).trans
      (double_strip hq hij w F (by omega))

def widths (s : Finset (Fin n)) (W : ℕ) (i : Fin n) := if i ∈ s then W else 1

theorem widen (hq : Reflections Q) (F : Cycle d → ℝ)
    (hw : 2^k ≤ 2*(d+1)) {s : Finset (Fin n)} (hs : j ∉ s) :
    ((2^k:ℕ):ℝ)^s.card * Q (tube j (fun _ => 1) F) ≤ Q (tube j (widths s (2^k)) F) := by
  induction s using Finset.induction_on with
  | empty => unfold widths; simp
  | @insert i s hi ih =>
    have hj : i ≠ j := by rintro rfl; exact hs (mem_insert_self _ _)
    have hh := repeat_strip hq hj (widths s (2^k)) F hw
    have he : Function.update (widths s (2^k)) i 1 = widths s (2^k) := by
      funext a
      by_cases ha : a = i
      · subst a; simp [widths,hi]
      rw [Function.update_of_ne ha]
    have he' : Function.update (widths s (2^k)) i (2^k) = widths (insert i s) (2^k) := by
      funext a
      by_cases ha : a = i
      · subst a; simp [widths]
      simp only [Function.update_of_ne ha,widths,mem_insert,ha,false_or]
    rw [he,he'] at hh
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (fun h => hs (mem_insert_of_mem h))) (by positivity)).trans hh

def breadth (n W : ℕ) : ℝ := (W:ℝ)^(n-1)
def slab (j : Fin n) (W : ℕ) (F : Cycle d → ℝ) := tube j (fun _ => W) F

theorem base_const (j : Fin n) (W : ℕ) : base j (fun _ => W) = breadth n W := by
  rw [base,prod_const,card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin,breadth]

theorem dyadic_lower (hq : Reflections Q) (j : Fin n) (F : Cycle d → ℝ)
    (hw : 2^k ≤ 2*(d+1)) : breadth n (2^k) * Q (slab j 1 F) ≤ Q (slab j (2^k) F) := by
  have hh := widen hq F hw (notMem_erase j univ)
  rw [card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin] at hh
  have he : tube j (widths (univ.erase j) (2^k)) F = slab j (2^k) F := by
    funext x
    rw [slab,tube_value,tube_value]
    congr 1
    exact prod_congr rfl fun i hi => by rw [widths,ite_eq_left hi]
  rwa [he] at hh

theorem slab_l1 (hw : W ≤ 2*(d+1)) (j : Fin n) (F : Cycle d → ℝ) :
    ∑ x, |slab j W F x| = (∑ y, |F y|)*breadth n W := by
  rw [slab,tube_l1 (fun _ => hw),base_const]

theorem slab_l2 (hw : W ≤ 2*(d+1)) (j : Fin n) (F : Cycle d → ℝ) :
    squareSum (slab j W F) = (∑ y, F y ^ 2)*breadth n W := by
  rw [slab,tube_l2 (fun _ => hw),base_const]

end HHM.RT.Rod
