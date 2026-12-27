module

public import Mirror.Glide
public import Plaquette.Dirichlet
public import Mirror.Series
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Symmetric square-lattice random walk and the graph Laplacian. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace HHM.Walk
set_option maxHeartbeats 700000
open Plaquette Plaquette.Tensor Plaquette.Crystal
variable {d n k : ℕ}

abbrev Board (d : ℕ) := Grid 2 d
def P (d : ℕ) : Sq (Board d) := of fun x y =>
  (atomAt (step 0 x) y + atomAt (previous 0 x) y +
    atomAt (step 1 x) y + atomAt (previous 1 x) y)/4

theorem P_nn (x y : Board d) : 0 ≤ P d x y := by
  simp only [P,of_apply,atomAt]; split_ifs <;> norm_num

theorem P_tr (d : ℕ) : (P d)ᵀ = P d := by
  have he (x y : Board d) (a : Fin 2) : atomAt (step a x) y = atomAt (previous a y) x := by
    have hh : step a x = y ↔ previous a y = x := by
      constructor
      · rintro rfl; rw [previous_step]
      · rintro h; rw [← h,step_previous]
    simp only [atomAt,hh]
  ext x y
  simp only [transpose_apply,P,of_apply,he]
  ring

theorem P_sum (x : Board d) (f : Board d → ℝ) :
    ∑ y, P d x y * f y = (f (step 0 x) + f (previous 0 x) +
      f (step 1 x) + f (previous 1 x))/4 := by
  simp only [P,of_apply,div_mul_eq_mul_div,← Finset.sum_div,add_mul,sum_add_distrib,atomAt,
    ite_mul,zero_mul,one_mul,sum_ite_eq,mem_univ,ite_true]

theorem walk_step (x y : Board d) (n : ℕ) :
    (P d ^ (n+1)) x y = ((P d ^ n) (step 0 x) y + (P d ^ n) (previous 0 x) y +
      (P d ^ n) (step 1 x) y + (P d ^ n) (previous 1 x) y)/4 := by
  rw [pow_succ',Matrix.mul_apply,P_sum]

theorem walk_sum (x : Board d) (n : ℕ) : ∑ y, (P d ^ n) x y = 1 := by
  induction n generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    simp only [walk_step,← Finset.sum_div,sum_add_distrib,ih]
    norm_num

theorem walk_nn (x y : Board d) (n : ℕ) : 0 ≤ (P d ^ n) x y := by
  induction n generalizing x with
  | zero => simp only [pow_zero,Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply]
    exact sum_nonneg fun _ _ => mul_nonneg (P_nn _ _) (ih _)

theorem lap_axis {m : ℕ} (i : Fin m) (x : Grid m d) (f : Grid m d → ℝ) :
    ∑ y, bondAt f (atomAt x) y (step i y) =
      (f x - f (step i x)) - (f (previous i x) - f x) := by
  have he : (∑ y, (f y-f (step i y))*atomAt x (step i y)) =
      ∑ y, (f (previous i y)-f y)*atomAt x y := by
    simpa only [advance,Equiv.coe_fn_mk,previous_step] using
      ((advance i d).sum_comp (fun y => (f (previous i y)-f y)*atomAt x y))
  simp only [bondAt,mul_sub,sum_sub_distrib,he]
  simp [atomAt]

theorem lap_P (x : Board d) (f : Board d → ℝ) :
    lap f x = 4*(f x - ∑ y, P d x y * f y) := by
  rw [lap,dir,Fin.sum_univ_two,lap_axis,lap_axis,P_sum]
  ring

theorem lap_row (A : Sq (Board d)) (x : Board d) :
    lap (fun y => A x y / 4) = ((1-P d) * Aᵀ)ᵀ x := by
  funext y
  rw [lap_P,sub_mul,one_mul,transpose_apply,Matrix.sub_apply,Matrix.mul_apply,transpose_apply]
  simp only [transpose_apply,← mul_div_assoc,← Finset.sum_div]
  ring

end HHM.Walk
