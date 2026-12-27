module

public import Mirror.Return
public import Mirror.Rungs
import Mathlib.Tactic.Module

/-! Summation of the two electronic orders and all the virtual
phonon states on one edge. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
namespace HHM.Atom

variable {I : Type} [Fintype I] [DecidableEq I] {x y : I}
    (K : ℕ) (h : x ≠ y) (ω r : ℝ)

theorem project_product {P Q : Sq I} (hp : Projection P) (hq : Projection Q) (A B : Sq I) :
    P * Aᵀ * Q * B * P = (Q*A*P)ᵀ * (Q*B*P) := by
  rw [transpose_mul,transpose_mul,hp.symm.eq,hq.symm.eq]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ Q Q,hq.idem]

def virtual (x y : I) (K : ℕ) (ω : ℝ) (A B : Sq (States I K)) :=
  bed x y K * Aᵀ * resolvent x y K ω * B * bed x y K

include h

theorem virtual_rev (A B : Sq (States I K)) :
    virtual y x K ω A B = virtual x y K ω A B := by
  rw [virtual,virtual,bed_rev K h,res_swap h]

theorem two_orders (A B C : Sq (States I K)) (s : ℝ)
    (hh : ∀ n m : Ph K, (both x y n m * A * bed x y K)ᵀ *
      (both x y n m * B * bed x y K) =
      (2 * (amp r (m.val,n.val) * amp s (m.val,n.val))) • C) :
    virtual x y K ω A B = (2 * boxCoeff ω r s K) • C := by
  simp only [virtual,resolvent,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    project_product (bed_proj K h) (both_proj h _ _),hh,smul_smul]
  rw [sum_comm]
  simp only [boxCoeff,Finset.mul_sum,Finset.sum_smul]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  congr 1
  rw [denom,propagation,add_comm (n.val:ℝ)]
  ring

theorem virtual_back :
    virtual x y K ω (move K r x y) (move K r x y) =
      (2 * boxCoeff ω r r K) • (low y K 0 0 * low x K 3 3) := by
  refine two_orders K h ω r _ _ _ _ fun n m => ?_
  rw [trip_move h]
  simp only [Fintype.sum_bool,transpose_add,Matrix.add_mul,Matrix.mul_add,return_hop n r h]
  simp
  module

theorem virtual_transfer :
    virtual x y K ω (move K r y x) (move K r x y) =
      (2 * boxCoeff ω r (-r) K) • (low y K 3 0 * low x K 0 3) := by
  refine two_orders K h ω r _ _ _ _ fun n m => ?_
  rw [trip_move h,← both_rev h,← bed_rev K h,trip_move h.symm]
  simp only [Fintype.sum_bool,transpose_add,Matrix.add_mul,Matrix.mul_add,transfer_hop n r h]
  simp
  module

theorem virtual_bond :
    bed x y K * bond K r x y * resolvent x y K ω * bond K r x y * bed x y K =
    (2 * boxCoeff ω r r K) • (low y K 0 0 * low x K 3 3 + low x K 0 0 * low y K 3 3) +
      (2 * boxCoeff ω r (-r) K) • (low y K 3 0 * low x K 0 3 + low x K 3 0 * low y K 0 3) := by
  have he :
      bed x y K * bond K r x y * resolvent x y K ω * bond K r x y * bed x y K =
      (virtual x y K ω (move K r x y) (move K r x y) +
        virtual x y K ω (move K r y x) (move K r y x)) +
      (virtual x y K ω (move K r y x) (move K r x y) +
        virtual x y K ω (move K r x y) (move K r y x)) := by
    simp only [virtual,bond,move_T,Matrix.add_mul,Matrix.mul_add]
    abel
  rw [he,virtual_back K h,virtual_transfer K h,← virtual_rev K h,virtual_back K h.symm,
    ← virtual_rev K h,virtual_transfer K h.symm,smul_add,smul_add]

end HHM.Atom
