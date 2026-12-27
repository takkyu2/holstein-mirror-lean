module

public import Mirror.Short
public import Plaquette.Embed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-! Four electronic matrix units at a specified site. The order is
empty, spin false, spin true, double. The embedding includes the
fermionic sign relative to the rest of the lattice. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Kronecker Matrix.Norms.L2Operator
namespace HHM.Atom

def occ : Fin 4 → Fock (Fin 2) := ![∅,{0},{1},{0,1}]

theorem occ_bij : Function.Bijective occ := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide

def el (i j : Fin 4) : Op (Fin 2) := single (occ i) (occ j) 1

set_option maxHeartbeats 900000 in
theorem c0 : create Fin.val (0 : Fin 2) = el 1 0 + el 3 2 := by
  ext i j
  obtain ⟨i,rfl⟩ := occ_bij.2 i
  obtain ⟨j,rfl⟩ := occ_bij.2 j
  fin_cases i <;> fin_cases j <;>
    norm_num [create,el,occ,Matrix.single_apply,Wedge.sign_eq,Wedge.flip] <;> simp (config := {decide := true})

set_option maxHeartbeats 900000 in
theorem c1 : create Fin.val (1 : Fin 2) = el 2 0 - el 3 1 := by
  ext i j
  obtain ⟨i,rfl⟩ := occ_bij.2 i
  obtain ⟨j,rfl⟩ := occ_bij.2 j
  fin_cases i <;> fin_cases j <;>
    norm_num [create,el,occ,Matrix.single_apply,Wedge.sign_eq,Wedge.flip] <;> simp (config := {decide := true})

variable {I : Type} [Fintype I] [DecidableEq I] (x : I)

def placeSpin : Fin 2 ↪ Spin I :=
  ⟨fun i => (x,decide (i = 1)),by
    intro i j; fin_cases i <;> fin_cases j <;> simp⟩

def e (i j : Fin 4) := Wedge.embed (placeSpin x) (el i j)

theorem e_tr (i j : Fin 4) : (e x i j)ᵀ = e x j i := by
  rw [e,← Wedge.trans,el,transpose_single]; rfl

theorem e_mul (i j k l : Fin 4) :
    e x i j * e x k l = if j = k then e x i l else 0 := by
  rw [e,e,← map_mul,el,el]
  split
  · next h => subst k; rw [single_mul_single_same,one_mul]; rfl
  next h => rw [single_mul_single_of_ne _ _ _ _ (occ_bij.1.ne h),map_zero]

theorem e_sum : ∑ i, e x i i = 1 := by
  have h : (∑ i, el i i) = 1 := by
    rw [Fintype.sum_equiv (Equiv.ofBijective occ occ_bij) (fun i => el i i)
      (fun i => single i i 1) (fun _ => rfl)]
    exact Matrix.sum_single_one
  simp only [e,← map_sum,h,map_one]

theorem e_one : e x 0 0 + e x 1 1 + e x 2 2 + e x 3 3 = 1 := by
  simpa [Fin.sum_univ_succ,add_assoc] using e_sum x

theorem c_up : create order (x,false) = e x 1 0 + e x 3 2 := by
  change create order (placeSpin x 0) = _
  rw [← Wedge.create_eq,c0,map_add]; rfl

theorem c_dn : create order (x,true) = e x 2 0 - e x 3 1 := by
  change create order (placeSpin x 1) = _
  rw [← Wedge.create_eq,c1,map_sub]; rfl

theorem e_pair : create order (x,false) * create order (x,true) = e x 3 0 := by
  rw [c_up,c_dn]
  norm_num [Matrix.add_mul,Matrix.mul_sub,e_mul]

theorem n_up : number (x,false) = e x 1 1 + e x 3 3 := by
  rw [← occupancy order,c_up]
  norm_num [Matrix.add_mul,Matrix.mul_add,transpose_add,e_tr,e_mul]

theorem n_dn : number (x,true) = e x 2 2 + e x 3 3 := by
  rw [← occupancy order,c_dn]
  norm_num [Matrix.sub_mul,Matrix.mul_sub,transpose_sub,e_tr,e_mul]

theorem hub_eq : Mirror.hub (x,false) (x,true) = e x 1 1 + e x 2 2 := by
  rw [Mirror.hub,n_up,n_dn]
  norm_num [Matrix.add_mul,Matrix.mul_add,e_mul]
  module

theorem z_eq : number (x,false) + number (x,true) - 1 = e x 3 3 - e x 0 0 := by
  rw [n_up,n_dn,← e_one x]
  abel

theorem e_short (i j : Fin 4) : ‖e x i j‖ ≤ 1 := by
  have h : Projection (e x j j) := ⟨e_tr ..,by rw [e_mul,ite_eq_left rfl]⟩
  have he := short h
  rw [← show (e x i j)ᵀ * e x i j = e x j j by rw [e_tr,e_mul,ite_eq_left rfl],
    gram_norm] at he
  nlinarith

end HHM.Atom
