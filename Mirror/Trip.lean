module

public import Mirror.Enter
public import Mirror.Denominator

/-! Intermediate states of one directed link, as products of the
two site transitions. Projection factors are even, electron legs odd. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Kronecker
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y : I}

omit [DecidableEq I] in
theorem anti_pass {A B X Y : Sq I} (h : A * B = -(B*A))
    (hx : Commute X B) (hy : Commute Y B) :
    X*A*Y*B = -(B*(X*A*Y)) := by
  rw [Matrix.mul_assoc,hy.eq,← Matrix.mul_assoc,Matrix.mul_assoc X A,h,Matrix.mul_neg,
    ← Matrix.mul_assoc,hx.eq,Matrix.neg_mul]
  simp only [Matrix.mul_assoc]

theorem anti_leg (h : x ≠ y) (K : ℕ) (r : ℝ) (q s : Bool) :
    leg K r x q true * leg K r y s false = -(leg K r y s false * leg K r x q true) := by
  simp only [leg,createW,← kroneckerMap_transpose,localPh_T,← mul_kronecker_mul]
  rw [normal_order (show (x,q) ≠ (y,s) from fun e => h (congrArg Prod.fst e)),
    ph_commute h]
  ext ⟨_,_⟩ ⟨_,_⟩; simp only [kronecker_apply,Matrix.neg_apply,neg_mul]

theorem anti_enter (h : x ≠ y) (n m : Ph K) (r : ℝ) (q s : Bool) :
    (enter x n r q false)ᵀ * enter y m r s false =
      -(enter y m r s false * (enter x n r q false)ᵀ) := by
  have he : (enter x n r q false)ᵀ = P x K * leg K r x q true * N x n := by
    rw [enter,transpose_mul,transpose_mul,(P_proj ..).symm.eq,N_tr,← Matrix.mul_assoc]; rfl
  rw [he]
  apply anti_pass _ (enter_skip y m r (off_P h.symm) s false)
    (enter_skip y m r (N_off h.symm n) s false)
  have ha := anti_leg h K r q s
  have hb := anti_pass (show leg K r y s false * leg K r x q true =
      -(leg K r x q true * leg K r y s false) by rw [ha,neg_neg])
    ((N_off h m).mark r true q) ((off_P (K:=K) h).mark r true q)
  exact ((congrArg Neg.neg hb).trans (neg_neg _)).symm

def trip (x y : I) (n m : Ph K) (r : ℝ) (q : Bool) :=
  enter y m r q false * enter x n r q true

theorem trip_eq (h : x ≠ y) (n m : Ph K) (r : ℝ) (q : Bool) :
    both x y n m * (createW K r y q * (createW K r x q)ᵀ) * bed x y K =
      trip x y n m r q := by
  have hn : Commute (N x n) (createW K r y q) := (N_off h.symm n).make _ _
  have hp : Commute (P y K) (N x n * (createW K r x q)ᵀ) :=
    (N_comm x (off_P h) _).mul_right ((off_P h).mark _ true _)
  rw [both,bed,(both_comm h n m).eq,(P_comm K h).eq]
  simp only [trip,enter,leg,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (N y m) (N x n),hn.eq,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (N x n) (createW K r x q)ᵀ,Matrix.mul_assoc _ _ (P y K),hp.symm.eq]
  simp only [Matrix.mul_assoc]

theorem trip_move (h : x ≠ y) (n m : Ph K) (r : ℝ) :
    both x y n m * move K r x y * bed x y K = ∑ q, trip x y n m r q := by
  simp only [move,Finset.mul_sum,Finset.sum_mul,trip_eq h]

theorem trip_bond (h : x ≠ y) (n m : Ph K) (r : ℝ) :
    both x y n m * bond K r x y * bed x y K =
      (∑ q, trip x y n m r q) + ∑ q, trip y x m n r q := by
  rw [bond,Matrix.mul_add,Matrix.add_mul,trip_move h,← both_rev h,← bed_rev K h,trip_move h.symm]

theorem trip_energy (h : x ≠ y) (n m : Ph K) (ω r : ℝ) (q : Bool) :
    (siteHam K ω x + siteHam K ω y) * trip x y n m r q =
      denom ω (n.val,m.val) • trip x y n m r q := by
  have hc := enter_skip y m r (off_site (K:=K) h.symm ω) q false
  rw [trip,Matrix.add_mul,← Matrix.mul_assoc,hc.eq,Matrix.mul_assoc,enter_energy,Matrix.mul_smul,
    ← Matrix.mul_assoc (siteHam K ω y),enter_energy,Matrix.smul_mul,← add_smul]
  congr 1
  simp only [denom]; ring

theorem trip_clear (h : x ≠ y) (n m : Ph K) (r : ℝ) (q : Bool) :
    P x K * trip x y n m r q = 0 ∧ P y K * trip x y n m r q = 0 := by
  have hc := enter_skip y m r (off_P (K:=K) h.symm) q false
  rw [trip,← Matrix.mul_assoc,hc.eq,Matrix.mul_assoc,enter_off,mul_zero,
    ← Matrix.mul_assoc,enter_off,zero_mul]
  exact ⟨rfl,rfl⟩

end HHM.Atom
