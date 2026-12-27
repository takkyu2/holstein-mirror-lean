module

public import Mirror.Trip
import Mathlib.Tactic.LinearCombination

/-! The two types of a second hop. For backtracking the spin labels
coincide. For transfer they are opposite. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Local Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} (x : I) (n : Ph K) (r : ℝ)

def low (x : I) (K : ℕ) (i j : Fin 4) := u x i j (0 : Ph K) 0

theorem up (K : ℕ) : τ x K false * P x K = low x K 3 0 := by
  norm_num [τ,P_tile,Matrix.mul_add,tile_mul]; rfl

theorem down (K : ℕ) : τ x K true * P x K = low x K 0 3 := by
  norm_num [τ,P_tile,Matrix.mul_add,tile_mul]; rfl

theorem top (K : ℕ) : (τ x K false * τ x K true) * P x K = low x K 3 3 := by
  norm_num [τ,P_tile,Matrix.mul_add,tile_mul]; rfl

theorem bottom (K : ℕ) : (τ x K true * τ x K false) * P x K = low x K 0 0 := by
  norm_num [τ,P_tile,Matrix.mul_add,tile_mul]; rfl

theorem off_bottom {x y : I} (h : x ≠ y) : Skip x (low y K 0 0) := by
  rw [← bottom]
  exact ((off_tau h true).mul (off_tau h false)).mul (off_P h)

theorem create_create (q s : Bool) :
    (enter x n r q false)ᵀ * enter x n r s false =
    if q = s then (shift r 0 n.val)^2 • low x K 0 0 else 0 := by
  cases q <;> cases s <;>
    norm_num [enter_c,transpose_smul,u_tr,Matrix.smul_mul,Matrix.mul_smul,u_mul,inner,low,smul_smul,sq]

theorem kill_kill (q : Bool) :
    (enter x n r q true)ᵀ * enter x n r q true = (shift (-r) 0 n.val)^2 • low x K 3 3 := by
  rw [enter_a,transpose_smul,u_tr,Matrix.smul_mul,Matrix.mul_smul,u_mul,ite_eq_left (by simp),
    smul_smul,mul_mul_mul_comm,sign_sq,one_mul,sq]
  rfl

theorem mixed_left (q s : Bool) :
    (enter x n r q true)ᵀ * enter x n r s false =
    if q = s then 0 else (polarity q * shift (-r) 0 n.val * shift r 0 n.val) • low x K 3 0 := by
  cases q <;> cases s <;> norm_num [enter_a,enter_c,transpose_smul,u_tr,Matrix.smul_mul,
    Matrix.mul_smul,u_mul,inner,low,smul_smul,polarity,mul_comm (shift r 0 n.val)]

theorem mixed_right (q s : Bool) :
    (enter x n r q false)ᵀ * enter x n r s true =
    if q = s then 0 else (polarity s * shift (-r) 0 n.val * shift r 0 n.val) • low x K 0 3 := by
  have he := congrArg Matrix.transpose (mixed_left x n r s q)
  rw [transpose_mul,transpose_transpose] at he
  rw [he]
  cases q <;> cases s <;> simp [transpose_smul,low,u_tr]

variable {x y : I} (h : x ≠ y) (m : Ph K)
include h

theorem return_hop (q s : Bool) :
    (trip x y n m r q)ᵀ * trip x y n m r s = if q = s then
      (amp r (m.val,n.val) * amp r (m.val,n.val)) • (low y K 0 0 * low x K 3 3) else 0 := by
  rw [trip,trip,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (enter y m r q false)ᵀ,
    create_create]
  split
  · next he =>
    subst s
    have ha := enter_tskip x n r (off_bottom (K:=K) h) q true
    rw [Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,ha.symm.eq,Matrix.mul_assoc,
      kill_kill,Matrix.mul_smul,smul_smul,amp]
    congr 1; ring
  rw [zero_mul,mul_zero]

theorem transfer_hop (q s : Bool) :
    (trip y x m n r q)ᵀ * trip x y n m r s = if q = s then 0 else
      (amp r (m.val,n.val) * amp (-r) (m.val,n.val)) • (low y K 3 0 * low x K 0 3) := by
  rw [trip,trip,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (enter x n r q false)ᵀ,
    anti_enter h,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc (enter y m r s false),
    ← Matrix.mul_assoc,mixed_left,mixed_right]
  split
  · simp
  next he =>
    have hf : polarity q * polarity s = -1 := by
      cases q <;> cases s <;> norm_num [polarity] at *
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← neg_smul,amp,amp,neg_neg]
    congr 1
    linear_combination -shift (-r) 0 m.val * shift r 0 m.val * shift (-r) 0 n.val *
      shift r 0 n.val * hf

end HHM.Atom
