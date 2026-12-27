module

public import Mirror.Residue
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The two weights that survive when the slow smearing is tested on local exchanges. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace HHM.Walk
set_option maxHeartbeats 700000
open Plaquette Plaquette.Tensor Plaquette.Crystal
variable {d n k : ℕ}

variable {N : ℕ}

def gram (d N : ℕ) := slow d N * slow d N
def self (d N : ℕ) := gram d N 0 0
def near (d N : ℕ) := gram d N 0 (step 0 0)

theorem gram_ij (x y : Board d) (N : ℕ) :
    gram d N x y = ∑ z, slow d N z x * slow d N z y := by
  rw [gram]
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun z _ => ?_
  congr 1
  exact congrArg (fun A : Sq (Board d) => A z x) (slow_tr d N)

theorem gram_comm (x y : Board d) (N : ℕ) : gram d N x y = gram d N y x := by
  rw [gram_ij,gram_ij]; exact sum_congr rfl fun _ _ => mul_comm ..

theorem gram_diag (x : Board d) (N : ℕ) : gram d N x x = self d N := by
  have he (i : ℕ) : (P d ^ i) x x = (P d ^ i) 0 0 := by
    simpa only [zero_add] using translate i 0 0 x
  simp only [self,gram,slow,ker_mul,pol,Matrix.sum_apply,Matrix.smul_apply,he]

theorem gram_edge (x : Board d) (a : Fin 2) (N : ℕ) :
    gram d N x (step a x) = near d N := by
  have he (i : ℕ) : (P d ^ i) x x = (P d ^ i) 0 0 := by
    simpa only [zero_add] using translate i 0 0 x
  simp only [near,gram,slow,ker_mul,pol,Matrix.sum_apply,Matrix.smul_apply,adjacent,he]

theorem gram_nn (x y : Board d) (N : ℕ) : 0 ≤ gram d N x y := by
  simp only [gram,slow,ker_mul,pol,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact sum_nonneg fun _ _ =>
    mul_nonneg (joint_nn (by norm_num) (by norm_num) _ _) (walk_nn ..)

theorem self_lower (d N : ℕ) : 1 ≤ self d N := by
  simp only [self,gram,slow,ker_mul,pol,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine le_trans ?_ (single_le_sum (fun i _ =>
    mul_nonneg (joint_nn (by norm_num) (by norm_num) _ _) (walk_nn ..))
    (mem_range.mpr (by omega : 0 < 2*N+1)))
  rw [pow_zero,one_apply_eq,joint_eq _ _ (Nat.zero_le _),cf_zero,one_mul]

theorem slow_weights (hd : 2*N+2 ≤ d) :
    1 ≤ self d N ∧ self d N ≤ 1.32 ∧ 0 ≤ near d N ∧ near d N ≤ 0.41 :=
  ⟨self_lower ..,(slow_upper _ _ _).trans (diagonal _ hd),
    gram_nn ..,(slow_upper _ _ _).trans (neighbor _ _ hd)⟩

theorem gram_abs (hd : 2*N+2 ≤ d) (x y : Board d) : |gram d N x y| ≤ 2 := by
  have he : 0 ≤ ∑ z, (slow d N z x - slow d N z y)^2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq] at he
  simp only [sum_add_distrib,sum_sub_distrib,mul_assoc,← Finset.mul_sum,
    sq,← gram_ij,gram_diag] at he
  rw [abs_of_nonneg (gram_nn ..)]
  linarith only [he,(slow_weights hd).2.1]

end HHM.Walk
