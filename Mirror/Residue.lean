module

public import Mirror.WalkBound
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The remaining mass is a probability carried by long random walks. Neither fineness of momentum bands nor a small-momentum approximation enters. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace HHM.Walk
set_option maxHeartbeats 700000
open Plaquette Plaquette.Tensor Plaquette.Crystal
variable {d n k : ℕ}

variable {N : ℕ}

def jumps (a : ℕ → ℝ) (i : ℕ) := a i - a (i+1)

theorem jump_total (a : ℕ → ℝ) (b : ℕ) (h : a 0 = 1) (hb : a b = 0) :
    ∑ i ∈ range b, jumps a i = 1 := by
  unfold jumps
  rw [sum_range_sub',h,hb,sub_zero]

def cloud (d b : ℕ) (a : ℕ → ℝ) : Sq (Board d) :=
  ∑ i ∈ range b, jumps a i • P d ^ (i+1)

theorem cloud_nn (x y : Board d) (b : ℕ) {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ jumps a i) :
    0 ≤ cloud d b a x y := by
  simp only [cloud,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact sum_nonneg fun _ _ => mul_nonneg (ha _) (walk_nn ..)

theorem cloud_sum (x : Board d) (b : ℕ) {a : ℕ → ℝ} (ha : a 0 = 1) (hb : a b = 0) :
    ∑ y, cloud d b a x y = 1 := by
  simp only [cloud,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [sum_comm]
  simp only [← Finset.mul_sum,walk_sum,mul_one,jump_total _ _ ha hb]

theorem cloud_eq (d b : ℕ) {a : ℕ → ℝ} (ha : a 0 = 1) (hb : a (b+1) = 0) :
    (1-P d)*pol d (b+1) a = 1 - cloud d (b+1) a := by
  rw [pol_diff _ _ _ ha hb,cloud,sub_eq_add_neg,← Finset.sum_neg_distrib]
  simp only [jumps,← neg_smul,neg_sub]

theorem fast_mass (x : Board d) (N : ℕ) : ∑ y, |fast d N x y| ≤ 2 := by
  let a := cut (3/4) N
  have ha : a 0 = 1 := by simp [a,cut,cf_zero]
  have hb : a (N+1) = 0 := by simp [a,cut]
  have hc (i : ℕ) : 0 ≤ jumps a i :=
    sub_nonneg.mpr (cut_le (by norm_num) (by norm_num) _ _)
  rw [fast,pot,ker,cloud_eq d N ha hb]
  refine le_trans (sum_le_sum fun y _ => ?_)
    (show ∑ y, ((1:Sq (Board d)) x y + cloud d (N+1) a x y) ≤ 2 by
      rw [sum_add_distrib,cloud_sum _ _ ha hb]
      simp [Matrix.one_apply]
      norm_num)
  have h1 : 0 ≤ (1:Sq (Board d)) x y := by simp only [Matrix.one_apply]; split <;> norm_num
  rw [Matrix.sub_apply]
  simpa only [abs_of_nonneg h1,abs_of_nonneg (cloud_nn x y (N+1) hc)] using
    abs_sub ((1:Sq (Board d)) x y) (cloud d (N+1) a x y)

def pending (N : ℕ) := joint (3/4) (1/4) N
def residue (d N : ℕ) := cloud d (2*N+1) (pending N)

theorem pending_eq (h : n ≤ N) : pending N n = 1 := by
  rw [pending,joint_eq _ _ h,show (3:ℝ)/4+1/4=1 by norm_num,cf_one]

theorem pending_done (N : ℕ) : pending N (2*N+1) = 0 := joint_zero _ _ (by omega)

theorem pending_drop (N n : ℕ) : 0 ≤ jumps (pending N) n := by
  rw [jumps]
  rcases le_or_gt N n with h|h
  · exact sub_nonneg.mpr (joint_drop (by norm_num) (by norm_num) (by norm_num) h)
  rw [pending_eq h.le,pending_eq h,sub_self]

theorem residue_nn (x y : Board d) (N : ℕ) : 0 ≤ residue d N x y :=
  cloud_nn _ _ _ (pending_drop _)

theorem residue_sum (x : Board d) (N : ℕ) : ∑ y, residue d N x y = 1 :=
  cloud_sum _ _ (pending_eq (Nat.zero_le _)) (pending_done _)

theorem residue_eq (d N : ℕ) : fast d N * slow d N = 1 - residue d N := by
  rw [fast,pot,slow,mul_assoc,ker_mul]
  exact cloud_eq d _ (pending_eq (Nat.zero_le _)) (pending_done _)

theorem small_walk (x y : Board d) (h : 2*k ≤ d) :
    (3*(k:ℝ)+1) * ((P d ^ k) x y)^2 ≤ 1 := by
  have he : ∑ z, ((P d ^ k) x z)^2 = cf (1/2) k ^ 2 := by
    rw [← origin_even x h,two_mul k,pow_add,Matrix.mul_apply]
    exact sum_congr rfl fun z _ => by rw [walk_sym k x z,sq]
  have hm := single_le_sum (f:=fun z => ((P d ^ k) x z)^2)
    (fun _ _ => sq_nonneg _) (mem_univ y)
  rw [he] at hm
  exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans (central k)

theorem diffuse (x y : Board d) (hd : 4*N+2 ≤ d) {ε : ℝ} (he : 0 ≤ ε)
    (hn : 1 ≤ (3*(N:ℝ)+1)*ε^2) : residue d N x y ≤ ε := by
  have hs := jump_total _ _ (pending_eq (Nat.zero_le _)) (pending_done N)
  simp only [residue,cloud,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine le_trans (sum_le_sum fun i hi => ?_) (show (∑ i ∈ range (2*N+1),
    jumps (pending N) i * ε) ≤ ε by rw [← Finset.sum_mul,hs,one_mul])
  rcases lt_or_ge i N with h|h
  · rw [jumps,pending_eq h.le,pending_eq h,sub_self,zero_mul,zero_mul]
  have hh := mem_range.mp hi
  apply mul_le_mul_of_nonneg_left _ (pending_drop ..)
  apply le_of_sq_le_sq _ he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 3*(N:ℝ)+1)
  refine le_trans ?_ ((small_walk (k:=i+1) x y (by omega)).trans hn)
  exact mul_le_mul_of_nonneg_right (by
    have : (N:ℝ) ≤ i+1 := by exact_mod_cast (show N ≤ i+1 by omega)
    push_cast; linarith) (sq_nonneg _)

end HHM.Walk
