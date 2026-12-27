module

public import Mirror.Wander
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Count paths by their two diagonal coordinates, before they can wind around the torus. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace HHM.Walk
set_option maxHeartbeats 700000
open Plaquette Plaquette.Tensor Plaquette.Crystal
variable {d n k : ℕ}

def bin (n : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range (n+1), (n.choose i:ℝ)*f i

theorem bin_add (n : ℕ) (f g : ℕ → ℝ) :
    bin n (fun i => f i + g i) = bin n f + bin n g := by
  simp only [bin,mul_add,sum_add_distrib]

theorem bin_succ (n : ℕ) (f : ℕ → ℝ) :
    bin (n+1) f = bin n (fun i => f (i+1)) + bin n f := by
  have he : ∑ i ∈ range (n+1), (n.choose (i+1):ℝ)*f (i+1) + f 0 = bin n f := by
    rw [sum_range_succ (n:=n),bin,sum_range_succ']
    simp
  rw [bin,sum_range_succ']
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib,show (n+1).choose 0 = 1 by simp,
    Nat.cast_one,one_mul,add_assoc,he]
  rfl

def arrive (x : Board d) (n i j : ℕ) : Board d :=
  fun a => if a = 0 then x a + i + j - n else x a + i - j

theorem arrive_rec (x : Board d) (n i j : ℕ) :
    arrive x (n+1) (i+1) (j+1) = arrive (step 0 x) n i j ∧
    arrive x (n+1) i j = arrive (previous 0 x) n i j ∧
    arrive x (n+1) (i+1) j = arrive (step 1 x) n i j ∧
    arrive x (n+1) i (j+1) = arrive (previous 1 x) n i j := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext a <;> fin_cases a <;>
    simp [arrive,step,previous] <;> ring

theorem paths (n : ℕ) (x y : Board d) :
    4^n * (P d ^ n) x y =
      bin n fun i => bin n fun j => atomAt (arrive x n i j) y := by
  induction n generalizing x with
  | zero =>
    have he : arrive x 0 0 0 = x := by funext a; simp [arrive]
    simp [bin,Matrix.one_apply,he,atomAt]
  | succ n ih =>
    have h (i j : ℕ) := arrive_rec x n i j
    rw [pow_succ,walk_step,bin_succ]
    simp only [bin_succ,bin_add]
    conv_rhs =>
      lhs
      lhs
      arg 2; ext i; arg 2; ext j
      rw [(h i j).1]
    conv_rhs =>
      lhs; rhs
      arg 2; ext i; arg 2; ext j
      rw [(h i j).2.2.1]
    conv_rhs =>
      rhs; lhs
      arg 2; ext i; arg 2; ext j
      rw [(h i j).2.2.2]
    simp only [(h _ _).2.1,← ih]
    ring

theorem home (x : Board d) (h : n ≤ d) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    arrive x n i j = x ↔ i = j ∧ i + j = n := by
  have small {a b : ℕ} (ha : a ≤ 2*d) (hb : b ≤ 2*d) (he : (a:Cycle d) = b) :
      a = b := by
    have hh := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt (by omega : a < 2*(d+1)),
      ZMod.val_natCast_of_lt (by omega : b < 2*(d+1))] at hh
  constructor
  · intro he
    have hh := congrFun he 0
    have hl := congrFun he 1
    simp [arrive,sub_eq_iff_eq_add,add_assoc] at hh hl
    exact ⟨small (by omega) (by omega) hl,small (by omega) (by omega)
      (by rw [Nat.cast_add]; exact hh)⟩
  · rintro ⟨rfl,rfl⟩
    funext a
    simp [arrive,add_assoc]

theorem origin_even (x : Board d) (h : 2*n ≤ d) :
    (P d ^ (2*n)) x x = cf (1/2) n ^ 2 := by
  have he : bin (2*n) (fun i => bin (2*n) fun j => atomAt (arrive x (2*n) i j) x) =
      (n.centralBinom:ℝ)^2 := by
    simp only [bin]
    have hl := mem_range.mpr (by omega : n < 2*n+1)
    rw [sum_eq_single_of_mem n hl]
    · rw [sum_eq_single_of_mem n hl]
      · rw [atomAt,ite_eq_left ((home x h (by omega) (by omega)).mpr ⟨rfl,by omega⟩)]
        rw [mul_one,sq]; rfl
      · intro j hj hne
        rw [atomAt,ite_eq_right (by
          have := mem_range.mp hj
          rw [home x h (by omega) (by omega)]
          omega),mul_zero]
    · intro i hi hne
      refine mul_eq_zero_of_right _ (sum_eq_zero fun j hj => ?_)
      have := mem_range.mp hi
      have := mem_range.mp hj
      rw [atomAt,ite_eq_right (by rw [home x h (by omega) (by omega)]; omega),mul_zero]
  apply mul_left_cancel₀ (by positivity : (4:ℝ)^(2*n) ≠ 0)
  rw [paths,he,cf_half,mul_comm 2 n,pow_mul]
  field_simp

theorem origin_odd (x : Board d) (h : 2*n+1 ≤ d) :
    (P d ^ (2*n+1)) x x = 0 := by
  apply mul_left_cancel₀ (by positivity : (4:ℝ)^(2*n+1) ≠ 0)
  rw [paths,mul_zero]
  simp only [bin]
  refine sum_eq_zero fun i hi => mul_eq_zero_of_right _ (sum_eq_zero fun j hj => ?_)
  have := mem_range.mp hi
  have := mem_range.mp hj
  rw [atomAt,ite_eq_right (by rw [home x h (by omega) (by omega)]; omega),mul_zero]

end HHM.Walk
