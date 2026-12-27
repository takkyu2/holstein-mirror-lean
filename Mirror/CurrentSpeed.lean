module

public import Mirror.Insertion
public import Mirror.Response
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! First frequency moment of one cell current in the joint thermodynamic and low-temperature regime. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open Plaquette.Crystal HHM.Ground
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

open Cells
variable {q : Params n m} {u : Box}

theorem small_link (h : q.Fits u) (j : Fin n) (x : Grid n u.d) (a b : Fin m) :
    |link q.t q.ξ j x a b| ≤ 1 := by
  rw [show link q.t q.ξ j x a b = Arc.strength q.γ q.ξ (.inr (j,x,a,b)) * q.t by
      rw [Arc.strength,link,link]; ring,abs_mul,abs_of_pos q.ht]
  exact (mul_le_mul (Arc.price h.shape _) q.hi q.ht.le (by norm_num)).trans (by norm_num)

def cellSpeed (ω : ℝ) := 1024 * (4*(10000 + 5*ω))

theorem current_speed (h : q.Fits u) (j : Fin n) (x : Grid n u.d)
    {A : Sq (States (Site n u.d m) u.k)} (ha : ‖A‖ ≤ 1) :
    |q.μ u (A * lie (q.H u) (current m u.k q.r q.t q.ξ j x))| ≤ cellSpeed q.ω := by
  have hg : |q.t| ≤ 1 := by rw [abs_of_pos q.ht]; exact q.hi.trans (by norm_num)
  have hm (y z : Site n u.d m) (hy : y ≠ z) :
      |q.μ u (A * lie (q.H u) (move u.k q.r y z))| ≤ 4*(10000+5*q.ω) := by
    rw [Params.H,← crystal_ham h.shape _ _ _ q.hw]
    exact move_speed (crystal h.shape u.k q.r q.hw) (q.law u) q.hw q.small hg h.one ha hy
  have hd (y z : Fin m → Fin m → Site n u.d m) (hz : ∀ a b, y a b ≠ z a b) :
      |q.μ u (A * lie (q.H u) (∑ a, ∑ b, link q.t q.ξ j x a b •
        move u.k q.r (y a b) (z a b)))| ≤ cellSpeed q.ω := by
    simp only [lie_last,lie_smul,Matrix.mul_sum,Matrix.mul_smul,map_sum,map_smul,smul_eq_mul]
    refine (abs_sum_le_sum_abs ..).trans <| le_trans
      (sum_le_sum (fun a _ => (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun b _ => ?_))))
      (show ∑ _a : Fin m, ∑ _b : Fin m, (4:ℝ)*(10000+5*q.ω) ≤ cellSpeed q.ω from ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (small_link h j x a b)).trans
        (hm _ _ (hz a b))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,cellSpeed]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_self_le_mul_self (Nat.cast_nonneg _) (show (m:ℝ) ≤ 32 by exact_mod_cast h.shape.cap)).trans
        (by norm_num : (32:ℝ)*32 ≤ 1024)) (by have := q.positive; positivity)
  have hn (a b : Fin m) : (x,a) ≠ (step j x,b) :=
    fun he => step_ne j x (congrArg Prod.fst he.symm)
  rw [current,lie_smul,lie_sub,Matrix.mul_smul,Matrix.mul_sub,map_smul,smul_eq_mul,map_sub,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  simp only [directed,transpose_sum,transpose_smul,move_T]
  refine (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add
    (hd (fun _ b => (step j x,b)) (fun a _ => (x,a)) (fun a b => (hn a b).symm))
    (hd (fun a _ => (x,a)) (fun _ b => (step j x,b)) hn))) (by norm_num)).trans_eq (by ring)

end HHM.RT
