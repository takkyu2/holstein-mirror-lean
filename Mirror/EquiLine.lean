module

public import Mirror.CurrentSpeed
public import Mirror.EnergyLine
public import Mirror.Uncut
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The same time modulus for all sufficiently cold boxes and ranks. -/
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

variable {q : Params n m} {u : Box}

theorem skew_cost {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {H X : Sq I}
    (h : H.IsSymm) (β : ℝ) (hx : Xᵀ = -X) :
    cost H β X X = -2*state H β (X * lie H X) := by
  have he : (lie H X)ᵀ = lie H X := by
    rw [lie_tr,h.eq,hx,lie,lie,Matrix.mul_neg,Matrix.neg_mul,neg_sub]; abel
  have ht := (Time.law h β).tr (X * lie H X)
  rw [transpose_mul,he,hx,Matrix.mul_neg,map_neg] at ht
  rw [cost,hx,lie,Matrix.neg_mul,Matrix.mul_neg,map_sub,map_neg,map_neg]
  linarith only [ht]

theorem rate_ht (q : Params n m) : |q.t| ≤ 10^(-50:ℤ) := by rw [abs_of_pos q.ht]; exact q.hi

theorem cell_cost (h : q.Fits u) (j : Fin n) (x : Grid n u.d) :
    cost (q.H u) u.β (current m u.k q.r q.t q.ξ j x) (current m u.k q.r q.t q.ξ j x) ≤
      2*cellSpeed q.ω := by
  rw [skew_cost (q.symm u) u.β (current_tr ..)]
  have hh := current_speed h j x (current_norm m u.k q.r q.t q.ξ j x h.shape (rate_ht q))
  unfold Params.μ at hh
  linarith only [(abs_le.mp hh).1]

def clockRate (q : Params n m) := 4*cellSpeed q.ω

theorem rate_pos (q : Params n m) : 0 < clockRate q := by
  unfold clockRate cellSpeed; have := q.positive; positivity

def signal (q : Params n m) (j k : Fin n) (z : Point n) (u : Box) (s : ℝ) :=
  traceLine m u.k q.ω q.r q.t q.γ q.ξ u.β j k (red u.d z) 0 s

def force (q : Params n m) (j : Fin n) (u : Box) :=
  q.μ u (stress m u.k q.r q.t q.ξ j 0)

theorem signal_diff (h : q.Fits u) (j k : Fin n) (z : Point n) (s t : ℝ) :
    |signal q j k z u s - signal q j k z u t| ≤ clockRate q * |s-t| := by
  refine (line_diff (q.symm u) (by linarith only [h.late] : 0 ≤ u.β) _ _ _ _).trans ?_
  rw [mul_comm (clockRate _)]
  exact mul_le_mul_of_nonneg_left ((add_le_add (cell_cost h j _) (cell_cost h k _)).trans_eq
    (by unfold clockRate; ring)) (abs_nonneg _)

end HHM.RT
