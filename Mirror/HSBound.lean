module

public import Mirror.Hilbert
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Operator bounds for left action on the Hilbert space of kernels. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
namespace HHM.Full

variable {Ω I : Type} [DecidableEq Ω] [Fintype I] (e : I ↪ Ω)

theorem put_zero_row (A : Sq I) {x : Ω} (hx : ∀ i, x ≠ e i) (y : Ω) :
    put e A (x,y) = 0 := by
  simp only [put,lp.coeFn_sum,Finset.sum_apply,lp.single_apply,Pi.single_apply,
    Prod.mk.injEq,hx,false_and,ite_false,sum_const_zero]

omit [DecidableEq Ω] [Fintype I] in
theorem clip_sub (u v : HS Ω) : clip e (u-v) = clip e u - clip e v := by
  ext i j
  rfl

theorem clip_norm (u : HS Ω) : ‖put e (clip e u)‖ ≤ ‖u‖ := by
  have he := real_inner_le_norm (put e (clip e u)) u
  rw [against,← put_norm e] at he
  nlinarith only [he,norm_nonneg (put e (clip e u)),norm_nonneg u]

omit [DecidableEq Ω] in
theorem col_trace (A : Sq I) :
    (Aᵀ*A).trace = ∑ j, (A.col j) ⬝ᵥ (A.col j) := by
  simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply,dotProduct,col_apply]

theorem put_mul [DecidableEq I] (A B : Sq I) :
    ‖put e (A * B)‖ ≤ ‖A‖ * ‖put e B‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [put_norm,mul_pow,put_norm,col_trace,col_trace,Finset.mul_sum]
  apply sum_le_sum
  intro j _
  have hh : (A*B).col j = A *ᵥ B.col j := by ext i; rfl
  rw [hh]
  exact norm_form ..

def actHS (A : Sq I) (u : HS Ω) := put e (A * clip e u)

theorem act_norm [DecidableEq I] (A : Sq I) (u : HS Ω) :
    ‖actHS e A u‖ ≤ ‖A‖ * ‖u‖ :=
  (put_mul ..).trans (mul_le_mul_of_nonneg_left (clip_norm ..) (norm_nonneg _))

theorem act_dist [DecidableEq I] {A : Sq I} {C : ℝ} (hc : ‖A‖ ≤ C) (u v : HS Ω) :
    dist (actHS e A u) (actHS e A v) ≤ C * dist u v := by
  have he := act_norm e A (u-v)
  rw [actHS,clip_sub,mul_sub,put_sub] at he
  rw [dist_eq_norm,dist_eq_norm]
  exact he.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

end HHM.Full
