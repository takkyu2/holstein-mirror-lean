module

public import Mirror.Reach
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Passivity with an explicit finite-temperature term. The transition operator need not be self-adjoint. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator

namespace HHM
open Plaquette.Lattice.Time
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {H : Sq I}

theorem passivity (hH : H.IsSymm) (β : ℝ) (B : Sq I) :
    state H β (Bᵀ * B) - state H β (B * Bᵀ) ≤ β * state H β (Bᵀ * lie H B) := by
  rw [state_modes hH,state_modes hH,state_modes hH,← sub_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (positive hH β).le
  simp only [fourier_mul,fourier_transpose,Matrix.mul_apply,Matrix.transpose_apply,energy_comm,
    Finset.mul_sum]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  have he := mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (-β*(level hH j-level hH i)))
    (mul_nonneg (Real.exp_pos (-β*level hH i)).le (sq_nonneg (fourier hH B j i)))
  rw [← mul_assoc (Real.exp _),← Real.exp_add,
    show -β*(level hH j-level hH i) + -β*level hH i = -β*level hH j by ring] at he
  linarith only [he]

theorem local_minimum (hH : H.IsSymm) (β : ℝ) {B : Sq I} (hb : ‖B‖ ≤ 2) :
    -4 ≤ β * state H β (Bᵀ * lie H B) := by
  have hh := ((law hH β).bound (B * Bᵀ)).trans (product_le hb ((norm_tr _).le.trans hb))
  linarith only [passivity hH β B, (law hH β).square B,(abs_le.mp hh).2]

end HHM
