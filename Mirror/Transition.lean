module

public import Mirror.Reach
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Electronic transitions on a finite support that preserve the free energy and the local ground projections. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

structure Transition (s : Finset I) (B : Sq (States I K)) : Prop where
  here : G.On s B
  short : ‖B‖ ≤ 1
  small : s.card ≤ 2
  fixed : Commute G.initial B
  vacuum : ∀ i, Commute (Atom.P i K) B
  number : ∀ i (n : Ph K), Commute (N i n) B

def jerk (B : Sq (States I K)) := lie G.rotation B
def adjust (g : ℝ) (B : Sq (States I K)) := B - g • G.jerk B

namespace Transition
variable {G} {s : Finset I} {B : Sq (States I K)} (b : G.Transition s B)
include b
theorem trP (i : I) : Commute (Atom.P i K) Bᵀ := by
  have he := congrArg Matrix.transpose (b.vacuum i).symm.eq
  rw [transpose_mul,transpose_mul,(Atom.P_proj ..).symm.eq] at he
  exact he

theorem pair (e : E) : Commute (G.P e) B :=
  (b.vacuum _).mul_left (b.vacuum _)

theorem pair_tr (e : E) : Commute (G.P e) Bᵀ :=
  (b.trP _).mul_left (b.trP _)

theorem den (e : E) : Commute (resolvent (G.left e) (G.right e) K G.ω) B :=
  Commute.sum_left _ _ _ fun _ _ => Commute.sum_left _ _ _ fun _ _ =>
    ((b.number _ _).mul_left (b.number _ _)).smul_left _

variable [DecidableEq E]
theorem jerk_size : ‖G.jerk B‖ ≤ 60000 := by
  refine b.here.speed.trans ?_
  have hh : (s.card:ℝ) ≤ 2 := by exact_mod_cast b.small
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 25600))
    b.short (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem adjust_norm {g : ℝ} (hg : 0 ≤ g) (hi : g ≤ 10^(-50:ℤ)) :
    ‖G.adjust g B‖ ≤ 2 := by
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hg]
  exact (add_le_add b.short (mul_le_mul hi b.jerk_size (norm_nonneg _)
    (by norm_num))).trans (by norm_num)

theorem hop_bound : ‖lie G.hopping (G.jerk B)‖ ≤ 10^13 := by
  have hm := b.here.spin
  have he : lie G.hopping (G.jerk B) =
      ∑ e ∈ G.touch (G.grow s), lie (G.T e) (G.jerk B) := by
    rw [hopping,lie_first]
    exact (sum_subset (subset_univ _) fun _ _ h => lie_eq_zero (hm.block h).1).symm
  rw [he]
  refine (norm_sum_le ..).trans ((sum_le_sum fun e _ =>
    bracket_norm (G.T_norm e) b.jerk_size).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hh : ((G.touch (G.grow s)).card:ℝ) ≤ 300000 := by
    exact_mod_cast (show (G.touch (G.grow s)).card ≤ 300000 by
      linarith only [G.touch_cap (G.grow s),G.growing_card s,b.small])
  linarith only [hh]

theorem touch : ((G.touch s).card:ℝ) ≤ 512 := by
  exact_mod_cast (show (G.touch s).card ≤ 512 by linarith only [b.small,G.touch_cap s])

end Transition

theorem adjust_exact {B : Sq (States I K)} (h : Commute G.initial B) (g : ℝ) :
    (G.adjust g B)ᵀ * lie (G.ham g) (G.adjust g B) =
      g • (Bᵀ * lie G.remainder B) -
      g^2 • ((G.jerk B)ᵀ * lie G.remainder B + Bᵀ * lie G.hopping (G.jerk B)) +
      g^3 • ((G.jerk B)ᵀ * lie G.hopping (G.jerk B)) := by
  have hh : lie G.initial (G.jerk B) = lie (G.hopping-G.remainder) B := by
    rw [G.rem_eq]
    exact first_correct h G.cancel
  have he : lie (G.ham g) (G.adjust g B) =
      g • lie G.remainder B - g^2 • lie G.hopping (G.jerk B) := by
    rw [adjust,ham,lie_sub,lie_both,lie_scale,lie_eq_zero h,zero_add,lie_smul,lie_both,hh,
      lie_diff,lie_scale]
    module
  rw [he,adjust]
  simp only [transpose_sub,transpose_smul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
  module

end HHM.System
