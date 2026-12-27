module

public import Plaquette.TracePower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Heat-kernel identities and operator-norm decay in a finite matrix algebra.
An auxiliary spectral lower bound yields the semigroup norm estimate. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor


variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace Time


variable {H X : Sq κ}

open scoped Matrix.Norms.Operator in
theorem heat_through {K : Sq κ} (h : SemiconjBy X K H) (t : ℝ) :
    X * heat K t = heat H t * X := by
  have he : SemiconjBy X ((-t) • K) ((-t) • H) := by
    rw [SemiconjBy,Matrix.mul_smul,Matrix.smul_mul,h.eq]
  exact he.exp_right

theorem heat_kills (h : H*X = 0) (t : ℝ) : heat H t * X = X := by
  have he := heat_through (show SemiconjBy X 0 H by rw [SemiconjBy,h,mul_zero]) t
  rw [heat,smul_zero,exp_zero,mul_one] at he
  exact he.symm

theorem heat_shift (h : Commute H X) (t : ℝ) :
    heat (H+X) t = heat H t * heat X t := by
  rw [heat,heat,heat,smul_add]
  exact Matrix.exp_add_of_commute _ _ ((h.smul_left _).smul_right _)

variable [Nonempty κ]

theorem change_basis (h : H.IsSymm) (X : Sq κ) :
    ‖X‖ ≤ ‖fourier h X‖ := by
  have hh : ‖Q h‖ ≤ 1 := by
    have he := gram_norm (Q h)
    rw [unitL,norm_one] at he
    nlinarith only [he]
  have ht : ‖(Q h)ᵀ‖ ≤ 1 := (norm_tr _).le.trans hh
  have he := product_le (product_le hh (le_refl ‖fourier h X‖)) ht
  rw [one_mul,mul_one] at he
  exact (congrArg norm (inverse_fourier h X).symm).trans_le he

theorem semigroup_decay (h : H.IsSymm) {d : ℝ}
    (hl : ∀ x, d * (x ⬝ᵥ x) ≤ x ⬝ᵥ (H *ᵥ x)) {t : ℝ} (ht : 0 ≤ t) :
    ‖heat H t‖ ≤ Real.exp (-t*d) := by
  refine (change_basis h _).trans ?_
  rw [fourier_heat,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
  intro i
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  have hh := hl (mode h i)
  rw [mode_eigen,dotProduct_smul,mode_norm,smul_eq_mul,mul_one,mul_one] at hh
  exact mul_le_mul_of_nonpos_left hh (neg_nonpos.mpr ht)

end Time
end Lattice
end Plaquette
