module

public import Mirror.HeatLoss
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A bounded local probe retains its correlation with a low-cost observable after an arbitrarily long fixed Gaussian average. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped ComplexConjugate
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {H : Sq I} {A B : CM I} {s : ℝ}

variable [Nonempty I] {β : ℝ} {X Y : Sq I}

theorem blur_energy (h : H.IsSymm) (hb : 1 ≤ β) (a : ℝ) (X : Sq I) :
    state H β ((smooth h a X-X)ᵀ * (smooth h a X-X)) ≤ penalty a * cost H β X X := by
  rw [state_modes h,cost_modes h,spectral,← mul_div_assoc,fourier_mul,fourier_transpose,
    fourier_sub]
  apply div_le_div_of_nonneg_right _ (positive h β).le
  simp only [Matrix.mul_apply,transpose_apply,Matrix.sub_apply,Finset.mul_sum,smooth_diag,id]
  conv_lhs => rw [sum_comm]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    convert mul_le_mul_of_nonneg_right (blur_price hb a (level h i) (level h j))
      (sq_nonneg (fourier h X i j)) using 1 <;> ring

theorem blur_keep (h : H.IsSymm) (hb : 1 ≤ β) (a : ℝ) (X : Sq I) (hy : ‖Y‖ ≤ 1) :
    (state H β (Y*smooth h a X) - state H β (Y*X))^2 ≤ penalty a * cost H β X X := by
  have hl := Time.law h β
  have ht : state H β ((Yᵀ)ᵀ * Yᵀ) ≤ 1 :=
    (le_abs_self _).trans ((hl.bound _).trans ((product_le (by rwa [transpose_transpose] : ‖(Yᵀ)ᵀ‖ ≤ 1)
      (by rwa [norm_tr] : ‖Yᵀ‖ ≤ 1)).trans (by norm_num)))
  have hh := (hl.cauchy_sq Yᵀ (smooth h a X-X)).trans
    (mul_le_of_le_one_left (hl.square _) ht)
  rw [transpose_transpose,Matrix.mul_sub,map_sub] at hh
  exact hh.trans (blur_energy h hb a X)

end HHM.RT
