module

public import Mirror.PriceBand
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Real Gaussian energy filtering and its exact action in the eigenbasis. -/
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

variable (h : H.IsSymm) (a : ℝ) (X : Sq I)
def smooth := Tensor.inverse h (Matrix.of fun i j =>
    blur a (level h j-level h i) * fourier h X i j)

theorem smooth_diag (i j : I) :
    fourier h (smooth h a X) i j = blur a (level h j-level h i) * fourier h X i j := by
  rw [smooth,fourier_inverse,of_apply]

theorem smooth_twice (b : ℝ) :
    smooth h a (smooth h b X) = smooth h (Real.sqrt (a^2+b^2)) X := by
  apply fourier_inj h
  ext i j
  rw [smooth_diag,smooth_diag,smooth_diag,← mul_assoc,blur,blur,blur,← Real.exp_add,
    mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  congr 2; ring

theorem smooth_sym {X : Sq I} (hx : Xᵀ = -X) : (smooth h a X)ᵀ = -smooth h a X := by
  have hn (Y : Sq I) : fourier h (-Y) = -fourier h Y := by
    simp only [fourier,act,neg_mul,mul_neg]
  apply fourier_inj h
  ext i j
  rw [fourier_transpose,transpose_apply,hn,Matrix.neg_apply,smooth_diag,smooth_diag,
    ← neg_sub (level h j),blur_even,← transpose_apply (fourier h X) i j,
    ← fourier_transpose,hx,hn,Matrix.neg_apply,mul_neg]

theorem smooth_comm (β : ℝ) (B : Sq I) :
    state H β (lie (smooth h a X) Bᵀ) = spectral h β (blur a) X B := by
  rw [state_comm h,spectral,spectral]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [smooth_diag]; ring

end HHM.RT
