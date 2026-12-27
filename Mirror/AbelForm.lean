module

public import Mirror.EnergyLine
public import Mirror.Abel
public import Mirror.Weights
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The finite Abel form is positive, bilinear and decreasing in its positive rate. -/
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

variable {X Y : Sq I} {η ν β : ℝ} {U V : Type} [Fintype U] [Fintype V]

theorem fourier_mix (h : H.IsSymm) (A : U → Sq I) (f : U → ℝ) (i j : I) :
    fourier h (mix A f) i j = ∑ u, f u * fourier h (A u) i j := by
  simp only [mix,fourier,act,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

theorem spectral_mix (h : H.IsSymm) (β : ℝ) (w : ℝ → ℝ) (A : U → Sq I) (f : U → ℝ)
    (Y : Sq I) :
    spectral h β w (mix A f) Y = ∑ u, f u * spectral h β w (A u) Y := by
  simp only [spectral,fourier_mix,← mul_div_assoc,← Finset.sum_div,Finset.mul_sum,Finset.sum_mul]
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun u _ => by ring

theorem abel_mix (h : H.IsSymm) (β : ℝ) (he : 0 < η)
    (A : U → Sq I) (B : V → Sq I) (f : U → ℝ) (g : V → ℝ) :
    abel H β η (mix A f) (mix B g) =
      ∑ u, ∑ v, f u * g v * abel H β η (A u) (B v) := by
  rw [abel_modes h β he,spectral_mix]
  refine sum_congr rfl fun u _ => ?_
  rw [← abel_modes h β he,abel_symm h β he,abel_modes h β he,spectral_mix,Finset.mul_sum]
  exact sum_congr rfl fun v _ => by rw [← abel_modes h β he,abel_symm h β he,mul_assoc]

theorem response_eq (β η x y : ℝ) :
    weight β x y * response η (y-x) =
      weight β x y * (y-x) / ((y-x)^2 + η^2) := (mul_div_assoc ..).symm

theorem abel_pos [Nonempty I] (h : H.IsSymm) (hb : 0 ≤ β) (he : 0 < η) (X : Sq I) :
    0 ≤ abel H β η X X := by
  rw [abel_modes h β he,spectral]
  refine div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => ?_) (positive h β).le
  rw [response_eq,mul_assoc,← sq]
  exact mul_nonneg (div_nonneg (weight_pos hb ..) (by positivity)) (sq_nonneg _)

theorem abel_anti [Nonempty I] (h : H.IsSymm) (hb : 0 ≤ β)
    (he : 0 < η) (hn : η ≤ ν) (X : Sq I) : abel H β ν X X ≤ abel H β η X X := by
  rw [abel_modes h β (he.trans_le hn),abel_modes h β he,spectral,spectral]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
    (positive h β).le
  rw [response_eq,response_eq,mul_assoc,← sq,mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (weight_pos hb ..)
    (by positivity) (add_le_add le_rfl (pow_le_pow_left₀ he.le hn 2))) (sq_nonneg _)

end HHM.RT
