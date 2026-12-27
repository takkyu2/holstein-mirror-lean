module

public import Mirror.OddWave
public import Mirror.ModesRT
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Real and imaginary parts of the finite propagator, including scalar identities for its strong derivative. -/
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

variable (h : H.IsSymm)

theorem split_wave (t : ℝ) :
    wave H t = liftR (cosOp h t) + Complex.I • liftR (sinOp h t) := by
  apply spec_inj h
  rw [spec_wave]
  have ha (D E : CM I) : spectrum h (D+Complex.I • E) =
      spectrum h D + Complex.I • spectrum h E := by
    rw [spectrum,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
    rfl
  rw [ha,spec_real,spec_real,cosOp,sinOp,func_diag,func_diag]
  ext i j
  by_cases he : i = j
  · subst i
    rw [diagonal_apply_eq,mul_right_comm,← Complex.ofReal_mul,Complex.exp_ofReal_mul_I,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,liftR_apply,liftR_apply,
      diagonal_apply_eq,diagonal_apply_eq,mul_comm Complex.I]
  simp [he]

theorem func_tr (f : ℝ → ℝ) : (func h f)ᵀ = func h f := by
  apply fourier_inj h
  rw [fourier_transpose,func_diag,diagonal_transpose]

theorem func_const (c : ℝ) : func h (fun _ => c) = c • 1 := by
  have hd : diagonal (fun _ : I => c) = c • (1 : Sq I) := by
    ext i j; by_cases he : i = j <;> simp [he]
  simp only [func,Tensor.inverse,act,hd,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,unitR]

theorem ct_zero : cosOp h 0 = 1 := by simp [cosOp,func_const]

theorem st_zero : sinOp h 0 = 0 := by simp [sinOp,func_const]

theorem ct_add (s t : ℝ) :
    cosOp h (s+t) = cosOp h s*cosOp h t - sinOp h s*sinOp h t := by
  apply fourier_inj h
  simp only [cosOp,sinOp,fourier_sub,fourier_mul,func_diag,diagonal_mul_diagonal,
    ← diagonal_sub,add_mul,Real.cos_add]

theorem st_add (s t : ℝ) :
    sinOp h (s+t) = sinOp h s*cosOp h t + cosOp h s*sinOp h t := by
  apply fourier_inj h
  have ha (D E : Sq I) : fourier h (D+E) = fourier h D + fourier h E := by
    simp only [fourier,act,Matrix.mul_add,Matrix.add_mul]
  simp only [sinOp,cosOp,ha,fourier_mul,func_diag,diagonal_mul_diagonal,
    ← diagonal_add,add_mul,Real.sin_add]

theorem ct_neg (s : ℝ) : cosOp h (-s) = cosOp h s := by
  simp only [cosOp,neg_mul,Real.cos_neg]

theorem st_neg (s : ℝ) : sinOp h (-s) = -sinOp h s := by
  have hd (v : I → ℝ) : diagonal (fun i => -v i) = -diagonal v := by
    ext i j; by_cases he : i = j <;> simp [he]
  simp only [sinOp,neg_mul,Real.sin_neg,func,Tensor.inverse,act,hd,Matrix.mul_neg]

def slopeCos (x : ℝ) := -Real.sin (x/2)*Real.sinc (x/2)

theorem slopeCos_zero : slopeCos 0 = 0 := by simp [slopeCos]

theorem slopeCos_bound (x : ℝ) : |slopeCos x| ≤ 1 := by
  rw [slopeCos,abs_mul,abs_neg]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)).trans (Real.abs_sin_le_one _)

theorem sin_slope (x : ℝ) : Real.sin x = Real.sinc x * x := by
  by_cases h0 : x = 0
  · simp [h0]
  rw [Real.sinc_of_ne_zero h0,div_mul_cancel₀ _ h0]

theorem cos_slope (x : ℝ) : Real.cos x - 1 = slopeCos x * x := by
  have he := Real.cos_two_mul' (x/2)
  rw [mul_div_cancel₀ _ (two_ne_zero (α:=ℝ))] at he
  rw [slopeCos,he]
  have hs := sin_slope (x/2)
  linear_combination Real.sin_sq_add_cos_sq (x/2) - 2 * Real.sin (x/2) * hs

theorem func_slope {f g : ℝ → ℝ} (hg : ∀ x, f x - f 0 = g x * x) (s : ℝ) :
    func h (fun x => f (s*x)) - func h (fun x => f (0*x)) =
      s • (func h (fun x => g (s*x)) * H) := by
  have he (D : Sq I) : fourier h (s • D) = s • fourier h D := by
    simp only [fourier,act,Matrix.mul_smul,Matrix.smul_mul]
  apply fourier_inj h
  rw [fourier_sub,he,fourier_mul,func_diag,func_diag,func_diag,fourier_base,
    diagonal_mul_diagonal,← diagonal_smul]
  ext i j
  by_cases hij : i = j
  · subst i
    simp only [Matrix.sub_apply,diagonal_apply_eq,Pi.smul_apply,smul_eq_mul,zero_mul,hg]
    ring
  simp [hij]

end HHM.RT
