module

public import Mirror.Waves
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The complex Heisenberg group in the real eigenbasis of the zero-field Hamiltonian. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped ComplexConjugate
open NormedSpace
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {H : Sq I} {A B : CM I} {s : ℝ}

variable (h : H.IsSymm)

def cU : (CM I)ˣ :=
  ⟨liftR (Q h)ᵀ,liftR (Q h),by rw [← liftR_mul,unitL,liftR_one],
    by rw [← liftR_mul,unitR,liftR_one]⟩

def spectrum (A : CM I) := ↑(cU h) * A * ↑(cU h)⁻¹
theorem spec_real (A : Sq I) : spectrum h (liftR A) = liftR (fourier h A) := by
  change liftR (Q h)ᵀ * liftR A * liftR (Q h) = _
  rw [← liftR_mul,← liftR_mul,fourier,act,transpose_transpose]

theorem spec_unit : (↑((cU h)⁻¹) : CM I) * ↑(cU h) = 1 := (cU h).inv_val

theorem spec_mul (A B : CM I) : spectrum h (A*B) = spectrum h A * spectrum h B := by
  rw [spectrum,spectrum,spectrum]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (↑((cU h)⁻¹) : CM I) (↑(cU h) : CM I),spec_unit,one_mul]

theorem spec_sub (A B : CM I) : spectrum h (A-B) = spectrum h A - spectrum h B := by
  simp only [spectrum,Matrix.mul_sub,Matrix.sub_mul]

theorem spec_trace (A : CM I) : (spectrum h A).trace = A.trace := by
  rw [spectrum,trace_mul_comm,← Matrix.mul_assoc,spec_unit,one_mul]

theorem spec_inj : Function.Injective (spectrum h) := by
  intro X Y he
  have hh (A : CM I) : (↑(cU h)⁻¹ : CM I) * spectrum h A * ↑(cU h) = A := by
    rw [spectrum,← Matrix.mul_assoc,← Matrix.mul_assoc,spec_unit,one_mul,
      Matrix.mul_assoc,spec_unit,Matrix.mul_one]
  rw [← hh X,he,hh]

theorem spec_wave (t : ℝ) :
    spectrum h (wave H t) = diagonal fun i => Complex.exp (t*Complex.I*level h i) := by
  rw [wave,spectrum,← Matrix.exp_units_conj]
  have hh : (↑(cU h) : CM I) * (t • gen H) * ↑(cU h)⁻¹ =
      diagonal (fun i => (t:ℂ)*Complex.I*level h i) := by
    rw [gen,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul]
    change t • Complex.I • spectrum h (liftR H) = _
    rw [spec_real,fourier_base]
    ext i j
    by_cases he : i = j
    · subst i; simp [Complex.real_smul,mul_assoc]
    simp [he]
  rw [hh,Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Complex.exp_eq_exp_ℂ]
  exact (map_exp (Pi.evalRingHom (fun _ : I => ℂ) i) (continuous_apply i) _)

theorem spec_tau (t : ℝ) (X : Sq I) (i j : I) :
    spectrum h (tau H t (liftR X)) i j =
      Complex.exp (↑(t*(level h i-level h j))*Complex.I) * fourier h X i j := by
  rw [tau,spec_mul,spec_mul,spec_wave,spec_wave,spec_real,mul_diagonal,diagonal_mul,
    mul_right_comm,← Complex.exp_add,liftR_apply]
  push_cast; congr 2; ring

theorem mean_spec (β : ℝ) (A : CM I) :
    mean H β A =
      (∑ i, (↑(Real.exp (-β * level h i)):ℂ) * spectrum h A i i) / ↑(partition H β) := by
  rw [mean,← spec_trace h,spec_mul,spec_real,fourier_heat,trace]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply,sum_eq_single_of_mem i (mem_univ i),liftR_apply,diagonal_apply_eq]
  intro j _ hj
  simp [hj.symm]

end HHM.RT
