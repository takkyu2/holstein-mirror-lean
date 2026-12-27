module

public import Mirror.SpectralFit
public import Mirror.Kubo
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Real sine and cosine of the Hamiltonian give the imaginary part needed by the physical commutator, with its sign fixed by the order of the two insertions. -/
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

def cosOp (t : ℝ) := func h (fun x => Real.cos (t*x))
def sinOp (t : ℝ) := func h (fun x => Real.sin (t*x))
def swing (t : ℝ) (X : Sq I) :=
  cosOp h t * X * sinOp h t - sinOp h t * X * cosOp h t

theorem swing_diag (t : ℝ) (X : Sq I) (i j : I) :
    fourier h (swing h t X) i j =
      Real.sin (t*(level h j-level h i)) * fourier h X i j := by
  rw [swing,cosOp,sinOp,fourier_sub,fourier_mul,fourier_mul,fourier_mul,fourier_mul,
    func_diag,func_diag,Matrix.sub_apply,mul_diagonal,mul_diagonal,diagonal_mul,diagonal_mul,
    mul_sub,Real.sin_sub]
  ring

theorem state_comm (β : ℝ) (X Y : Sq I) :
    state H β (lie X Yᵀ) = spectral h β (fun _ => 1) X Y := by
  rw [lie,state_modes h,fourier_sub,fourier_mul,fourier_mul,fourier_transpose,spectral]
  congr 1
  simp only [Matrix.sub_apply,Matrix.mul_apply,transpose_apply,mul_sub,Finset.mul_sum,
    sum_sub_distrib,weight,sub_mul,mul_one,mul_assoc]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem line_real (β s : ℝ) (X Y : Sq I) :
    line H β s X Y = state H β (lie (swing h s X) Yᵀ) := by
  rw [line_modes h,state_comm h,spectral,spectral]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [swing_diag]; ring

end HHM.RT
