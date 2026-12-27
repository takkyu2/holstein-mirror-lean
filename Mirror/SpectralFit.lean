module

public import Mirror.Clamp
public import Mirror.Hilbert
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Scalar functional calculus in each section, with an error estimate depending only on the first moment of the input. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped ComplexConjugate
open HHM.Full
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {H : Sq I} {A B : CM I} {s : ℝ}

variable (h : H.IsSymm)

def func (f : ℝ → ℝ) : Sq I := Tensor.inverse h (diagonal (fun i => f (level h i)))

theorem func_diag (f : ℝ → ℝ) :
    fourier h (func h f) = diagonal (fun i => f (level h i)) := fourier_inverse h _

theorem func_norm [Nonempty I] {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ 1) : ‖func h f‖ ≤ 1 := by
  have ht : ‖Q h‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [← gram_norm,unitL,norm_one,one_pow]
  have hd : ‖diagonal (fun i => f (level h i))‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
      rw [Real.norm_eq_abs]; exact hf _
  exact (product_le (product_le ht hd) ((norm_tr _).le.trans ht)).trans (by norm_num)

theorem func_add (f g : ℝ → ℝ) : func h (fun x => f x + g x) = func h f + func h g := by
  have he : diagonal (fun i => f (level h i) + g (level h i)) =
      diagonal (fun i => f (level h i)) + diagonal (fun i => g (level h i)) := by
    ext i j; by_cases hi : i = j <;> simp [hi]
  simp only [func,Tensor.inverse,act,he,Matrix.mul_add,Matrix.add_mul]

theorem func_heat (n : ℕ) (a : ℝ) :
    func h (fun x => a * Real.exp (-x)^n) = a • heat H n := by
  apply fourier_inj h
  have hh (X : Sq I) : fourier h (a • X) = a • fourier h X := by
    simp only [fourier,act,Matrix.mul_smul,Matrix.smul_mul]
  rw [func_diag,hh,fourier_heat,← diagonal_smul]
  congr 1
  funext i
  rw [Pi.smul_apply,smul_eq_mul,← Real.exp_nat_mul,neg_mul,mul_neg]

theorem charge_trace (A D : Sq I) (v : I → ℝ) (hv : fourier h D = diagonal v) :
    (Aᵀ * (D * A)).trace =
      ∑ i, ∑ j, v i * fourier h A i j ^ 2 := by
  rw [← trace_fourier h,fourier_mul,fourier_mul,fourier_transpose,hv,trace,sum_comm]
  exact sum_congr rfl fun i _ => by
    rw [diag_apply,Matrix.mul_apply]
    exact sum_congr rfl fun j _ => by rw [transpose_apply,diagonal_mul]; ring

theorem cost_trace (A : Sq I) (B : ℝ) :
    (Aᵀ * (H*A)).trace + B*(Aᵀ*A).trace =
      ∑ i, ∑ j, (level h i+B) * fourier h A i j ^ 2 := by
  have hh : fourier h 1 = diagonal (fun _ => 1) := by
    rw [fourier,act,Matrix.mul_one,transpose_transpose,unitL,diagonal_one]
  have h' := charge_trace h A _ _ hh
  rw [one_mul] at h'
  rw [charge_trace h A H _ (fourier_base h),h']
  simp only [add_mul,one_mul,sum_add_distrib,Finset.mul_sum]

theorem cost_err {Ω : Type} [DecidableEq Ω] (e : I ↪ Ω) (A : Sq I) (f g : ℝ → ℝ) (ε B : ℝ)
    (hc : ∀ i, (f (level h i) - g (level h i))^2 ≤ ε^2*(level h i+B)) :
    dist (put e (func h f*A)) (put e (func h g*A)) ^ 2 ≤
      ε^2*((Aᵀ * (H*A)).trace + B * (Aᵀ*A).trace) := by
  let F := func h f - func h g
  have hh : fourier h (Fᵀ * F) = diagonal
      (fun i => (f (level h i)-g (level h i))^2) := by
    rw [fourier_mul,fourier_transpose,show fourier h F =
      diagonal (fun i => f (level h i)-g (level h i)) by
        simp only [F,fourier_sub,func_diag,diagonal_sub],
      diagonal_transpose,diagonal_mul_diagonal]
    simp only [sq]
  rw [dist_eq_norm,← put_sub,← Matrix.sub_mul,put_norm,transpose_mul,
    Matrix.mul_assoc,← Matrix.mul_assoc (func h f - func h g)ᵀ,
    charge_trace h A _ _ hh,cost_trace h,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact sum_le_sum fun j _ => (mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)).trans_eq
    (mul_assoc ..)

end HHM.RT
