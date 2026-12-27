module

public import Mirror.Weights
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-! Spatial averaging. Positivity of the uniform double commutator
allows one-point estimates in the centered inequality. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice Plaquette.Lattice.Time
open Plaquette.Crystal Plaquette.Crystal.Flow
namespace HHM
variable {I X M : Type} [Fintype X] [Fintype I] [DecidableEq I]
    [AddCommGroup M] [Module ℝ M]

def avg (A : X → M) := (Fintype.card X:ℝ)⁻¹ • ∑ x, A x

theorem avg_sub (A B : X → M) :
    avg (fun x => A x - B x) = avg A - avg B := by
  simp only [avg,sum_sub_distrib,smul_sub]

theorem avg_add (A B : X → M) :
    avg (fun x => A x + B x) = avg A + avg B := by
  simp only [avg,sum_add_distrib,smul_add]

theorem avg_scale (A : X → M) (a : ℝ) : avg (fun x => a • A x) = a • avg A := by
  rw [avg,avg,← Finset.smul_sum,smul_comm]

theorem avg_mul (A : X → ℝ) (a : ℝ) : avg (fun x => a * A x) = a * avg A := avg_scale A a

omit [Fintype I] [DecidableEq I] in
theorem avg_map (μ : Sq I →ₗ[ℝ] ℝ) (A : X → Sq I) :
    avg (fun x => μ (A x)) = μ (avg A) := by rw [avg,avg,map_smul,map_sum]

theorem avg_mono {A B : X → ℝ} (h : ∀ x, A x ≤ B x) : avg A ≤ avg B :=
  mul_le_mul_of_nonneg_left (sum_le_sum (fun x _ => h x)) (by positivity)

omit [Fintype I] [DecidableEq I] in
theorem avg_tr {A : X → Sq I} (h : ∀ x, (A x)ᵀ = A x) : (avg A)ᵀ = avg A := by
  simp only [avg,transpose_smul,transpose_sum,h]

omit [DecidableEq I] in
theorem avg_left (A : Sq I) (B : X → Sq I) :
    avg (fun i => A * B i) = A * avg B := by rw [avg,avg,Matrix.mul_smul,Finset.mul_sum]

omit [DecidableEq I] in
theorem avg_right (A : X → Sq I) (B : Sq I) :
    avg (fun i => A i * B) = avg A * B := by rw [avg,avg,Matrix.smul_mul,Finset.sum_mul]

omit [DecidableEq I] in
theorem avg_lie (H : Sq I) (A : X → Sq I) : avg (fun x => lie H (A x)) = lie H (avg A) := by
  simp only [lie,avg_sub,avg_left,avg_right]

omit [Fintype I] [DecidableEq I] in
theorem mix_centered {d : ℕ} (A : Cube d → Sq I) (x : Cube d) :
    mix A (Test.centered x) = A x - avg A := by
  simp only [mix,Test.centered,atomAt,sub_smul,sum_sub_distrib,ite_smul,zero_smul,one_smul,
    sum_ite_eq,mem_univ,ite_true,← Finset.smul_sum]
  rfl

variable [Nonempty X]

theorem avg_const (x : M) : avg (fun _ : X => x) = x := by
  rw [avg,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    inv_mul_cancel₀ (by positivity : (Fintype.card X:ℝ) ≠ 0),one_smul]

theorem avg_le {c : ℝ} {A : X → ℝ} (h : ∀ x, A x ≤ c) : avg A ≤ c :=
  (avg_mono h).trans_eq (avg_const _)

omit [DecidableEq I] in
theorem avg_cov (A B : X → Sq I) :
    avg (fun x => (A x-avg A)*(B x-avg B)) = avg (fun x => A x * B x) - avg A * avg B := by
  simp only [Matrix.mul_sub,Matrix.sub_mul,avg_sub,avg_left,avg_right,avg_const]
  abel

def moment (μ : Sq I →ₗ[ℝ] ℝ) (A : X → Sq I) := avg (fun x => μ (A x * A x))
def debit (μ : Sq I →ₗ[ℝ] ℝ) (H : Sq I) (A : X → Sq I) := avg (fun x => μ (double H (A x)))

omit [DecidableEq I] in
theorem var_moment (μ : Sq I →ₗ[ℝ] ℝ) (A : X → Sq I) :
    moment μ (fun x => A x-avg A) = moment μ A - μ (avg A * avg A) := by
  rw [moment,moment,avg_map,avg_cov,map_sub,avg_map]

omit [DecidableEq I] in
theorem var_debit (μ : Sq I →ₗ[ℝ] ℝ) (H : Sq I) (A : X → Sq I) :
    debit μ H (fun x => A x-avg A) = debit μ H A - μ (double H (avg A)) := by
  let B (x : X) := lie H (A x)
  have he (x : X) : lie H (A x-avg A) = B x - avg B := by
    rw [show avg B = lie H (avg A) from avg_lie ..]
    simp only [B,lie,Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [debit,debit,avg_map,avg_map]
  simp only [double,he,show ∀ C D : Sq I, lie C D = C*D-D*C from fun _ _ => rfl]
  change μ (avg (fun x => (A x-avg A)*(B x-avg B) - (B x-avg B)*(A x-avg A))) =
    μ (avg (fun x => A x * B x - B x * A x)) -
      μ (avg A * lie H (avg A) - lie H (avg A) * avg A)
  rw [avg_sub,avg_cov,avg_cov,avg_sub,show avg B = lie H (avg A) from avg_lie ..]
  simp only [map_sub]; abel

end HHM
