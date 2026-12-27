module

public import Mirror.CutTrace
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact many-body gauge covariance. The conjugation acts only
on occupations, with the electron phase equal to half the pair phase. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator ComplexConjugate
namespace HHM.Gauge
set_option synthInstance.maxSize 8192

variable {I : Type} (f : I → ℝ)

def rotate (A : CM I) := Matrix.of fun i j => phase (f i-f j) 1 * A i j

variable [DecidableEq I] [Fintype I]

def spin : CM I →ₐ[ℂ] CM I := AlgHom.ofLinearMap
  { toFun := rotate f
    map_add' := by intro A B; ext; simp [rotate,mul_add]
    map_smul' := by intro z A; ext; simp [rotate,mul_left_comm] }
  (by
    ext i j
    by_cases h : i = j <;> simp [rotate,Matrix.one_apply,h,phase_zero])
  (by
    intro A B
    change rotate f (A*B) = rotate f A * rotate f B
    ext i j
    simp only [rotate,of_apply,Matrix.mul_apply,Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_mul_mul_comm,phase_mul,sub_add_sub_cancel])

theorem spin_real {A : Sq I} {p : ℝ} (ha : Shift f A p) :
    spin f (liftR A) = phase p 1 • liftR A := by
  ext i j
  change rotate f (liftR A) i j = _
  by_cases hz : A i j = 0
  · simp [rotate,hz]
  simp [rotate,ha i j hz]

theorem spin_hop {A : Sq I} {p : ℝ} (ha : Shift f A p) (x : ℝ) :
    spin f (chargedHop A x) = chargedHop A (x+2*p) := by
  have he (B : Sq I) (z : ℝ) : chargedHop B z =
      phase (z/2) 1 • liftR B + phase (-z/2) 1 • liftR Bᵀ := by simp [phase,chargedHop]
  rw [he,he,map_add,map_smul,map_smul,spin_real f ha,spin_real f ha.transpose,
    smul_smul,smul_smul,phase_mul,phase_mul,
    show x/2+p=(x+2*p)/2 by ring,show -x/2 + -p = -(x+2*p)/2 by ring]

theorem invariant [Nonempty I] (A : CM I) (β : ℝ) :
    Wind.traceZ (spin f A) β = Wind.traceZ A β := by
  have ht (B : CM I) : (spin f B).trace = B.trace := by
    change (rotate f B).trace = _
    simp [trace,rotate,phase_zero]
  have hs (x : ℝ) (B : CM I) : spin f (x • B) = x • spin f B := by
    ext i j
    change rotate f (x • B) i j = (x • rotate f B) i j
    simp only [rotate,of_apply,Matrix.smul_apply,Complex.real_smul]; ring
  have he (B : CM I) : spin f (exp B) = exp (spin f B) :=
    map_exp (spin f) (spin f).toLinearMap.continuous_of_finiteDimensional B
  rw [Wind.traceZ,← map_neg,← hs,← he,ht]
  rfl

end HHM.Gauge
