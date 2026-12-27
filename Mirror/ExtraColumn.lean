module

public import Mirror.Scan
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A number-operator commutator at the top row still needs an extra, uncompressed displacement coefficient. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped ComplexConjugate
open scoped Kronecker
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {H : Sq I} {A B : CM I} {s : ℝ}

variable {K : ℕ}

def shifted (K : ℕ) (r : ℝ) (f : Ph K → ℕ) : Sq (Ph K) :=
  Matrix.of fun n j => shift r (f j) n

theorem shifted_norm {f : Ph K → ℕ} (hf : Function.Injective f) (r : ℝ) :
    ‖shifted K r f‖ ≤ 1 := by
  rw [← norm_tr]
  apply matrix_cap _ zero_le_one
  intro v
  have he : ((shifted K r f)ᵀ *ᵥ v) = fun i => component (-r) v (f i) := by
    funext i
    simp only [mulVec,dotProduct,component,shifted,of_apply,transpose_apply,shift_swap r,mul_comm]
  rw [one_pow,one_mul,he]
  have hu := sum_le_hasSum (univ.image f) (fun _ _ => sq_nonneg _) (component_sum (-r) v)
  rw [sum_image hf.injOn] at hu
  simpa only [sq,dotProduct] using hu

def lower (j : Ph K) : ℕ := if j.val = 0 then K else j.val-1

theorem lower_inj : Function.Injective (@lower K) := by
  intro a b h
  simp only [lower] at h
  apply Fin.ext
  have := a.isLt
  have := b.isLt
  split_ifs at h <;> omega

def rootLevel (K d : ℕ) : Sq (Ph K) := diagonal fun j => Real.sqrt (↑(j.val+d):ℝ)

theorem root_gram (K d : ℕ) :
    (rootLevel K d)ᵀ * rootLevel K d = levelOp K + (d:ℝ) • 1 := by
  rw [rootLevel,diagonal_transpose,diagonal_mul_diagonal,levelOp]
  ext i j
  by_cases h : i = j
  · subst j
    simp [← sq]
    exact Real.sq_sqrt (by positivity)
  simp [h]

theorem level_lie (K : ℕ) (r : ℝ) :
    lie (levelOp K) (displacement K r) = r^2 • displacement K r +
      r • (shifted K r (fun j => j.val+1) * rootLevel K 1 +
        shifted K r lower * rootLevel K 0) := by
  ext i j
  simp only [lie,levelOp,displacement,rootLevel,shifted,Matrix.sub_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,diagonal_mul,mul_diagonal,of_apply,Nat.add_zero,shift_swap r]
  have h := shifted_level (-r) i.val j.val
  by_cases h0 : j.val = 0
  · simp only [h0,Nat.cast_zero,Real.sqrt_zero,zero_mul,mul_zero] at *
    linarith only [h]
  rw [lower,ite_eq_right h0]
  linarith only [h]

end HHM.RT
