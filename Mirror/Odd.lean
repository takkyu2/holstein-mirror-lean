module

public import Mirror.Control
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Odd-cell gain. A pointwise inequality on three charge eigenvalues
retains the part lost if the charge square is discarded. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

open scoped Kronecker
def valZ (x : I) (z : States I K) :=
  (if (x,false) ∈ z.1 then (1:ℝ) else 0) +
  (if (x,true) ∈ z.1 then (1:ℝ) else 0) - 1

omit [Fintype I] in
theorem val_bound (x : I) (z : States I K) : |valZ x z| ≤ 1 := by
  unfold valZ
  split <;> split <;> norm_num

theorem diagonalZ (x : I) (K : ℕ) : axisZ x K = diagonal (valZ x) := by
  ext ⟨s,z⟩ ⟨t,w⟩
  simp only [axisZ,charge,number,kronecker_apply,Matrix.sub_apply,Matrix.add_apply,
    diagonal_apply,Matrix.one_apply,Prod.mk.injEq,valZ]
  by_cases hs : s = t <;> by_cases hz : z = w <;> simp [hs,hz]

omit [Fintype I] [DecidableEq I] in
theorem triple_scalar {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    0 ≤ 1 + a*b + a*c + b*c := by
  have hp {t : ℝ} (ht : |t| ≤ 1) : 0 ≤ 1+t := by linarith [(abs_le.mp ht).1]
  have hn {t : ℝ} (ht : |t| ≤ 1) : 0 ≤ 1-t := by linarith [(abs_le.mp ht).2]
  linarith only [mul_nonneg (mul_nonneg (hp ha) (hp hb)) (hp hc),
    mul_nonneg (mul_nonneg (hn ha) (hn hb)) (hn hc)]

variable {μ : Sq (States I K) →ₗ[ℝ] ℝ} (h : Control μ)
include h

theorem Control.triple (a b c : I) : 0 ≤ 1 + zz μ a b + zz μ a c + zz μ b c := by
  rw [zz,zz,zz,← h.one,← map_add,← map_add,← map_add,diagonalZ,diagonalZ,diagonalZ,
    diagonal_mul_diagonal,diagonal_mul_diagonal,diagonal_mul_diagonal]
  apply h.pos
  intro v
  rw [add_mulVec,add_mulVec,add_mulVec,one_mulVec,dotProduct]
  apply sum_nonneg
  intro i _
  simp only [Pi.add_apply,mulVec_diagonal]
  convert mul_nonneg (triple_scalar (val_bound a i) (val_bound b i) (val_bound c i))
    (sq_nonneg (v i)) using 1
  ring

theorem Control.odd (s : Fin 3 → I) : 1 - 3*err ≤ ∑ i, ∑ j, zz μ (s i) (s j) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  norm_num
  rw [h.zz_sym (s 1) (s 0),h.zz_sym (s 2) (s 0),h.zz_sym (s 2) (s 1),
    same_diagonal,same_diagonal,same_diagonal]
  linarith only [h.triple (s 0) (s 1) (s 2),h.even_lower (s 0),h.even_lower (s 1),
    h.even_lower (s 2)]

end HHM.System
