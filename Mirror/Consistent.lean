module

public import Mirror.Tower
public import Mirror.HSBound
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Left multiplication on kernels supported in a fixed finite section.
At successive larger cutoffs the outputs agree on the smaller section. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
namespace HHM.Full

namespace Tower
variable {M : ℕ → Type} {Ω : Type} (T : Tower M Ω)
variable [DecidableEq Ω] [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
    {A B : ∀ k, Sq (M k)} {k l n : ℕ} {C : ℝ}

def vector (A : ∀ k, Sq (M k)) (k : ℕ) := put (T.loc k) (A k)

omit [DecidableEq Ω] [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)] in
theorem entries (ha : T.MatrixField A) (h : k ≤ l) (i j : M k) :
    A l (T.more h i) (T.more h j) = A k i j :=
  congrArg (fun D : Sq (M k) => D i j) (ha h)

omit [∀ k, DecidableEq (M k)] in
theorem consistent (ha : T.MatrixField A) (h : k ≤ l) (pk : n ≤ k) (D : Sq (M n)) :
    (A l * clip (T.loc l) (put (T.loc n) D)).submatrix (T.more h) (T.more h) =
      A k * clip (T.loc k) (put (T.loc n) D) := by
  classical
  ext i j
  rw [submatrix_apply,Matrix.mul_apply,Matrix.mul_apply]
  let f (x : M l) :=
    A l (T.more h i) x * clip (T.loc l) (put (T.loc n) D) x (T.more h j)
  have he : ∑ x ∈ univ.map (T.more h), f x = ∑ x, f x := by
    apply sum_subset (subset_univ _)
    intro x _ hx
    have hh (a : M n) : T.loc l x ≠ T.loc n a := by
      intro hw
      have hm : T.more h (T.more pk a) = x :=
        (T.loc l).injective (by rw [T.agree,T.agree,hw])
      exact hx (mem_map.mpr ⟨_,mem_univ _,hm⟩)
    simp only [f,clip,Matrix.of_apply,put_zero_row _ _ hh,mul_zero]
  change ∑ x, f x = _
  rw [← he,sum_map]
  simp only [f,clip,Matrix.of_apply,T.agree,T.entries ha h]

omit [∀ k, DecidableEq (M k)] in
theorem supported (ha : T.MatrixField A) (D : Sq (M n)) :
    Rising (fun k => actHS (T.loc (k+n)) (A (k+n)) (put (T.loc n) D)) := by
  intro i j hij
  have h := Nat.add_le_add_right hij n
  simp only [actHS]
  rw [put_norm,put_nested _ _ (T.more h) (T.agree h),T.consistent ha h (by omega)]

theorem fixed (ha : T.MatrixField A) (hb : ∀ k, ‖A k‖ ≤ C) (D : Sq (M n)) :
    CauchySeq (fun k => actHS (T.loc k) (A k) (put (T.loc n) D)) := by
  obtain ⟨u,hu⟩ := (T.supported ha D).converges (B:=(C*‖put (T.loc n) D‖)^2)
    (fun k => pow_le_pow_left₀ (norm_nonneg _)
      ((act_norm ..).trans (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))) _)
  exact ((tendsto_add_atTop_iff_nat n).mp hu).cauchySeq

end Tower
end HHM.Full
