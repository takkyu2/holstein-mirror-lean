module

public import Mirror.Selectors
import Mathlib.Tactic.Positivity

/-! The energy denominator for a hop out of the two-site ground
subspace acts only on the two local oscillator numbers. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] (x y : I) (K : ℕ) (ω : ℝ)

def resolvent : Sq (States I K) :=
  ∑ n : Ph K, ∑ m : Ph K, (denom ω (n.val,m.val))⁻¹ • both x y n m

theorem res_diag : resolvent x y K ω =
    diagonal (fun z : States I K => (denom ω ((z.2 x).val,(z.2 y).val))⁻¹) := by
  ext z w
  simp only [resolvent,both,N_diag,diagonal_mul_diagonal,Matrix.sum_apply,Matrix.smul_apply,
    diagonal_apply,smul_eq_mul]
  by_cases h : z = w
  · subst w
    simp [mul_ite]
  simp [h]

theorem res_norm {ω : ℝ} (hw : 0 ≤ ω) : ‖resolvent x y K ω‖ ≤ 1 := by
  rw [res_diag,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
  intro z
  have he := denom_ge ω hw ((z.2 x).val,(z.2 y).val)
  rw [Real.norm_eq_abs,abs_inv,abs_of_pos (zero_lt_one.trans_le he)]
  exact inv_le_one_of_one_le₀ he

theorem res_tr : (resolvent x y K ω)ᵀ = resolvent x y K ω := by
  rw [res_diag,diagonal_transpose]

theorem res_skip {z : I} (hx : z ≠ x) (hy : z ≠ y) : Skip z (resolvent x y K ω) :=
  Skip.many _ _ (fun _ _ => Skip.many _ _ (fun _ _ =>
    ((N_off hx _).mul (N_off hy _)).scale _))

def bed := P x K * P y K

theorem bed_rev {x y : I} (h : x ≠ y) : bed y x K = bed x y K :=
  (off_P h).vacuum.eq

theorem bed_proj {x y : I} (h : x ≠ y) : Projection (bed x y K) where
  symm := by rw [IsSymm,bed,transpose_mul,(P_proj ..).symm.eq,(P_proj ..).symm.eq,
      (off_P h).vacuum.eq]
  idem := by
    rw [bed,← Matrix.mul_assoc,Matrix.mul_assoc (P x K), (off_P h).vacuum.eq,
      ← Matrix.mul_assoc,(P_proj ..).idem,Matrix.mul_assoc,(P_proj ..).idem]

theorem bed_skip {z : I} (hx : z ≠ x) (hy : z ≠ y) : Skip z (bed x y K) :=
  (off_P hx).mul (off_P hy)

theorem bed_left : P x K * bed x y K = bed x y K := by
  rw [bed,← Matrix.mul_assoc,(P_proj ..).idem]

theorem bed_right {x y : I} (h : x ≠ y) : P y K * bed x y K = bed x y K := by
  rw [← bed_rev K h,bed_left]

theorem P_comm {x y : I} (h : x ≠ y) : Commute (P x K) (P y K) :=
  (off_P h.symm).vacuum

end HHM.Atom
