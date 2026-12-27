module

public import Mirror.Coherent
public import Mirror.Dominated
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform bound for the second moment at each fixed occupation state. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
open scoped Kronecker
namespace HHM.Full

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {K : ℕ}

theorem offdiag {a b : States I K} (h : a ≠ b) (ω : ℝ) (x : I) :
    siteHam K ω x a b = 0 := by
  obtain ⟨s,z⟩ := a
  obtain ⟨t,w⟩ := b
  have hh : localPh x (levelOp K) z w = 0 ∨ z = w := by
    simp only [localPh,levelOp,of_apply,diagonal_apply]
    split
    · next h1 =>
      split
      · next h2 =>
        right; exact funext fun y => by
          by_cases hy : y = x
          · subst y; exact h2
          exact h1 y hy
      left; rfl
    left; rfl
  simp only [siteHam,oscillator,oddSite,kronecker_apply,Matrix.add_apply,Matrix.smul_apply,
    Mirror.hub,number,diagonal_mul_diagonal,Matrix.sub_apply,diagonal_apply,Matrix.one_apply]
  by_cases hs : s = t
  · subst t
    have hz : z ≠ w := by simpa using h
    simp [hh.resolve_right hz,hz]
  simp [hs]

theorem col_bound (A : Sq I) (i : I) :
    ∑ j, (A j i)^2 ≤ ‖A‖^2 := by
  have he := norm_form A (Pi.single i 1)
  simpa [dotProduct,mulVec,Pi.single_apply,sq] using he

theorem second_moment {H V : Sq I} (h : H.IsSymm) (i : I)
    (hz : ∀ j, j ≠ i → H j i = V j i) :
    (H*H) i i ≤ (H i i)^2 + ‖V‖^2 := by
  have he : (H*H) i i ≤ ∑ j, ((if j = i then (H i i)^2 else 0) + (V j i)^2) := by
    rw [Matrix.mul_apply]
    apply sum_le_sum
    intro j _
    have hh : H i j = H j i := congrArg (fun A : Sq I => A j i) h.eq
    rw [hh]
    by_cases hi : j = i
    · subst j; simp only [ite_true,sq]; exact le_add_of_nonneg_right (mul_self_nonneg _)
    rw [ite_eq_right hi,zero_add,hz _ hi,sq]
  rw [sum_add_distrib] at he
  simpa using he.trans (add_le_add_right (col_bound V i) _)

theorem per_state (G : Net I E) (ω r t : ℝ) (i : States I K) :
    (G.full K ω r t * G.full K ω r t) i i ≤ (G.full K ω r t i i)^2 +
      (|t| * ((Fintype.card E:ℝ)*16))^2 := by
  let V := t • ∑ e, G.T K r e
  have hn : ‖V‖ ≤ |t| * ((Fintype.card E:ℝ)*16) := by
    unfold V
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (sum_norm fun e => G.T_norm K r e) (abs_nonneg _)
  have hh : (G.full K ω r t).IsSymm := by
    simp only [IsSymm,Net.full,Net.base,transpose_add,transpose_smul,transpose_sum,
      fun i => (Atom.site_symm i K ω).eq,G.T_eq]
  refine (second_moment (V:=V) hh i ?_).trans
    (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hn 2) _)
  intro j hj
  simp only [Net.full,Net.base,Matrix.add_apply,Matrix.sum_apply,offdiag hj,
    sum_const_zero,zero_add,V]

end HHM.Full
