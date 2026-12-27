module

public import Mirror.RightHeat
public import Mirror.Remainder
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform lower edge and compatibility of the first-moment form on every fixed input. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
namespace HHM.Full.Tower
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {M : ℕ → Type} {Ω : Type} {T : Tower M Ω}
  [DecidableEq Ω] [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
    {A B H : ∀ k, Sq (M k)} {k l n : ℕ} {C : ℝ}

omit [DecidableEq Ω] in
theorem edge (h : T.Domain H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k i, -B ≤ level (h.1 k) i := by
  obtain ⟨c,hc⟩ := h.2.2 1 zero_lt_one
  refine ⟨|c|,abs_nonneg _,fun k i => ?_⟩
  have hh := (mode_cap (h.1 k) i).trans ((hc k).trans (le_abs_self _))
  linarith only [hh,Real.add_one_le_exp (-level (h.1 k) i)]

omit [∀ k, DecidableEq (M k)] in
theorem mass_stable (h : n ≤ k) (D : Sq (M n)) (ha : T.MatrixField A) :
    let X := clip (T.loc k) (put (T.loc n) D)
    (Xᵀ * (A k * X)).trace = (Dᵀ * (A n * D)).trace := by
  intro X
  have hh := put_nested (T.loc n) (T.loc k) (T.more h) (T.agree h) D (A k * X)
  rw [real_inner_comm,against] at hh
  unfold X at hh
  rw [T.consistent ha h le_rfl,cut_put,← trace_transpose,transpose_mul,
    transpose_transpose] at hh
  exact hh

theorem size_stable (T : Tower M Ω) (h : n ≤ k) (D : Sq (M n)) :
    let X := clip (T.loc k) (put (T.loc n) D)
    (Xᵀ * X).trace = (Dᵀ * D).trace := by
  have he : T.MatrixField (fun i => (1 : Sq (M i))) := by
    intro a b h
    ext i j
    simp [Matrix.one_apply]
  simpa only [one_mul] using mass_stable h D he

omit [∀ k, DecidableEq (M k)] in
theorem put_add (e : M k ↪ Ω) (X Y : Sq (M k)) : put e (X + Y) = put e X + put e Y := by
  simp only [put,Matrix.add_apply,lp.single_add,sum_add_distrib]

omit [∀ k, DecidableEq (M k)] in
theorem put_scale (e : M k ↪ Ω) (a : ℝ) (X : Sq (M k)) :
    put e (a • X) = a • put e X := by
  simp only [put,Matrix.smul_apply,lp.single_smul,Finset.smul_sum]

end HHM.Full.Tower
