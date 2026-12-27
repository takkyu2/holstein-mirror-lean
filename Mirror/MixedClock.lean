module

public import Mirror.ClockCharge
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two consequences of the spectral row inequality, including the possibly degenerate midpoint. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Mirror Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open Filter Topology
namespace HHM.Test
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Word Time.Band
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {H A B : Sq I}
    {β p t R : ℝ} {N : ℕ}

/-- A single off-diagonal row sum for the marked heat circle. -/
def Priced (H : Sq I) (β : ℝ) (B : Sq I) (p : ℝ) : Prop :=
  Bᵀ = B ∧ ∃ N, Fits β N ∧ ∃ u : Fin (N+1), Band.row H β B u ≤ p

theorem Priced.quantum (hp : Priced H β B p) (hH : H.IsSymm) (ha : Aᵀ = A) (s : ℝ) :
    4*s * fluctuating H β B A ≤ s^2*state H β (double H A) + p := by
  obtain ⟨hb,_,hh,u,hu⟩ := hp
  exact (row_ineq hH hh ha hb u s).trans (add_le_add le_rfl hu)

theorem Priced.mid (hp : Priced H β B p) (hH : H.IsSymm) :
    β * Time.pair H β (β/2) B B ≤ 2*p := by
  obtain ⟨hb,_,hh,u,hu⟩ := hp
  have he := (center_ineq hH hb β u).trans hu
  linarith only [he,mul_le_mul_of_nonneg_right hh.thin (time_lower hH hb β (β/2))]

theorem pair_cauchy (hH : H.IsSymm) (hb : Bᵀ = B) (ha : Aᵀ = A) (β t : ℝ) :
    Time.pair H β t B A ^2 ≤ Time.pair H β t B B * Time.pair H β t A A := by
  let a := Time.pair H β t A A
  let b := Time.pair H β t B B
  let c := Time.pair H β t B A
  have he (s : ℝ) : 0 ≤ b-2*s*c+s^2*a := by
    have ht := time_lower hH (show (B-s • A)ᵀ = B-s • A by
      rw [transpose_sub,transpose_smul,ha,hb]) β t
    have hh := pair_flip hH ha hb β t
    unfold a b c
    simp only [Time.pair,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      trace_sub,trace_smul,smul_eq_mul,div_eq_mul_inv] at ht hh ⊢
    linarith only [ht,congrArg (s*·) hh]
  change c^2 ≤ b*a
  have hu : 0 ≤ a := time_lower hH ha _ _
  by_cases h : a = 0
  · rw [h,mul_zero]
    by_cases hc : c = 0
    · rw [hc]; norm_num
    have hh := he ((b+1)/(2*c))
    rw [h,mul_zero] at hh
    rw [show 2*((b+1)/(2*c))*c = b+1 by field_simp] at hh
    linarith only [hh]
  have hh := he (c/a)
  field_simp at hh
  nlinarith only [hh,hu]

theorem Priced.mix_mid (hp : Priced H β B p) (hH : H.IsSymm) (ha : Aᵀ = A)
    (hb : 0 ≤ β) (hh : ‖A‖ ≤ R) :
    β * Time.pair H β (β/2) B A ^2 ≤ 2*p * R^2 := by
  have he := part_cost H hH (show 0 ≤ β/2 by positivity) (by linarith : β/2 ≤ β) hh hh
  refine (mul_le_mul_of_nonneg_left (pair_cauchy hH hp.1 ha β (β/2)) hb).trans ?_
  rw [← mul_assoc,sq R]
  exact mul_le_mul (hp.mid hH) (abs_le.mp he).2 (time_lower hH ha β (β/2))
    ((mul_nonneg hb (time_lower hH hp.1 _ _)).trans (hp.mid hH))

end HHM.Test
