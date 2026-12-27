module

public import Mirror.Variance
public import Mirror.MixedClock
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Convex spatial averages and the loss on moving one time argument of a symmetric two-point function. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Mirror Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open Filter Topology
namespace HHM.Test
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Word
variable {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype X] [DecidableEq X] [Nonempty X]
    {H : Sq I} {A B : Sq I} {β t : ℝ}

theorem polarization (hH : H.IsSymm) (ha : Aᵀ = A) (hb : Bᵀ = B)
    (ht : 0 ≤ t) (hu : t ≤ β) :
    state H β (A*B) - Time.pair H β t A B ≥
    -(t/4)*(state H β (double H A) + state H β (double H B)) := by
  have he := time_upper hH ht hu (show (A+B)ᵀ = A+B by rw [transpose_add,ha,hb])
  rw [← pair_zero] at he
  have hx (s : ℝ) :
      Time.pair H β s (A+B) (A+B) =
      Time.pair H β s A A + 2*Time.pair H β s A B + Time.pair H β s B B := by
    have hh := pair_flip hH ha hb β s
    simp only [Time.pair,Matrix.mul_add,Matrix.add_mul,trace_add,add_div] at hh ⊢
    linarith only [hh]
  rw [hx,hx,pair_zero,pair_zero,pair_zero] at he
  linarith only [he,loss hH ha β t,loss hH hb β t]

def spreadCorr (R : Sq X) (q : X → X → ℝ) := avg fun x => ∑ y, R x y * q x y

def Smoothing (R : Sq X) : Prop :=
  (∀ x y, 0 ≤ R x y) ∧ (∀ x, ∑ y, R x y = 1) ∧ (∀ y, ∑ x, R x y = 1)

variable {R : Sq X}
omit [DecidableEq X] in
theorem Smoothing.lower (h : Smoothing R) {q p : X → X → ℝ} {ε : ℝ}
    (hh : ∀ x y, q x y ≤ p x y + ε) :
    spreadCorr R q ≤ spreadCorr R p + ε := by
  have he (x : X) : ∑ y, R x y * q x y ≤ (∑ y, R x y * p x y) + ε := by
    refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hh x y) (h.1 x y)).trans_eq ?_
    rw [show (∑ y, R x y * (p x y + ε)) =
      (∑ y, R x y * p x y) + (∑ y, R x y) * ε by
        simp only [mul_add,sum_add_distrib,Finset.sum_mul],h.2.1,one_mul]
  exact (avg_mono he).trans_eq (by rw [avg_add,avg_const]; rfl)

omit [DecidableEq X] in
theorem Smoothing.loss (h : Smoothing R) (hH : H.IsSymm) {V : X → Sq I}
    (ha : ∀ x, (V x)ᵀ = V x) (ht : 0 ≤ t) (hu : t ≤ β) :
    spreadCorr R (fun x y => Time.pair H β t (V x) (V y)) ≤
    spreadCorr R (fun x y => state H β (V x * V y)) + t/2 * debit (state H β) H V := by
  let D := fun x => state H β (double H (V x))
  have hh := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ =>
    mul_le_mul_of_nonneg_left (show Time.pair H β t (V x) (V y) ≤
      state H β (V x * V y) + (t/4) * (D x + D y) by
        unfold D; linarith only [polarization hH (ha x) (ha y) ht hu]) (h.1 x y)
  have he : (∑ x, ∑ y, R x y * (t/4 * (D x + D y))) = t/2 * ∑ x, D x := by
    have h₁ (x : X) : ∑ y, R x y * D x = D x := by rw [← Finset.sum_mul,h.2.1,one_mul]
    have h₂ (y : X) : ∑ x, R x y * D y = D y := by rw [← Finset.sum_mul,h.2.2,one_mul]
    simp only [mul_left_comm (R _ _) (t/4),mul_add,← Finset.mul_sum,sum_add_distrib,h₁]
    rw [sum_comm (f:=fun x y => R x y * D y)]
    simp only [h₂]
    ring
  simp only [mul_add (R _ _) (state H β _),sum_add_distrib,he] at hh
  unfold spreadCorr avg debit
  simp only [avg,smul_eq_mul]
  unfold D at hh
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (Fintype.card X:ℝ)⁻¹)]

end HHM.Test
