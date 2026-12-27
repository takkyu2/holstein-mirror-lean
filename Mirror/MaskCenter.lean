module

public import Mirror.Mask
public import Mirror.CenteredPair
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A centered observable from a time mask, with exact representation away from contact. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Mirror Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open Filter Topology
namespace HHM.Label
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000
open HHM.Test

open Word
variable {I X : Type} [Fintype I] [DecidableEq I] {m K N P : ℕ}
    {δ β r : ℝ} {H : Sq (States I K)} {σ : X → Fin m → I} {W : Fin P → Fin P → ℝ}

structure Balanced (W : Fin P → Fin P → ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  covers : P * δ = span
  zero : ∀ i, W i i = 0
  turn : ∀ i j, W i.rev j.rev = W i j

theorem turn_pigment (hs : Balanced W δ) (a : Ink P) :
    pigment W (inkTurn a) = -pigment W a := by
  rcases a with ⟨p,i,j⟩
  change polarity (!p)*W i.rev j.rev = -(polarity p*W i j)
  rw [hs.turn]
  cases p <;> simp [polarity]

def gather (W : Fin P → Fin P → ℝ) (δ r : ℝ) (H : Sq (States I K)) (β : ℝ) (σ : X → Fin m → I)
    (x : X) {N : ℕ} (i : Fin N) :=
  ∑ a : Ink P, pigment W a • wrap H (span/2) (parcel H β δ r σ x i a)

theorem gather_sym (hs : Balanced W δ) (hH : H.IsSymm) (x : X) (i : Fin N) :
    (gather W δ r H β σ x i)ᵀ = gather W δ r H β σ x i := by
  rw [gather,transpose_sum]
  symm
  rw [← inkTurn.sum_comp]
  refine sum_congr rfl fun a _ => ?_
  rw [turn_pigment hs,transpose_smul,wrap_tr hH]
  by_cases ha : a.2.1 = a.2.2
  · simp [pigment,ha,hs.zero]
  rw [turn_parcel hH x i a ha,neg_smul,wrap,Matrix.mul_neg,Matrix.neg_mul,smul_neg,neg_neg]
  rfl


theorem split_segment (hs : Balanced W δ) {x y : X} {i j : Fin N} (h : i < j) (b : Bool) :
    segment N W r δ H β σ (Test.crossed b x y) (Test.crossed b y x) (Test.crossed b i j) (Test.crossed b j i) =
    holding H β (Lag.delay span i j) (gather W δ r H β σ x i) (gather W δ r H β σ y j) := by
  have he : holding H β (Lag.delay span i j) (gather W δ r H β σ x i)
        (gather W δ r H β σ y j) =
      ∑ a : Ink P, ∑ c : Ink P, pigment W a * pigment W c *
        entry H (train N P) β δ r σ (Test.crossed b (Test.stamp x i a) (Test.stamp y j c))
          (Test.crossed b (Test.stamp y j c) (Test.stamp x i a)) := by
    simp only [place_rows H β δ r σ x y i j h hs.covers,← hold]
    simp only [gather,holding,Finset.sum_mul,Finset.mul_sum,trace_sum,Finset.sum_div]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
    simp only [Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]
    ring
  rw [he]
  cases b
  · rfl
  simp only [Test.crossed,ite_true,segment]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by rw [mul_comm (pigment W c)]

def middle (W : Fin P → Fin P → ℝ) (δ r : ℝ) (H : Sq (States I K)) (σ : X → Fin m → I) (x : X) :=
  wrap H (-span) (gather W δ r H 0 σ x (0:Fin 1))

theorem middle_tr (hs : Balanced W δ) (hH : H.IsSymm) (x : X) :
    (middle W δ r H σ x)ᵀ = middle W δ r H σ x := by
  rw [middle,wrap_tr hH,gather_sym hs hH]

theorem center_gather (hs : Balanced W δ) (x : X) (i : Fin N) :
    gather W δ r H β σ x i = wrap H span (middle W δ r H σ x) := by
  have hu (B : Sq (States I K)) : wrap H span (wrap H (-span) B) = B := by
    rw [wrap,wrap,← Matrix.mul_assoc,← Matrix.mul_assoc,← heat_add,add_neg_cancel,heat_zero,
      one_mul,Matrix.mul_assoc,← heat_add,neg_add_cancel,heat_zero,mul_one]
  rw [middle,hu,gather,gather]
  apply sum_congr rfl
  intro a _
  by_cases he : a.2.1 = a.2.2
  · simp [pigment,he,hs.zero]
  obtain ⟨q,hq,_⟩ := arranged he
  rw [parcel_eq _ _ _ _ _ _ _ _ _ hq,parcel_eq _ _ _ _ _ _ _ _ _ hq]

theorem off_segment (hH : H.IsSymm) (hs : Balanced W δ) (x y : X)
    {i j : Fin N} (h : i ≠ j) :
    segment N W r δ H β σ x y i j =
      Time.pair H β (Lag.delay span i j)
        (middle W δ r H σ x) (middle W δ r H σ y) := by
  rcases lt_or_gt_of_ne h with hij|hij
  · have he := split_segment (H:=H) (r:=r) (σ:=σ) (x:=x) (y:=y) (β:=β) hs hij false
    simpa only [Test.crossed,Bool.false_eq_true,ite_false,center_gather hs,center] using he
  have he := split_segment (H:=H) (r:=r) (σ:=σ) (x:=y) (y:=x) (β:=β) hs hij true
  simp only [Test.crossed,ite_true,Lag.delay,gap_flip j.val,center_gather hs,center] at he
  rw [he,pair_flip hH (middle_tr hs hH _) (middle_tr hs hH _)]
  rfl

end HHM.Label
