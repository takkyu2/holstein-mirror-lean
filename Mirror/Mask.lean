module

public import Mirror.Near
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Expand a time mask supported on one row at a time. Both the contact bound and the price are allowed to depend on the fixed mask. -/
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

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {N P K m : ℕ}
    {r δ : ℝ}

def pigment (W : Fin P → Fin P → ℝ) (a : Ink P) :=
  polarity a.1 * W a.2.1 a.2.2

def repeated (W : Fin P → Fin P → ℝ) (x y : Tick N P) :=
  if x.1 = y.1 then W x.2 y.2 / N else 0

def sqsize (W : Fin P → Fin P → ℝ) := ∑ i, ∑ j, W i j ^ 2
def length (W : Fin P → Fin P → ℝ) := ∑ a : Ink P, |pigment W a|

theorem repeat_sq (N : ℕ) (W : Fin P → Fin P → ℝ) :
    (∑ i : Tick N P, ∑ j, repeated W i j ^ 2) = N * sqsize W / (N:ℝ)^2 := by
  have h (i : Fin N) (a : Fin P) : (∑ j, repeated W (i,a) j ^ 2) =
      ∑ b : Fin P, W a b ^ 2 / (N:ℝ)^2 := by
    rw [Fintype.sum_prod_type,sum_eq_single_of_mem i (mem_univ _)]
    · simp [repeated,div_pow]
    intro k _ hk; simp [repeated,Ne.symm hk]
  rw [Fintype.sum_prod_type]
  simp only [h,← Finset.sum_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sqsize,
    mul_div_assoc]

theorem repeat_time {β δ : ℝ} (hp : P * δ = span) (hb : N*span ≤ β) :
    (train N P).length*δ ≤ β := by rw [train_length,Nat.cast_mul,mul_assoc,hp]; exact hb

variable (N : ℕ) (W : Fin P → Fin P → ℝ) (r δ : ℝ)
theorem pick_block (f : X → ℝ) (F : Mark X (Tick N P) → ℝ) :
    (∑ j, weight (repeated W) f j * F j) =
      ∑ x, ∑ i, ∑ a, (f x * pigment W a / N) * F (stamp x i a) := by
  simp only [Fintype.sum_prod_type,weight,repeated]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => sum_congr rfl fun u _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · refine sum_congr rfl fun v _ => ?_
    simp only [ite_true,Test.stamp,pigment,div_eq_mul_inv]
    ring
  intro j _ hj
  simp [hj.symm]

theorem unpack (f : X → ℝ) (F : Mark X (Tick N P) → Mark X (Tick N P) → ℝ) :
    (∑ j, ∑ k, weight (repeated W) f j * (weight (repeated W) f k * F j k)) =
    ∑ x, ∑ y, f x * f y * Lag.mean N (fun i j =>
      ∑ a : Ink P, ∑ b, pigment W a * pigment W b * F (stamp x i a) (stamp y j b)) := by
  simp only [← Finset.mul_sum,pick_block N W f]
  refine sum_congr rfl fun x _ => ?_
  simp only [Finset.mul_sum,Lag.mean,Finset.sum_div]
  rw [show (∑ i, ∑ a : Ink P, ∑ y, ∑ j, ∑ b : Ink P,
        f x * pigment W a / N * (f y * pigment W b / N * F (stamp x i a) (stamp y j b))) =
      ∑ y, ∑ i, ∑ j, ∑ a : Ink P, ∑ b : Ink P,
        f x * pigment W a / N * (f y * pigment W b / N * F (stamp x i a) (stamp y j b)) from by
    rw [sum_comm (s:= (univ : Finset X))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [div_eq_mul_inv,← inv_pow]; ring

variable (H : Sq (States I K)) (β : ℝ) (σ : X → Fin m → I)

def segment (x y : X) (i j : Fin N) :=
  ∑ a : Ink P, ∑ b, pigment W a * pigment W b *
    entry H (train N P) β δ r σ (stamp x i a) (stamp y j b)

def measurements (x y : X) := Lag.mean N (segment N W r δ H β σ x y)

theorem expand (f : X → ℝ) :
    observe H (train N P) β δ r σ (repeated W) f =
      ∑ x, ∑ y, f x * f y * measurements N W r δ H β σ x y := by
  unfold measurements segment
  rw [← unpack N W f (entry H (train N P) β δ r σ)]
  simp only [observe,raw,entry,Finset.sum_div,mul_div_assoc,mul_assoc]


omit [Fintype X] in
theorem contact (hp : P*δ = span) (hd : 0 ≤ δ)
    (hH : H.IsSymm) (hb : N*span ≤ β) (x y : X) (i j : Fin N) :
    |segment N W r δ H β σ x y i j| ≤ length W ^ 2 * Real.exp (4*m) := by
  rw [segment]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  rw [length,sq,Finset.sum_mul,Finset.sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun b _ => ?_)
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (entry_cap H (train N P) β δ r σ hH (train_unique ..)
    train_at (repeat_time hp hb) hd _ _) (by positivity)

end HHM.Label
