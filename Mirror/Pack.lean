module

public import Mirror.Quartet
public import Mirror.Moment
import Mathlib.Tactic.FieldSimp

/-! The time kernel is block diagonal. This file expands the full
quadratic response into pairs of blocks without assuming they are
separated or that the response is positive. -/
@[expose] public section
noncomputable section
open Finset Matrix Plaquette Plaquette.Tensor Plaquette.Local Plaquette.Crystal
open Plaquette.Lattice.Time
namespace HHM.Test
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {N P K m : ℕ}
    {ω r δ : ℝ}

abbrev Ink (P : ℕ) := Bool × Fin P × Fin P

def scale (m P : ℕ) (ω r δ : ℝ) := 2 * m * mass P ω r δ

def ink (m : ℕ) (ω r δ : ℝ) (a : Ink P) :=
  polarity a.1 * sample ω r δ a.2.1 a.2.2 / scale m P ω r δ

def stamp (x : X) (i : Fin N) (a : Ink P) : Mark X (Tick N P) :=
  (x,a.1,(i,a.2.1),(i,a.2.2))

variable (m N P : ℕ) (ω r δ : ℝ)

theorem pick_block (f : X → ℝ) (F : Mark X (Tick N P) → ℝ) :
    (∑ j, weight (filterWeight m ω r δ) f j * F j) =
      ∑ x, ∑ i, ∑ a, (f x * ink m ω r δ a / N) * F (stamp x i a) := by
  simp only [Fintype.sum_prod_type,weight,filterWeight]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => sum_congr rfl fun u _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · refine sum_congr rfl fun v _ => ?_
    simp only [ite_true,stamp,ink,scale,divisor,div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  intro j _ hj
  simp [hj.symm]

theorem unpack (f : X → ℝ) (F : Mark X (Tick N P) → Mark X (Tick N P) → ℝ) :
    (∑ j, ∑ k, weight (filterWeight m ω r δ) f j * (weight (filterWeight m ω r δ) f k * F j k)) =
    ∑ x, ∑ y, f x * f y * Lag.mean N (fun i j =>
      ∑ a : Ink P, ∑ b, ink m ω r δ a * ink m ω r δ b * F (stamp x i a) (stamp y j b)) := by
  simp only [← Finset.mul_sum,pick_block m N P ω r δ f]
  refine sum_congr rfl fun x _ => ?_
  simp only [Finset.mul_sum,Lag.mean,Finset.sum_div]
  rw [show (∑ i, ∑ a : Ink P, ∑ y, ∑ j, ∑ b : Ink P,
        f x * ink m ω r δ a / N * (f y * ink m ω r δ b / N * F (stamp x i a) (stamp y j b))) =
      ∑ y, ∑ i, ∑ j, ∑ a : Ink P, ∑ b : Ink P,
        f x * ink m ω r δ a / N * (f y * ink m ω r δ b / N * F (stamp x i a) (stamp y j b)) from by
    rw [sum_comm (s:= (univ : Finset X))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [div_eq_mul_inv,← inv_pow]; ring

variable (H : Sq (States I K)) (β : ℝ) (σ : X → Fin m → I)

def piece (x y : X) (i j : Fin N) :=
  ∑ a : Ink P, ∑ b, ink m ω r δ a * ink m ω r δ b *
    entry H (train N P) β δ r σ (stamp x i a) (stamp y j b)

def blocks (x y : X) := Lag.mean N (piece m N P ω r δ H β σ x y)

theorem expand (f : X → ℝ) :
    observe H (train N P) β δ r σ (filterWeight m ω r δ) f =
      ∑ x, ∑ y, f x * f y * blocks m N P ω r δ H β σ x y := by
  unfold blocks piece
  rw [← unpack m N P ω r δ f (entry H (train N P) β δ r σ)]
  simp only [observe,raw,entry,Finset.sum_div,mul_div_assoc,mul_assoc]

end HHM.Test
