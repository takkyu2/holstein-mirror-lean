module

public import Mirror.Many
public import Plaquette.HeatBand
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Control of an entire clock row after debit of the diagonal alone. The abstract form also works with a single orbital. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Mirror Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open Filter Topology
namespace HHM.Test
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Time.Band
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
    {N : ℕ} {β D : ℝ} {H : Sq I} {B : X → Sq I}

theorem fits (h : 20000000 ≤ β) : ∃ N, Fits β N := by
  have hu := Nat.floor_le (show 0 ≤ β/65536 by linarith only [h])
  have hl := Nat.lt_floor_add_one (β/65536)
  have hn : 201 ≤ ⌊β/65536⌋₊ := by
    exact_mod_cast (show (201:ℝ) ≤ ⌊β/65536⌋₊ by linarith only [hl,h])
  refine ⟨⌊β/65536⌋₊-1,by omega,?_,?_⟩ <;> rw [Nat.cast_sub (by omega),Nat.cast_one] <;>
    linarith only [hu,hl]

theorem lag_eq (i j : Fin N) : lag i j = Lag.delay span i j := by
  rw [lag,Lag.delay,gapBins,span]
  rcases le_total i.val j.val with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonneg
      (sub_nonneg.mpr (by exact_mod_cast h)),mul_comm]
  rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)),mul_comm]

def form (f : X → ℝ) (q : X → X → ℝ) := ∑ x, ∑ y, f x * f y * q x y

def reading (f : X → ℝ) (q : X → X → Fin N → Fin N → ℝ) (i j : Fin N) :=
  form f (fun x y => q x y i j)

theorem read_mean (f : X → ℝ) (q : X → X → Fin N → Fin N → ℝ) :
    Lag.mean N (reading f q) = form f (fun x y => Lag.mean N (q x y)) := by
  change Lag.mean N (fun i j => reading f q i j) = _
  simp only [reading,form,mul_comm (_*_) (q _ _ _ _),Lag.mean_sum,Lag.mean_times]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm ..

theorem billed (q : X → X → Fin (N+1) → Fin (N+1) → ℝ)
    (hd : ∀ x y i, |q x y i i| ≤ D)
    (he : ∀ x y i j, i ≠ j → q x y i j = Time.pair H β (Lag.delay span i j) (B x) (B y))
    (f : X → ℝ) (u : Fin (N+1)) :
    Band.row H β (mix B f) u ≤
      65536 * (∑ v, reading f q u v) + 65536 * ((∑ x, |f x|)^2 * D) := by
  let F := fun t => Time.pair H β t (mix B f) (mix B f)
  have hh (v : Fin (N+1)) : skip F u v ≤
      reading f q u v + if u = v then (∑ x, |f x|)^2 * D else 0 := by
    rw [skip]
    split
    · next h =>
      subst v
      have ht := quad_cost (A:=fun x y => q x y u u) (B:=fun _ _ => 0)
        f (fun x y => by simpa only [sub_zero] using hd x y u)
      simp only [mul_zero,sum_const_zero,sub_zero] at ht
      unfold reading form
      linarith only [(abs_le.mp ht).1]
    · next h =>
      simp only [F,lag_eq,mix_time,reading,form,he _ _ _ _ h,add_zero]
      exact le_of_eq (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm ..)
  have ht := sum_le_sum (s:=univ) fun v _ => hh v
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true] at ht
  change 65536 * (∑ v, skip F u v) ≤ _
  linarith only [ht]

theorem cheap (q : X → X → Fin (N+1) → Fin (N+1) → ℝ)
    (hd : ∀ x y i, |q x y i i| ≤ D)
    (he : ∀ x y i j, i ≠ j → q x y i j = Time.pair H β (Lag.delay span i j) (B x) (B y))
    (f : X → ℝ) :
    ∃ u : Fin (N+1), Band.row H β (mix B f) u ≤
      65536 * ((N+1:ℕ):ℝ) * form f (fun x y => Lag.mean (N+1) (q x y)) +
        65536 * ((∑ x, |f x|)^2 * D) := by
  rw [← read_mean]
  by_contra! h
  have he' := sum_lt_sum_of_nonempty (univ_nonempty (α:=Fin (N+1))) fun u _ =>
    (h u).trans_le (billed q hd he f u)
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,sum_const,card_univ,nsmul_eq_mul,
    nsmul_eq_mul,Fintype.card_fin,Lag.mean] at he'
  push_cast at he'
  field_simp at he'
  simp only [← Finset.mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    Nat.cast_add,Nat.cast_one] at he'
  linarith only [he']

end HHM.Test
