module

public import Mirror.FocusClock
public import Mirror.Broad
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Only a lower bound on the full spatial form at coincident clock times is needed to discard its diagonal. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Local Plaquette.Surface
open Plaquette.Crystal Plaquette.Crystal.Layer Plaquette.Lattice.Time
namespace HHM.Test
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K N P : ℕ} {ω r t γ ξ β δ : ℝ}

open Time.Band
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
    {D : ℝ} {H : Sq I} {B : X → Sq I}

theorem with_rebate (q : X → X → Fin (N+1) → Fin (N+1) → ℝ)
    (he : ∀ x y i j, i ≠ j → q x y i j = Time.pair H β (Lag.delay span i j) (B x) (B y))
    (f : X → ℝ) (hd : ∀ i, -D ≤ reading f q i i) (u : Fin (N+1)) :
    Band.row H β (mix B f) u ≤
      65536 * (∑ v, reading f q u v) + 65536 * D := by
  let F := fun t => Time.pair H β t (mix B f) (mix B f)
  have hh (v : Fin (N+1)) : skip F u v ≤
      reading f q u v + if u = v then D else 0 := by
    rw [skip]
    split
    · next h =>
      subst v
      linarith only [hd u]
    · next h =>
      simp only [F,lag_eq,mix_time,reading,form,he _ _ _ _ h,add_zero]
      exact le_of_eq (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm ..)
  have ht := sum_le_sum (s:=univ) fun v _ => hh v
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true] at ht
  change 65536 * (∑ v, skip F u v) ≤ _
  linarith only [ht]

theorem row_rebate (q : X → X → Fin (N+1) → Fin (N+1) → ℝ)
    (he : ∀ x y i j, i ≠ j → q x y i j = Time.pair H β (Lag.delay span i j) (B x) (B y))
    (f : X → ℝ) (hd : ∀ i, -D ≤ reading f q i i) :
    ∃ u : Fin (N+1), Band.row H β (mix B f) u ≤
      65536 * ((N+1:ℕ):ℝ) * form f (fun x y => Lag.mean (N+1) (q x y)) +
        65536 * D := by
  rw [← read_mean]
  by_contra! h
  have he' := sum_lt_sum_of_nonempty (univ_nonempty (α:=Fin (N+1))) fun u _ =>
    (h u).trans_le (with_rebate q he f hd u)
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,sum_const,card_univ,nsmul_eq_mul,
    nsmul_eq_mul,Fintype.card_fin,Lag.mean] at he'
  push_cast at he'
  field_simp at he'
  simp only [← Finset.mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    Nat.cast_add,Nat.cast_one] at he'
  linarith only [he']

end HHM.Test
