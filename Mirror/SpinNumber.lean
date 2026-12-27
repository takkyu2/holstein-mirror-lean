module

public import Mirror.Rayleigh
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The signed sum of single occupations is the up-minus-down electron number, with its physical parity. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open scoped Kronecker
namespace HHM.Strand
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}

def localSpin (i : I) (v : States I K) :=
  (if (i,false) ∈ v.1 then (1:ℝ) else 0) - (if (i,true) ∈ v.1 then 1 else 0)

def upCount (v : States I K) := (v.1.filter fun z => z.2 = false).card

theorem spin_sites (v : States I K) : singleSpin v = ∑ i, localSpin i v := by
  have he : singleSpin v = ∑ x, if x ∈ flags v then polarity x else 0 := by
    simp [singleSpin,total]
  rw [he,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  by_cases hu : (i,false) ∈ v.1 <;> by_cases hd : (i,true) ∈ v.1 <;>
    norm_num [flag_mem,localSpin,polarity,hu,hd]

theorem tally (v : States I K) :
    singleSpin v = 2*(upCount v:ℝ) - (v.1.card:ℝ) := by
  rw [spin_sites]
  have hh : (upCount v:ℝ) = ∑ i, if (i,false) ∈ v.1 then (1:ℝ) else 0 := by
    rw [upCount,← sum_boole]
    rw [show v.1 = univ.filter (· ∈ v.1) from by simp]
    rw [sum_filter,Fintype.sum_prod_type]; simp
  have he : (v.1.card:ℝ) = ∑ i, ((if (i,false) ∈ v.1 then (1:ℝ) else 0) +
      (if (i,true) ∈ v.1 then (1:ℝ) else 0)) := by
    conv_lhs => rw [show v.1 = univ.filter (· ∈ v.1) from by simp,← sum_boole]
    rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool,add_comm]
  simp only [localSpin,hh,he,sum_add_distrib,sum_sub_distrib]
  ring

theorem odd_cost (v : States I K) (hv : Odd v.1.card) : 1 ≤ |singleSpin v| := by
  obtain ⟨k,hk⟩ := hv
  rw [tally,hk]
  push_cast
  rcases le_or_gt (upCount v) k with h|h
  · linarith only [neg_le_abs (2*(upCount v:ℝ)-(2*k+1)),
      show (upCount v:ℝ) ≤ k by exact_mod_cast h]
  linarith only [le_abs_self (2*(upCount v:ℝ)-(2*k+1)),
    show (k:ℝ)+1 ≤ upCount v by exact_mod_cast h]

theorem even_cost (v : States I K) (hv : Even v.1.card) (h : singleSpin v ≠ 0) :
    2 ≤ |singleSpin v| := by
  obtain ⟨k,hk⟩ := hv
  rw [tally,hk] at h ⊢
  push_cast at h ⊢
  rcases lt_trichotomy (upCount v) k with h'|h'|h'
  · linarith only [neg_le_abs (2*(upCount v:ℝ)-(k+k)),
      show (upCount v:ℝ)+1 ≤ k by exact_mod_cast h']
  · rw [h'] at h; exact (h (by ring)).elim
  linarith only [le_abs_self (2*(upCount v:ℝ)-(k+k)),
    show (k:ℝ)+1 ≤ upCount v by exact_mod_cast h']

theorem spin_card (v : States I K) (h : singleSpin v = 0) : Even v.1.card := by
  by_contra hv
  have hh := odd_cost v (Nat.not_even_iff_odd.mp hv)
  rw [h,abs_zero] at hh
  norm_num at hh

end HHM.Strand
