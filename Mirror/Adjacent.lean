module

public import Mirror.OrbitalPrice
public import Mirror.Nearby
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An adjacent pair of bins meeting at the exact midpoint of the window. The time resolution does not change the Hamiltonian. -/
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
def lo (k : ℕ) : Fin (2*k+2) := ⟨k,by omega⟩
def hi (k : ℕ) : Fin (2*k+2) := ⟨k+1,by omega⟩

def adjacent (k : ℕ) (i j : Fin (2*k+2)) :=
  (if i = lo k then if j = hi k then (1:ℝ)/4 else 0 else 0) +
  (if i = hi k then if j = lo k then (1:ℝ)/4 else 0 else 0)

def gran (k : ℕ) := span / (2*(k:ℝ)+2)

theorem adjacent_mask (k : ℕ) : Balanced (adjacent k) (gran k) := by
  have he (i : Fin (2*k+2)) : i.rev = hi k ↔ i = lo k := by
    simp only [Fin.ext_iff,Fin.val_rev,hi,lo]; omega
  have hl (i : Fin (2*k+2)) : i.rev = lo k ↔ i = hi k := by
    simp only [Fin.ext_iff,Fin.val_rev,hi,lo]; omega
  have hn : lo k ≠ hi k := by simp [lo,hi]
  refine ⟨div_pos span_pos (by positivity),?_,?_,?_⟩
  · unfold gran
    push_cast
    field_simp
  · intro i
    by_cases h : i = lo k
    · simp [adjacent,h,hn]
    simp [adjacent,h]
  intro i j
  simp only [adjacent,he,hl,add_comm]

theorem finer {δ : ℝ} (hd : 0 < δ) : ∃ k, gran k ≤ δ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (span / δ)
  refine ⟨k,(div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [div_lt_iff₀ hd] at hk
  nlinarith only [hd,hk,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hd.le]

def armInk (k : ℕ) (p q : Bool) : Ink (2*k+2) :=
  if q then (p,hi k,lo k) else (p,lo k,hi k)

theorem gap_middle (k : ℕ) (p q : Bool) :
    subindex (armInk k p q) q = lo k ∧ subindex (armInk k p q) (!q) = hi k := by
  cases q <;> exact ⟨rfl,rfl⟩

theorem centering (k : ℕ) :
    ages (i:=lo k) (j:=hi k) (gran k) = (span/2-gran k, 0, span/2-gran k) := by
  have h : (k:ℝ)*gran k = span/2-gran k := by
    have hc := (adjacent_mask k).covers
    push_cast at hc
    linarith
  simp only [ages,lo,hi,show k+1-k-1=0 by omega,show 2*k+2-(k+1)-1=k by omega,
    Nat.cast_zero,zero_mul,h]

variable {I X : Type} [Fintype I] [DecidableEq I] {K : ℕ}

theorem gather_adjacent (k : ℕ) (r : ℝ) (H : Sq (States I K)) (σ : X → Fin 1 → I) (x : X) :
    wrap H span (middle (adjacent k) (gran k) r H σ x) =
    ∑ p, ∑ q, ((polarity p * polarity q)/4) •
      wrap H (span/2) (burst H (gran k) (span/2-gran k) 0 (span/2-gran k)
          (leg K r (σ x 0) q p) (leg K r (σ x 0) (!q) p)) := by
  rw [← center_gather (β:=0) (adjacent_mask k) x (0:Fin 1)]
  let B := fun a => wrap H (span/2) (parcel H 0 (gran k) r σ x (0:Fin 1) (a : Ink (2*k+2)))
  have hg (p q : Bool) : B (armInk k p q) = polarity q •
      wrap H (span/2) (burst H (gran k) (span/2-gran k) 0 (span/2-gran k)
          (leg K r (σ x 0) q p) (leg K r (σ x 0) (!q) p)) := by
    obtain ⟨ha,hb⟩ := gap_middle k p q
    have hc : (armInk k p q).1 = p := by cases q <;> rfl
    unfold B
    rw [parcel_eq _ _ _ _ _ _ _ _ q (by rw [ha,hb]; exact show k < k+1 by omega)]
    simp only [ha,hb,centering,wrap_smul,hc,Test.col,Fin.sum_univ_one]
  have he : gather (adjacent k) (gran k) r H 0 σ x (0:Fin 1) =
      ∑ p, ∑ q, (polarity p * (1/4)) • B (armInk k p q) := by
    change (∑ a : Ink (2*k+2), pigment (adjacent k) a • B a) = _
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => ?_
    simp only [Fintype.sum_prod_type,pigment,adjacent,mul_add,add_smul,mul_ite,mul_zero,
      ite_smul,zero_smul,sum_add_distrib,Finset.sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,ite_true,Fintype.sum_bool]
    exact add_comm _ _
  rw [he]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [hg,smul_smul]
  congr 1
  ring

end HHM.Label
