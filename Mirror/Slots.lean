module

public import Mirror.HeatPair
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A finite list of equally spaced insertions, with the two clocks independently placed. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped Kronecker
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] {u : Signed (I × I) J} {P Q : X → X → Sq J} {H : Sq J}

variable (H : Sq J) (δ : ℝ) (A B : Sq J)
def evolve (H : Sq J) (s : ℝ) (A : Sq J) := heat H s * A * heat H (-s)

theorem evolve_heat (s : ℝ) : evolve H s A * heat H s = heat H s * A := by
  rw [evolve,Matrix.mul_assoc,← heat_add,neg_add_cancel,heat_zero,mul_one]

def atSlot (A : Sq J) (k i : ℕ) := if i = k then A else 1
def seen (k i : ℕ) := if i < k then evolve H (i*δ) A else 1
def sequence2 (k i j : ℕ) :=
  if i ≤ j then seen H δ A k i * seen H δ B k j else seen H δ B k j * seen H δ A k i
def layer (k i j : ℕ) := sequence2 H δ A B k i j * heat H (k*δ)

theorem ordered_step {i j : ℕ} (h : i ≤ j) (k : ℕ) :
    seen H δ A (k+1) i * seen H δ B (k+1) j * heat H (k*δ) =
      seen H δ A k i * seen H δ B k j * heat H (k*δ) * (atSlot A k i * atSlot B k j) := by
  rcases lt_trichotomy j k with hl|rfl|hg
  · simp [seen,atSlot,hl,hl.ne,h.trans_lt hl,(h.trans_lt hl).ne,
      Nat.lt_succ_of_lt hl,Nat.lt_succ_of_lt (h.trans_lt hl)]
  · rcases h.eq_or_lt with rfl|hl
    · simp only [seen,atSlot,lt_add_one,ite_true,lt_self_iff_false,ite_false,
        one_mul,Matrix.mul_assoc,evolve_heat]
      rw [← Matrix.mul_assoc,evolve_heat,Matrix.mul_assoc]
    simp only [seen,atSlot,Nat.lt_succ_self,ite_true,hl,hl.ne,ite_false,lt_self_iff_false,
      Nat.lt_succ_of_lt hl,mul_one,one_mul,Matrix.mul_assoc,evolve_heat]
  rcases lt_trichotomy i k with hi|rfl|hi
  · simp [seen,atSlot,hi,hi.ne,hg.ne',Nat.lt_succ_of_lt hi,not_lt.mpr hg.le,not_le.mpr hg]
  · simp [seen,atSlot,hg.ne',not_lt.mpr hg.le,not_le.mpr hg,evolve_heat]
  simp [seen,atSlot,hi.ne',hg.ne',not_lt.mpr hg.le,not_le.mpr hg,not_lt.mpr hi.le,not_le.mpr hi]

theorem layer_step (k i j : ℕ) :
    layer H δ A B (k+1) i j =
      layer H δ A B k i j * (atSlot A k i * atSlot B k j) * heat H δ := by
  rw [layer,layer,Nat.cast_succ,add_mul,one_mul,heat_add,← Matrix.mul_assoc]
  by_cases h : i ≤ j
  · simp only [sequence2,h,ite_true,ordered_step H δ A B h]
  simp only [sequence2,h,ite_false,ordered_step H δ B A (not_le.mp h).le]
  have hh : atSlot B k j * atSlot A k i = atSlot A k i * atSlot B k j := by
    unfold atSlot
    split_ifs <;> first | omega | simp
  rw [hh]

end HHM.RT
