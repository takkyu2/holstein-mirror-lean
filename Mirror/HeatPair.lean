module

public import Mirror.Balanced
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Heat propagation preserves the time-slot reflection form by a first-order product limit. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped Kronecker
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] {u : Signed (I × I) J} {P Q : X → X → Sq J} {H : Sq J}

def Reflects (u : Signed (I × I) J) (H : Sq J) :=
  ∀ (X : Type) [Fintype X] (P : X → X → Sq J), Balanced u P →
    ∀ s : ℝ, 0 ≤ s → Balanced u (fun i j => P i j * heat H s)

variable {Z : Type} [Fintype Z] (u : Signed (I × I) J) (A : Sq I) (B : Z → Sq I)

def slice (r : ℝ) :=
  twin u (1 + r • A) (1 + r • A) + r • ∑ z, twin u (B z) (B z)

theorem slice_right (h : Balanced u P) {r : ℝ} (hr : 0 ≤ r) :
    Balanced u (fun i j => P i j * slice u A B r) := by
  simp only [slice,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sum]
  exact (h.slots (fun _ => 1 + r • A)).add ((Balanced.many (p:=fun z i j =>
    P i j * twin u (B z) (B z)) (fun z => h.slots (fun _ => B z))).scale hr)

theorem slice_power (h : Balanced u P) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    Balanced u (fun i j => P i j * slice u A B r ^ n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [pow_succ,← Matrix.mul_assoc]
    exact slice_right u A B ih hr

theorem reflects_of [Nonempty J]
    (he : twin u A 1 + twin u 1 A + ∑ z, twin u (B z) (B z) = -H) : Reflects u H := by
  intro X _ P hp s hs
  have hx (r : ℝ) : slice u A B r = 1 + r • (-H) + (r*r) • twin u A A := by
    rw [← he]
    simp only [slice,twin,kronecker_add,add_kronecker,smul_kronecker,kronecker_smul,
      one_kronecker_one,map_one,map_smul,map_add,smul_add,smul_smul]
    abel
  have hd := (hasDerivAt_id' (0:ℝ)).mul_const s
  have hg : HasDerivAt (fun r => slice u A B (r*s)) ((-s) • H) 0 := by
    simp_rw [hx]
    simpa only [one_mul,zero_mul,mul_zero,add_zero,zero_add,zero_smul,smul_neg,neg_smul]
      using! ((hd.smul_const (-H)).const_add (1 : Sq J)).add
        ((hd.mul hd).smul_const (twin u A A))
  have hh := product_limit hg (by simp [hx])
  exact Balanced.limit (fun n => slice_power u A B hp
    (show 0 ≤ dt n * s by unfold dt; positivity) n) (fun _ _ => hh.const_mul _)

end HHM.RT
