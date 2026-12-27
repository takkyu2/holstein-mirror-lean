module

public import Mirror.ShiftRT
public import Plaquette.ProductLimit
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A real reflection form with two independently chosen time slots. Its test matrices can depend on the slot. -/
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

def twin (u : Signed (I × I) J) (A B : Sq I) := u.push (A ⊗ₖ B)

theorem twin_mul (u : Signed (I × I) J) (A B C D : Sq I) :
    twin u A B * twin u C D = twin u (A*C) (B*D) := by
  rw [twin,twin,twin,← map_mul,← mul_kronecker_mul]

theorem twin_one (u : Signed (I × I) J) : twin u 1 1 = 1 := by
  rw [twin,one_kronecker_one,map_one]

def Balanced (u : Signed (I × I) J) (P : X → X → Sq J) :=
  ∀ f : X → Sq I, 0 ≤ ∑ i, ∑ j, (P i j * twin u (f i) (f j)).trace

namespace Balanced

theorem base (u : Signed (I × I) J) (X : Type) [Fintype X] :
    Balanced u (fun (_ _ : X) => 1) := by
  intro f
  simp only [one_mul,twin,Signed.traceR,trace_kronecker,← Finset.mul_sum,← Finset.sum_mul]
  exact mul_self_nonneg _

theorem slots (h : Balanced u P) (A : X → Sq I) :
    Balanced u (fun i j => P i j * twin u (A i) (A j)) := by
  intro f
  simp only [Matrix.mul_assoc,twin_mul]
  exact h (fun i => A i * f i)

theorem add (h : Balanced u P) (g : Balanced u Q) :
    Balanced u (fun i j => P i j + Q i j) := by
  intro f
  simp only [Matrix.add_mul,trace_add,sum_add_distrib]
  exact add_nonneg (h _) (g _)

theorem scale (h : Balanced u P) {s : ℝ} (hs : 0 ≤ s) :
    Balanced u (fun i j => s • P i j) := by
  intro f
  simp only [Matrix.smul_mul,trace_smul,smul_eq_mul,← Finset.mul_sum]
  exact mul_nonneg hs (h f)

theorem many {Z : Type} [Fintype Z] {p : Z → X → X → Sq J}
    (h : ∀ z, Balanced u (p z)) : Balanced u (fun i j => ∑ z, p z i j) := by
  intro f
  simp only [Matrix.sum_mul,trace_sum]
  apply le_trans (sum_nonneg (s:=univ) (fun z _ => h z f))
  rw [sum_comm]
  exact (sum_congr rfl fun _ _ => sum_comm).le

theorem limit {B : ℕ → X → X → Sq J} (hb : ∀ n, Balanced u (B n))
    (hl : ∀ i j, Tendsto (fun n => B n i j) atTop (𝓝 (P i j))) : Balanced u P := by
  intro f
  exact ge_of_tendsto (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    ((continuous_id (X:=Sq J)).matrix_trace.tendsto _).comp
      ((hl i j).mul_const (twin u (f i) (f j)))) (Eventually.of_forall fun n => hb n f)

theorem read (h : Balanced u P) (f : X → ℝ) :
    0 ≤ ∑ i, ∑ j, f i * f j * (P i j).trace := by
  have he := h (fun i => f i • 1)
  simpa only [twin,smul_kronecker,kronecker_smul,one_kronecker_one,map_smul,map_one,
    Matrix.mul_smul,mul_one,trace_smul,smul_eq_mul,mul_assoc,mul_left_comm] using he

end Balanced
end HHM.RT
