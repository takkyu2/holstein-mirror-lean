module

public import Mirror.Slots
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Reading the two marked times on the thermal circle by cyclicity of the trace. -/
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

theorem evolve_pair (H A B : Sq J) (s t β : ℝ) :
    (evolve H s A * evolve H t B * heat H β).trace / partition H β =
      Time.pair H β (t-s) A B := by
  rw [evolve,evolve,Time.pair]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (heat H s)]
  simp only [Matrix.mul_assoc,← heat_add]
  rw [trace_mul_comm,← Matrix.mul_assoc (heat H (-s)),← heat_add]
  rw [show -t+β+s = β-(t-s) by ring,show -s+t = t-s by ring]
  rw [← Matrix.mul_assoc _ B,Matrix.mul_assoc _ (heat H (β-(t-s))) A,trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem pair_flip (H A B : Sq J) (β s : ℝ) :
    Time.pair H β s B A = Time.pair H β (β-s) A B := by
  rw [Time.pair,Time.pair,sub_sub_cancel,Matrix.mul_assoc _ (heat H s),
    trace_mul_comm,← Matrix.mul_assoc]

def pitch (β : ℝ) (n : ℕ) := β / ((n+1:ℕ):ℝ)
theorem pitch_pos {β : ℝ} (hb : 0 < β) (n : ℕ) : 0 < pitch β n := by unfold pitch; positivity
theorem pitch_eq (β : ℝ) (n : ℕ) : ↑(n+1:ℕ)*pitch β n = β := by
  rw [pitch,mul_div_cancel₀ _ (by positivity)]

theorem diff_le {n : ℕ} {i j : Fin (n+1)} (h : i.val ≤ j.val) :
    ((j-i).val:ℝ) = j.val - (i.val:ℝ) := by
  have hi := i.isLt
  have hj := j.isLt
  rw [Fin.val_sub,show n+1-i.val+j.val = (j.val-i.val)+(n+1) by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt (by omega),Nat.cast_sub h]

theorem diff_lt {n : ℕ} {i j : Fin (n+1)} (h : j.val < i.val) :
    ((j-i).val:ℝ) = ↑(n+1:ℕ) - (i.val - (j.val:ℝ)) := by
  have hi := i.isLt
  rw [Fin.val_sub,Nat.mod_eq_of_lt (by omega),Nat.cast_add _ j.val,
    Nat.cast_sub (by omega)]
  ring

theorem layer_pair (H A B : Sq J) (β : ℝ) (n : ℕ) (i j : Fin (n+1)) :
    (layer H (pitch β n) A B (n+1) i.val j.val).trace / partition H β =
      Time.pair H β ((j-i).val*pitch β n) A B := by
  simp only [layer,sequence2,seen,i.isLt,j.isLt,ite_true,pitch_eq]
  split
  · next h => rw [evolve_pair,diff_le h,sub_mul]
  next h => rw [evolve_pair,pair_flip,diff_lt (not_le.mp h),sub_mul,sub_mul,pitch_eq]

end HHM.RT
