module

public import Mirror.Directed
public import Mirror.Thread
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The real Fourier trace on the reflection double is exactly
the partition function of the physical Peierls twist. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Surface Plaquette.Surface.Phase
open scoped Kronecker
namespace HHM.Wind
set_option synthInstance.maxSize 8192

open Plaquette.Mirror NormedSpace
open scoped Matrix.Norms.Operator
variable {I : Type} [DecidableEq I] [Fintype I] [Nonempty I]
  {n d : ℕ} (a : Fin n) (b : Cycle d) (m K : ℕ) (ω r t γ ξ β : ℝ)
set_option maxHeartbeats 650000

def traceZ (A : CM I) (s : ℝ) := (exp (s • -A)).trace.re

omit [DecidableEq I] [Fintype I] [Nonempty I] in
theorem lift_neg (A : Sq I) : liftR (-A) = -liftR A := by ext; simp

omit [Nonempty I] in
theorem trace_real (A : Sq I) : traceZ (liftR A) β = Lattice.Time.partition A β := by
  rw [traceZ,← lift_neg,← liftR_smul,← liftR_exp,liftR_trace,Complex.ofReal_re,
    smul_neg,← neg_smul]
  rfl

def cutZ (x : ℝ) := traceZ (peierls m K ω r t γ ξ (thread a b x)) β

theorem cut_origin : cutZ a b m K ω r t γ ξ β 0 = Lattice.Time.partition (ham n d m K ω r t γ ξ) β := by
  have he : thread a b 0 = 0 := by ext; simp [thread,alongAxis]
  rw [cutZ,he,zero_field,trace_real]

open Axis (foldBox)

theorem origin_push (he : Even d) (ht : 0 ≤ t) (hx : 0 ≤ ξ) :
    (foldBox a b m K).pushC (twin (interior a b m K ω r t γ ξ) 0 +
        cross a m K r t ξ (front (d:=d) a m) 0) =
      -liftR (ham n d m K ω r t γ ξ) := by
  have h := Axis.reflection a b m K ω r t γ ξ he ht hx (fun _ : Unit => 1)
    (fun _ => zero_le_one) ()
  simp only [Surface.Slice.rate,Axis.sheet,Real.sqrt_one,one_smul,neg_one_smul] at h
  simp only [twin,cross,Finset.sum_apply,wave,phase_at_zero,one_smul,← liftR_sum,← liftR_add,
    Signed.real,interior,h,lift_neg]

theorem twist_push (he : Even d) (ht : 0 ≤ t) (hx : 0 ≤ ξ) (x : ℝ) :
    (foldBox a b m K).pushC (twin (interior a b m K ω r t γ ξ) x +
        cross a m K r t ξ (front (d:=d) a m) x) =
      -peierls m K ω r t γ ξ (thread a b x) := by
  rw [adjust_thread,← origin_push a b m K ω r t γ ξ he ht hx,← sub_eq_iff_eq_add']
  rw [← map_sub,twin,twin,add_sub_add_left_eq_sub,split_flow,map_add,map_smul,map_smul,
    Signed.real,Signed.real,outward _ _ _ _ _ _ _ ht hx,returning _ _ _ _ _ _ _ ht hx]
  rfl

theorem physical (he : Even d) (ht : 0 ≤ t) (hx : 0 ≤ ξ) (x : ℝ) :
    Mirror.read (sheetRun a b m K ω r t γ ξ β) x = cutZ a b m K ω r t γ ξ β x := by
  rw [Mirror.read,sheetRun,run,← (foldBox a b m K).traceC,
    Signed.pushC_exp,Signed.scale,twist_push _ _ _ _ _ _ _ _ _ he ht hx]
  rfl

end HHM.Wind
