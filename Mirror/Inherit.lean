module

public import Mirror.Force
public import Mirror.Holonomy
public import Mirror.Condensate
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The full thermal traces satisfy the gauge relation and the
arithmetic transverse bound. No limits of derivatives are needed. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
open scoped Kronecker
namespace HHM.Full
set_option synthInstance.maxSize 8192

open Plaquette.Crystal
open Flow (length length_pos)
open Wind (thread alongAxis cutZ Witness)
open Transverse (Flat axialZ)

variable {n d m : ℕ} {ω r t γ ξ β : ℝ}
set_option maxHeartbeats 550000

def wound (a : Fin n) (d m : ℕ) (ω r t γ ξ β : ℝ) :=
  line m ω r t γ ξ β (thread a (0 : Cycle d) 1)

def parallel (a : Fin n) (m : ℕ) (ω r t γ ξ β : ℝ) (f : Grid n d → ℝ) :=
  line m ω r t γ ξ β (alongAxis a f)

theorem times_thread (a : Fin n) (b : Cycle d) (s : ℝ) :
    s • thread a b 1 = thread a b s := by
  funext i x
  simp [thread,alongAxis,mul_ite]

theorem times_field (a : Fin n) (f : Grid n d → ℝ) (s : ℝ) :
    s • alongAxis a f = alongAxis a (s • f) := by
  funext i x
  simp [alongAxis,mul_ite]

variable (sh : Shape n d m γ ξ) (hw : 0 < ω) (r t : ℝ) (hb : 0 < β) (a : Fin n)
include sh hw hb

theorem threaded (s : ℝ) :
    Tendsto (fun K => cutZ a (0 : Cycle d) m K ω r t γ ξ β s) atTop
      (𝓝 (wound a d m ω r t γ ξ β s)) := by
  rw [wound,line,times_thread]
  exact Z_limit sh hw r t hb _

theorem straight (s : ℝ) :
    parallel a m ω r t γ ξ β (fun _ : Grid n d => 1) s =
      wound a d m ω r t γ ξ β (length d*s) := by
  rw [parallel,line,times_field,show s • (fun _ : Grid n d => (1:ℝ)) =
    (fun _ => s) by ext; simp]
  refine tendsto_nhds_unique (Z_limit sh hw r t hb _) ?_
  exact (threaded sh hw r t hb a _).congr' (Eventually.of_forall fun K =>
    (Gauge.winding a m K ω r t γ ξ β s).symm)

theorem compare (f : Grid n d → ℝ) (hf : Flat a f)
    (he : Even d) (ht : 0 ≤ t) (hx : 0 ≤ ξ) (s : ℝ) :
    (Fintype.card (Grid n d):ℝ)*parallel a m ω r t γ ξ β f s ≤
      ∑ x, wound a d m ω r t γ ξ β (length d * f x * s) := by
  rw [parallel,line,times_field]
  have hu : Flat a (s • f) := by intro x; simp only [Pi.smul_apply,hf x]
  refine le_of_tendsto_of_tendsto' ((Z_limit sh hw r t hb _).const_mul _)
    (tendsto_finsetSum _ (fun x _ => threaded sh hw r t hb a _)) fun K => ?_
  refine (Transverse.compare m K ω r t γ ξ β (s • f) a hu he ht hx hb.le).trans_eq ?_
  refine sum_congr rfl fun x _ => ?_
  rw [Gauge.winding]
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_comm s]

end HHM.Full
