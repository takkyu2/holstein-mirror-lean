module

public import Mirror.FieldDomain
public import Mirror.Entire
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The full Gibbs trace of every Peierls field. Its derivative is
well-defined after removal of the cutoff. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
open scoped Kronecker
namespace HHM.Full
set_option synthInstance.maxSize 8192

open Tower
variable {n d m : ℕ} {ω r t γ ξ β : ℝ}
set_option maxHeartbeats 600000

def evol (m : ℕ) (ω r t γ ξ : ℝ) (A : Field n d) (s : ℝ) :=
  (tower n d m).double.propagator (fun K => charged m K ω r t γ ξ A) s

def Z (m : ℕ) (ω r t γ ξ β : ℝ) (A : Field n d) :=
  ‖evol m ω r t γ ξ A (β/2)‖^2 / 2

def line (m : ℕ) (ω r t γ ξ β : ℝ) (A : Field n d) (s : ℝ) :=
  Z m ω r t γ ξ β (s • A)

variable (sh : Shape n d m γ ξ) (hw : 0 < ω) (r t : ℝ) (hb : 0 < β) (A : Field n d)
include sh hw hb

theorem Z_pos : 0 < Z m ω r t γ ξ β A :=
  half_pos ((field_domain sh hw r t A).pos (half_pos hb))

theorem Z_sum : HasSum (fun x => evol m ω r t γ ξ A β (x,x)) (2 * Z m ω r t γ ξ β A) := by
  rw [Z, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact (field_domain sh hw r t A).trace hb

theorem Z_limit :
    Tendsto (fun K => Wind.traceZ (peierls m K ω r t γ ξ A) β) atTop (𝓝 (Z m ω r t γ ξ β A)) := by
  have h := field_domain sh hw r t A
  have hh := ((tower n d m).double.partitions h.1 (h.lim (half_pos hb))).div_const (2:ℝ)
  simp only [add_halves,charged,dbl_partition,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
  exact hh

theorem Z_smooth : ContDiff ℝ ⊤ (line m ω r t γ ξ β A) := by
  refine Normal.regular (fun K => differentiable K A) (bounded sh hw hb r t A) (fun x => ?_)
  simp only [extension,real_form]
  exact Z_limit sh hw r t hb _

end HHM.Full
