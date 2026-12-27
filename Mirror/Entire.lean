module

public import Mirror.Deform
public import Mirror.Normal
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Entire finite-section traces and locally uniform bounds. The
operator norm used in holomorphy can be chosen independently in each finite space. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
open scoped Kronecker
namespace HHM.Full
set_option synthInstance.maxSize 8192

open NormedSpace
open scoped Matrix.Norms.Operator

variable {n d : ℕ} {ω r t γ ξ β : ℝ} {m : ℕ}

def extension (m K : ℕ) (ω r t γ ξ β : ℝ) (A : Field n d) (z : ℂ) :=
  (exp (β • -deformed m K ω r t γ ξ A z)).trace

theorem differentiable (K : ℕ) (A : Field n d) :
    Differentiable ℂ (extension m K ω r t γ ξ β A) := by
  have hc (x : ℝ) : Differentiable ℂ (coefficient x) := by
    unfold coefficient
    exact ((((differentiable_id : Differentiable ℂ (fun z : ℂ => z)).mul_const _).mul_const _).cexp).sub_const _
  have he : Differentiable ℂ (deformed m K ω r t γ ξ A) := by
    unfold deformed
    refine (differentiable_const _).sub (Differentiable.fun_sum (fun i _ =>
      Differentiable.fun_sum (fun x _ => ?_)))
    exact ((hc _).smul_const _).add ((hc _).smul_const _)
  let I := States (Site n d m) K
  have hp : Differentiable ℂ (exp : CM I → CM I) := fun x =>
    (exp_analytic (𝕂:=ℂ) x).differentiableAt
  let tr := traceLinearMap I ℂ ℂ
  exact tr.toContinuousLinearMap.differentiable.comp (hp.comp (he.neg.const_smul β))

theorem bounded (sh : Shape n d m γ ξ) (hw : 0 < ω) (hb : 0 < β)
    (r t : ℝ) (A : Field n d) :
    Normal.LocalBound (fun K => extension m K ω r t γ ξ β A) := by
  intro R _
  obtain ⟨B,hB⟩ := (domain sh hw r t).2.2 β hb
  refine ⟨2*factor*Real.exp (β*price m t ξ A R)*B,?_⟩
  intro K z hz
  have hp := factor_pos
  exact (entire_bound (hermitian ..) hb.le (budget m K ω r t γ ξ A hz)).trans
    (mul_le_mul_of_nonneg_left (hB K) (by positivity))

end HHM.Full
