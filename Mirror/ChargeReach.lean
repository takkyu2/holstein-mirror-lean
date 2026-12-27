module

public import Mirror.Neighborhood
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A Heisenberg-evolved charge acts at a site by the local phase, up to the convolved gradient of the profile. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open Plaquette.Crystal HHM.Ground
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

open Atom Cells
variable {q : Params n m} {u : Box} {δ a b : ℝ}

variable (h : q.Fits u) (f : Grid n u.d → ℝ)
include h

theorem charge_wave {y : Site n u.d m} {B : Op n m u}
    (hb : Located {y} B) (hn : ‖B‖ ≤ 1) (v : ℝ) :
    ‖comm (tau (q.H u) v (liftR (density m u.k f))) (liftR B) -
      liftR (lie (density m u.k f) B)‖ ≤ errAt f y.1 * Real.exp |v| := by
  let D := density m u.k f
  let Z := comm (gen (q.H u)) (liftR D)
  let g := fun s => comm (tau (q.H u) s Z) (liftR B)
  have hd (s : ℝ) : HasDerivAt (fun w => comm (tau (q.H u) w (liftR D)) (liftR B) -
      liftR (lie D B)) (g s) s := by
    have he := tau_der (q.H u) s (liftR D)
    exact ((he.mul_const (liftR B)).sub (he.const_mul (liftR B))).sub_const _
  apply grow hd _ _ v
  · intro s
    have he : Z = -Complex.I • liftR (fluxSum m u.k f q.r q.t q.ξ) := by
      unfold Z
      rw [gen_comm,← lift_lie,lie_flip,Params.H,
        show D = density m u.k f from rfl,continuity_eq,lift_neg,smul_neg,neg_smul]
    have hh : g s = -Complex.I • signalMap (q.H u) s B (fluxSum m u.k f q.r q.t q.ξ) := by
      unfold g
      rw [he]
      simp only [signalMap,LinearMap.coe_mk,AddHom.coe_mk,tau,comm,Matrix.mul_smul,
        Matrix.smul_mul,smul_sub]
    rw [hh,norm_smul,norm_neg,Complex.norm_I,one_mul]
    exact flux_bound h f hb hn s
  rw [tau_zero,lift_lie,sub_self]

theorem charge_leg (y : Site n u.d m) (s p : Bool) (v : ℝ) :
    ‖comm (tau (q.H u) v (liftR (density m u.k f))) (liftR (leg u.k q.r y s p)) -
      liftR ((f y.1 * Wind.electron p) • leg u.k q.r y s p)‖ ≤
        errAt f y.1 * Real.exp |v| := by
  rw [← density_leg]
  exact charge_wave h f (y:=y) (fun _ hx => (hx _ (mem_singleton_self _)).mark q.r p s)
    (short_leg ..) v

end HHM.RT
