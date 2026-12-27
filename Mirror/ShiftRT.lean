module

public import Mirror.Response
public import Mirror.CountableTest
public import Plaquette.Dirichlet
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Covariance of the two physical current insertions under the signed particle-hole translations. -/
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

section
variable {I : Type} [Fintype I] [DecidableEq I] (u : Signed I I) {H : Sq I}

theorem line_inv (hu : u.push H = H) (β s : ℝ) (X Y : Sq I) :
    line H β s (u.push X) (u.push Y) = line H β s X Y := by
  have hh : u.push (heat H β) = heat H β := by rw [heat,Signed.push_exp,map_smul,hu]
  unfold line mean comm tau wave gen
  rw [← u.traceC (liftR (heat H β) *
    (liftR Yᵀ * _ - _ * liftR Yᵀ))]
  simp only [map_mul,map_sub,Signed.real,hh,Signed.push_transpose,Signed.pushC_exp,
    Signed.scale,map_smul,hu]

theorem line_neg (H : Sq I) (β s : ℝ) (X Y : Sq I) :
    line H β s (-X) (-Y) = line H β s X Y := by
  simp only [line,comm,transpose_neg,lift_neg,tau,Matrix.mul_neg,Matrix.neg_mul,neg_neg]

end

variable (m K : ℕ) (ω r t γ ξ β : ℝ) (j k : Fin n) (x y : Grid n d)

theorem line_step (i : Fin n) (s : ℝ) :
    traceLine m K ω r t γ ξ β j k (step i x) (step i y) s =
      traceLine m K ω r t γ ξ β j k x y s := by
  have he := line_inv (glide i d m K)
    (show (glide i d m K).push (ham n d m K ω r t γ ξ) = _ from glide_ham ..)
    β s (current m K r t ξ j x) (current m K r t ξ k y)
  rwa [glide_current,glide_current,line_neg] at he

theorem line_shift (s : ℝ) :
    traceLine m K ω r t γ ξ β j k x y s =
      traceLine m K ω r t γ ξ β j k (x-y) 0 s := by
  let f (z : Grid n d) := traceLine m K ω r t γ ξ β j k ((x-y)+z) z s
  have he (i : Fin n) (z : Grid n d) : f (step i z) = f z := by
    unfold f
    rw [show x-y+step i z = step i (x-y+z) by rw [← to_step,← to_step,add_assoc]]
    exact line_step ..
  simpa only [f,sub_add_cancel,add_zero] using fixed_dirs f he y 0

theorem abel_shift (η : ℝ) :
    traceAbel m K ω r t γ ξ β j k x y η =
      traceAbel m K ω r t γ ξ β j k (x-y) 0 η := by
  exact congrArg (damping η) (funext (line_shift m K ω r t γ ξ β j k x y))

theorem stress_shift :
    state (ham n d m K ω r t γ ξ) β (stress m K r t ξ j x) =
      state (ham n d m K ω r t γ ξ) β (stress m K r t ξ j 0) := by
  apply fixed_dirs (fun z => state (ham n d m K ω r t γ ξ) β (stress m K r t ξ j z))
  intro i z
  have he := thermalIso (glide i d m K) (ham n d m K ω r t γ ξ) β (stress m K r t ξ j z)
  rwa [glide_ham,glide_stress] at he

end HHM.RT
