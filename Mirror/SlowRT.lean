module

public import Mirror.BlurNorm
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Cauchy's inequality in the time strip bounds the commutator of the averaged operator with the unbounded atomic generator. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped ComplexConjugate
open NormedSpace
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {H : Sq I} {A B : CM I} {s : ℝ}

def plane (H X : Sq I) (z : ℂ) :=
  exp (z • liftR H) * liftR X * exp (z • (-liftR H))

theorem plane_der (H X : Sq I) :
    HasDerivAt (plane H X) (liftR (lie H X)) 0 := by
  have hd := ((hasDerivAt_exp_smul_const (liftR H) (0:ℂ)).mul_const (liftR X)).mul
    (hasDerivAt_exp_smul_const (-liftR H) (0:ℂ))
  simpa only [lift_lie,comm,zero_smul,exp_zero,one_mul,mul_one,Matrix.mul_neg,
    sub_eq_add_neg] using! hd

theorem plane_entire (H X : Sq I) : Differentiable ℂ (plane H X) := by
  intro z
  exact (((hasDerivAt_exp_smul_const (liftR H) z).mul_const (liftR X)).mul
    (hasDerivAt_exp_smul_const (-liftR H) z)).differentiableAt

theorem plane_eq (H X : Sq I) (z : ℂ) :
    plane H X z = tau H z.im (liftR (evolve H (-z.re) X)) := by
  have he (s : ℝ) (A : CM I) : s • A = (s:ℂ) • A := by
    ext; simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  have hh : z • liftR H = z.im • gen H + z.re • liftR H := by
    rw [gen,he,he,smul_smul,← add_smul,add_comm,Complex.re_add_im]
  have hc : Commute (z.im • gen H) (z.re • liftR H) :=
    (((Commute.refl _).smul_left _).smul_left _).smul_right _
  have hm : z • (-liftR H) = -z.re • liftR H + -z.im • gen H := by
    rw [smul_neg,hh,neg_add_rev,neg_smul,neg_smul]
  have hd : Commute (-z.re • liftR H) (-z.im • gen H) := by
    rw [neg_smul,neg_smul]; exact hc.symm.neg_left.neg_right
  rw [plane,hh,hm,Matrix.exp_add_of_commute _ _ hc,Matrix.exp_add_of_commute _ _ hd,
    tau,evolve,liftR_mul,liftR_mul,heat,heat,neg_neg,liftR_exp,liftR_exp,liftR_smul,liftR_smul]
  simp only [wave,Matrix.mul_assoc]

theorem smooth_speed [Nonempty I] (h : H.IsSymm) {a : ℝ} (ha : 0 < a) (X : Sq I) :
    ‖lie H (smooth h a X)‖ ≤ 3*‖X‖ / a := by
  rw [← lift_exact,← (plane_der H (smooth h a X)).deriv]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le ha (plane_entire _ _).diffContOnCl
  intro z hz
  rw [Metric.mem_sphere,dist_zero_right] at hz
  rw [plane_eq,tau_norm h,lift_exact]
  refine strip_bound h ha ?_ X
  rw [abs_neg]
  linarith only [hz,ha,Complex.abs_re_le_norm z]

end HHM.RT
