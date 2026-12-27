module

public import Mirror.Waves
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Backward evolution followed by the decoupled evolution. Its speed involves only the removed interactions. -/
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

omit [Fintype I] [DecidableEq I] in
theorem gen_diff (H J : Sq I) : gen H - gen J = gen (H-J) := by
  rw [gen,gen,gen,lift_sub,smul_sub]

omit [DecidableEq I] in
theorem gen_comm (H : Sq I) (A : CM I) :
    comm (gen H) A = Complex.I • comm (liftR H) A := by
  simp only [comm,gen,Matrix.smul_mul,Matrix.mul_smul,smul_sub]

theorem rot_diff {f : ℝ → CM I} {t : ℝ} {d : CM I} (h : HasDerivAt f d t) (H : Sq I) :
    HasDerivAt (fun u => tau H u (f u)) (tau H t (comm (gen H) (f t) + d)) t := by
  have he := ((wave_der H t).mul h).mul (wave_back H t)
  convert he using 1
  · rfl
  simp only [Pi.mul_apply,tau,comm,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_neg,Matrix.mul_assoc]
  abel

omit [DecidableEq I] in
theorem diff_comm (A B C : CM I) :
    comm A C - comm B C = comm (A-B) C := by
  simp only [comm,Matrix.sub_mul,Matrix.mul_sub]; abel

def speed (H J : Sq I) (B : CM I) (s : ℝ) :=
  tau J s (comm (gen (J-H)) (tau H (-s) B))

theorem speed_der (H J : Sq I) (B : CM I) (t : ℝ) :
    HasDerivAt (fun u => tau J u (tau H (-u) B)) (speed H J B t) t := by
  have hd : HasDerivAt (fun u => tau H (-u) B) (-(tau H (-t) (comm (gen H) B))) t := by
    simpa only [Function.comp_def,neg_smul,one_smul] using
      (tau_der H (-t) B).scomp t (hasDerivAt_id' t).neg
  have hc : tau H (-t) (comm (gen H) B) = comm (gen H) (tau H (-t) B) := by
    have hh (u : ℝ) := (wave_der H u).unique (wave_der' H u)
    rw [tau,comm,tau,comm,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,hh,
      ← Matrix.mul_assoc _ B (gen H),Matrix.mul_assoc _ (gen H) (wave H (- -t)),← hh (- -t)]
    simp only [Matrix.mul_assoc]
  have ha := rot_diff hd J
  rw [hc,← sub_eq_add_neg,diff_comm,gen_diff] at ha
  exact ha

theorem speed_norm [Nonempty I] (h : H.IsSymm) {J : Sq I} (hj : J.IsSymm)
    (B : CM I) (s : ℝ) :
    ‖speed H J B s‖ = ‖comm (tau H s (liftR (J-H))) B‖ := by
  rw [speed,tau_norm hj,gen_comm,norm_smul,Complex.norm_I,one_mul]
  conv_rhs => rw [← tau_norm h (-s)]
  rw [comm,comm,tau_sub,tau_mul,tau_mul,tau_neg]

theorem comm_der {f : ℝ → CM I} {t : ℝ} {d : CM I} (h : HasDerivAt f d t) (A : CM I) :
    HasDerivAt (fun u => comm A (f u)) (comm A d) t :=
  (h.const_mul A).sub (h.mul_const A)

theorem final_rot [Nonempty I] (h : H.IsSymm) {J : Sq I} (hj : J.IsSymm)
    (A B : CM I) (t : ℝ) :
    ‖comm (tau J t A) (tau J t (tau H (-t) B))‖ = ‖comm (tau H t A) B‖ := by
  rw [comm,← tau_mul,← tau_mul,← tau_sub,tau_norm hj]
  conv_rhs => rw [← tau_norm h (-t)]
  rw [comm,tau_sub,tau_mul,tau_mul,tau_neg]

end HHM.RT
