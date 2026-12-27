module

public import Mirror.RealNorm
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Real-time flow on every finite section, with operator norm one in the physical complex space. -/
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

def gen (H : Sq I) := Complex.I • liftR H
def wave (H : Sq I) (t : ℝ) := exp (t • gen H)
def tau (H : Sq I) (t : ℝ) (A : CM I) := wave H t * A * wave H (-t)

theorem wave_add (H : Sq I) (u v : ℝ) :
    wave H (u+v) = wave H u * wave H v := by
  rw [wave,add_smul,Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _)]
  rfl

theorem wave_zero (H : Sq I) : wave H 0 = 1 := by rw [wave,zero_smul,exp_zero]

theorem inverseR (H : Sq I) (t : ℝ) : wave H t * wave H (-t) = 1 := by
  rw [← wave_add,add_neg_cancel,wave_zero]
theorem inverseL (H : Sq I) (t : ℝ) : wave H (-t) * wave H t = 1 := by
  rw [← wave_add,neg_add_cancel,wave_zero]

theorem wave_star (h : H.IsSymm) (t : ℝ) : (wave H t)ᴴ = wave H (-t) := by
  simp only [wave,gen,← Matrix.exp_conjTranspose,conjTranspose_smul,lift_star,h.eq,
    star_trivial,Complex.star_def,Complex.conj_I,neg_smul,smul_neg]

theorem wave_norm [Nonempty I] (h : H.IsSymm) (t : ℝ) : ‖wave H t‖ = 1 := by
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self (wave H t)
  rw [wave_star h,inverseL,norm_one] at hh
  nlinarith only [hh,norm_nonneg (wave H t)]

theorem tau_neg (H : Sq I) (t : ℝ) (A : CM I) : tau H (-t) (tau H t A) = A := by
  rw [tau,tau,neg_neg,← Matrix.mul_assoc,← Matrix.mul_assoc,inverseL,one_mul,
    Matrix.mul_assoc,inverseL,Matrix.mul_one]

theorem tau_zero (H : Sq I) (A : CM I) : tau H 0 A = A := by
  rw [tau,neg_zero,wave_zero,one_mul,Matrix.mul_one]

theorem tau_add (H : Sq I) (t : ℝ) (A B : CM I) :
    tau H t (A+B) = tau H t A + tau H t B := by
  rw [tau,tau,tau,Matrix.mul_add,Matrix.add_mul]

theorem tau_sub (H : Sq I) (t : ℝ) (A B : CM I) :
    tau H t (A-B) = tau H t A - tau H t B := by
  rw [tau,tau,tau,Matrix.mul_sub,Matrix.sub_mul]

theorem tau_mul (H : Sq I) (t : ℝ) (A B : CM I) :
    tau H t (A*B) = tau H t A * tau H t B := by
  simp only [tau,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (wave H (-t)),inverseL,one_mul]

theorem tau_norm [Nonempty I] (h : H.IsSymm) (t : ℝ) (A : CM I) : ‖tau H t A‖ = ‖A‖ := by
  have ht (u : ℝ) (B : CM I) : ‖tau H u B‖ ≤ ‖B‖ := by
    rw [tau]
    simpa only [wave_norm h,one_mul,mul_one] using
      (norm_mul_le (wave H u * B) (wave H (-u))).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  exact le_antisymm (ht t A) (by simpa only [tau_neg] using ht (-t) (tau H t A))

theorem wave_der (H : Sq I) (t : ℝ) :
    HasDerivAt (wave H) (wave H t * gen H) t :=
  hasDerivAt_exp_smul_const _ _

theorem wave_der' (H : Sq I) (t : ℝ) :
    HasDerivAt (wave H) (gen H * wave H t) t :=
  hasDerivAt_exp_smul_const' _ _

theorem wave_back (H : Sq I) (t : ℝ) :
    HasDerivAt (fun u => wave H (-u)) (-(gen H * wave H (-t))) t := by
  simpa only [Function.comp_def,neg_mul,one_mul,mul_neg,mul_one,neg_smul,one_smul]
    using (wave_der' H (-t)).scomp t (hasDerivAt_id' t).neg

theorem tau_der (H : Sq I) (t : ℝ) (A : CM I) :
    HasDerivAt (fun u => tau H u A) (tau H t (comm (gen H) A)) t := by
  have he := ((wave_der H t).mul_const A).mul (wave_back H t)
  convert he using 1
  · rfl
  simp only [tau,comm,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_neg,Matrix.mul_assoc]
  abel

theorem tau_cont (H : Sq I) (A : CM I) : Continuous (fun u => tau H u A) :=
  continuous_iff_continuousAt.mpr fun t => (tau_der H t A).continuousAt

end HHM.RT
