module

public import Mirror.ComplexCap
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Complex continuation of a pair field. The majorant may grow with
volume and inverse temperature. It is uniform in the phonon cutoff. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
open scoped Kronecker
namespace HHM.Full
set_option synthInstance.maxSize 8192

open Plaquette.Crystal
variable {I : Type} {n d : ℕ}
abbrev Field (n d : ℕ) := Fin n → Grid n d → ℝ

def coefficient (x : ℝ) (z : ℂ) := Complex.exp (z * (x/2:ℝ) * Complex.I) - 1

def phaseTerm (M : Sq I) (x : ℝ) (z : ℂ) :=
  coefficient x z • liftR M + coefficient (-x) z • liftR Mᵀ

theorem real_ray (M : Sq I) (x s : ℝ) : phaseTerm M x s = Wind.tilt M (s*x) := by
  have h (a : ℝ) : coefficient a s = Plaquette.Mirror.phase (1/2) (s*a) - 1 := by
    simp only [coefficient,Mirror.phase,Complex.ofReal_mul,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat]
    ring_nf
  rw [phaseTerm,Wind.tilt,h,h,mul_neg,Mirror.phase,Mirror.phase,Mirror.phase,neg_mul,mul_neg]

theorem coeff_bound (x : ℝ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖coefficient x z‖ ≤ Real.exp (R*|x/2|)+1 := by
  refine (norm_sub_le ..).trans ?_
  rw [norm_one,Complex.norm_exp]
  refine add_le_add_left (Real.exp_le_exp.mpr ?_) _
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)

variable [Fintype I] [DecidableEq I]

def fee (c R x : ℝ) := c * ((Real.exp (R*|x/2|)+1)*factor)

theorem ray_bound {M : Sq I} {c : ℝ} (hc : ‖M‖ ≤ c) (x : ℝ)
    {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖dbl (phaseTerm M x z)‖ ≤ fee c R x + fee c R (-x) := by
  have hp := factor_pos
  have he {X : Sq I} (a : ℝ) (h : ‖X‖ ≤ c) :
      ‖dbl (coefficient a z • liftR X)‖ ≤ fee c R a :=
    (dbl_bound _ _).trans (mul_le_mul h
      (mul_le_mul_of_nonneg_right (coeff_bound a hz) hp.le)
      (by positivity) ((norm_nonneg _).trans h))
  rw [phaseTerm,dbl_add]
  exact (norm_add_le ..).trans (add_le_add (he x hc) (he (-x) ((norm_tr _).le.trans hc)))

variable (m K : ℕ) (ω r t γ ξ : ℝ)
def deformed (A : Field n d) (z : ℂ) :=
  liftR (ham n d m K ω r t γ ξ) -
    ∑ i, ∑ x, phaseTerm (directed m K r t ξ i x) (A i x) z

theorem real_form (A : Field n d) (s : ℝ) :
    deformed m K ω r t γ ξ A s = peierls m K ω r t γ ξ (s • A) := by
  apply neg_injective
  rw [Wind.adjust]
  simp only [deformed,real_ray,Pi.smul_apply,smul_eq_mul]
  abel

def cost (m : ℕ) (t ξ : ℝ) (i : Fin n) (x : Grid n d) :=
  ∑ a : Fin m, ∑ b, |link t ξ i x a b| * 2

theorem cost_bound (i : Fin n) (x : Grid n d) :
    ‖directed m K r t ξ i x‖ ≤ cost m t ξ i x := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (move_short ..) (abs_nonneg _)

def price (A : Field n d) (R : ℝ) :=
  ∑ i, ∑ x, (fee (cost m t ξ i x) R (A i x) + fee (cost m t ξ i x) R (-(A i x)))

theorem budget (A : Field n d) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖dbl (liftR (ham n d m K ω r t γ ξ) - deformed m K ω r t γ ξ A z)‖ ≤
      price m t ξ A R := by
  simp only [deformed,sub_sub_cancel,dbl_sum,price]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (sum_le_sum fun x _ => ray_bound (cost_bound ..) _ hz))

end HHM.Full
