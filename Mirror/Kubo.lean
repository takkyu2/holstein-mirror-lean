module

public import Mirror.Expect
public import Mirror.ModesRT
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The thermal commutator with transposed second argument. For the real skew parts of two currents this is the paramagnetic term subtracted from the stress. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped ComplexConjugate
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {H : Sq I} {A B : CM I} {s : ℝ}

def line (H : Sq I) (β t : ℝ) (X Y : Sq I) :=
  (mean H β (comm (liftR Yᵀ) (tau H t (liftR X)))).im

omit [DecidableEq I] in
theorem comm_swap (A B : CM I) : comm A B = -comm B A := by
  rw [comm,comm,neg_sub]

theorem line_physical (H : Sq I) (β t : ℝ) (X Y : Sq I) (hy : Yᵀ = -Y) :
    line H β t X Y =
      -(mean H β (comm (tau H t (Complex.I • liftR X)) (Complex.I • liftR Y))).im := by
  have hs : comm (tau H t (Complex.I • liftR X)) (Complex.I • liftR Y) =
      (-1:ℂ) • (comm (liftR Yᵀ) (tau H t (liftR X))) := by
    rw [hy,lift_neg,comm_swap (-(liftR Y))]
    simp only [comm,tau,Matrix.mul_smul,Matrix.smul_mul,smul_smul,Complex.I_mul_I,
      neg_one_smul,Matrix.mul_neg,Matrix.neg_mul,neg_sub]
  rw [hs,mean_smul,neg_one_mul,Complex.neg_im,neg_neg]; rfl

theorem line_cont (H : Sq I) (β : ℝ) (X Y : Sq I) :
    Continuous fun t => line H β t X Y := by
  have hh := tau_cont H (liftR X)
  unfold line comm
  exact Complex.continuous_im.comp ((mean_cont H β).comp
    ((continuous_const.mul hh).sub (hh.mul continuous_const)))

theorem line_le [Nonempty I] (h : H.IsSymm) (β t : ℝ) (X Y : Sq I) :
    |line H β t X Y| ≤ 2*‖X‖*‖Y‖ := by
  refine (mean_im h _ _).trans ((comm_bound ..).trans ?_)
  rw [tau_norm h,lift_exact,lift_exact,norm_tr]; exact le_of_eq (by ring)

def weight (β x y : ℝ) := Real.exp (-β*x) - Real.exp (-β*y)

def spectral (h : H.IsSymm) (β : ℝ) (w : ℝ → ℝ) (X Y : Sq I) :=
  (∑ i, ∑ j, weight β (level h i) (level h j) * w (level h j - level h i) *
    fourier h X i j * fourier h Y i j) / partition H β

theorem mean_comm (h : H.IsSymm) (β : ℝ) (A B : CM I) :
    mean H β (comm A B) =
      (∑ i, ∑ j, (↑(weight β (level h j) (level h i)):ℂ) *
        spectrum h B i j * spectrum h A j i) / ↑(partition H β) := by
  rw [comm,mean_spec h,spec_sub,spec_mul,spec_mul]
  congr 1
  simp only [Matrix.sub_apply,Matrix.mul_apply,mul_sub,Finset.mul_sum,sum_sub_distrib,
    weight,Complex.ofReal_sub,sub_mul, mul_assoc]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem line_modes (h : H.IsSymm) (β t : ℝ) (X Y : Sq I) :
    line H β t X Y = spectral h β (fun x => Real.sin (t*x)) X Y := by
  rw [line,mean_comm h,Complex.div_ofReal_im,Complex.im_sum,spectral]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.im_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [spec_tau,spec_real,fourier_transpose,liftR_apply,transpose_apply,
    show t*(level h i-level h j) = -(t*(level h j-level h i)) by ring]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,
    add_zero,zero_add,Complex.exp_ofReal_mul_I_im,Real.sin_neg,weight]
  ring

end HHM.RT
