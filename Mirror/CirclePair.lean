module

public import Mirror.TimeMesh
public import Mirror.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The geometric sum at a nonzero Matsubara frequency has exactly the real-time Abel multiplier. -/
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

variable {β ν : ℝ}
def pole (ν x y : ℝ) : ℂ := ↑(x-y) + ↑ν * Complex.I

theorem pole_ne (hv : 0 < ν) (x y : ℝ) : pole ν x y ≠ 0 := by
  have hi : (pole ν x y).im = ν := by simp [pole]
  intro h
  rw [h,Complex.zero_im] at hi
  exact hv.ne hi

theorem circle_re (β ν x y t : ℝ) :
    (↑(Real.exp (-β*x))*Complex.exp (pole ν x y * t)).re =
      Real.cos (ν*t) * (Real.exp (-(β-t)*x) * Real.exp (-t*y)) := by
  rw [Complex.ofReal_exp,← Complex.exp_add,show ↑(-β*x) + pole ν x y * t =
    ↑(-(β-t)*x + -t*y) + ↑(ν*t)*Complex.I by unfold pole; push_cast; ring,
    Complex.exp_add,← Complex.ofReal_exp,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.ofReal_re,Complex.exp_ofReal_mul_I_re,Real.exp_add,mul_comm]

theorem circle_end (h : Harmonic β ν) (x y : ℝ) :
    (↑(Real.exp (-β*x))*((Complex.exp (pole ν x y * β)-1)/pole ν x y)).re =
      weight β x y * response ν (y-x) := by
  obtain ⟨a,ha⟩ := h
  have he : ↑(Real.exp (-β*x))*Complex.exp (pole ν x y * β) = (↑(Real.exp (-β*y)):ℂ) := by
    rw [Complex.ofReal_exp,Complex.ofReal_exp,← Complex.exp_add,
      show ↑(-β*x)+pole ν x y*β = ↑(-β*y)+↑(ν*β)*Complex.I by unfold pole; push_cast; ring,
      ha,Complex.exp_add,show (↑((a:ℝ)*(2*Real.pi)):ℂ)*Complex.I = (a:ℂ) *
        (2*↑Real.pi*Complex.I) by push_cast; ring,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  rw [← mul_div_assoc,mul_sub,he,mul_one,← Complex.ofReal_sub,Complex.div_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.normSq_apply,
    pole,Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,mul_zero,sub_zero,
    Complex.add_im,Complex.mul_im,mul_one,zero_add]
  unfold weight response
  rw [← mul_div_assoc]
  ring

theorem circle_limit (hb : 0 < β) (hv : 0 < ν) (h : Harmonic β ν) (x y : ℝ) :
    Tendsto (fun n => pitch β n * ∑ i : Fin (n+1),
      Real.cos (ν*(i.val*pitch β n)) * (Real.exp (-(β-i.val*pitch β n)*x) *
      Real.exp (-(i.val*pitch β n)*y))) atTop
      (𝓝 (weight β x y * response ν (y-x))) := by
  rw [← circle_end h x y]
  have ht := (Complex.continuous_re.tendsto _).comp
    ((mesh_limit hb (pole_ne hv x y)).const_mul (↑(Real.exp (-β*x)):ℂ))
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,mul_left_comm (↑(Real.exp (-β*x)):ℂ) (↑(pitch β n):ℂ),
    Finset.mul_sum,Complex.re_sum,show ∀ (r : ℝ) (z : ℂ), ((r:ℂ)*z).re = r*z.re by
      intros; simp,← circle_re]

end HHM.RT
