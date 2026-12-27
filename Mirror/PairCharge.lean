module

public import Mirror.Currents
public import Mirror.Tally
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The generator of a local pair-phase rotation, including the neutral background. Its elementary charge is one half. -/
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

open Atom
variable (m K : ℕ) (f : Grid n d → ℝ) (r : ℝ)

def density := ∑ y : Site n d m, (f y.1/2) • axisZ y K
def grad (j : Fin n) (x : Grid n d) := f (step j x) - f x

theorem density_sym : (density m K f)ᵀ = density m K f := by
  simp only [density,transpose_sum,transpose_smul,Z_tr]

theorem density_le : ‖density m K f‖ ≤ m * ∑ x, |f x| := by
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ y : Site n d m, |f y.1| := by
      refine sum_le_sum fun y _ => ?_
      rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      refine (mul_le_of_le_one_right (by positivity) (Z_norm ..)).trans ?_
      linarith only [abs_nonneg (f y.1)]
    _ = _ := by rw [Fintype.sum_prod_type]; simp [← Finset.mul_sum]

theorem density_create (x : Site n d m) (a : Bool) :
    lie (density m K f) (createW K r x a) = (f x.1/2) • createW K r x a := by
  rw [density,lie_one x _ (fun y hy => ((HHM.System.off_Z hy.symm).make r a).smul_left _),
    lie_scale,HHM.System.create_Z]

theorem density_annihilate (x : Site n d m) (a : Bool) :
    lie (density m K f) (createW K r x a)ᵀ = (-(f x.1/2)) • (createW K r x a)ᵀ := by
  have he := congrArg Matrix.transpose (density_create m K f r x a)
  rw [lie_tr,density_sym,transpose_smul] at he
  rw [neg_smul,← he,neg_neg]

theorem density_leg (x : Site n d m) (a p : Bool) :
    lie (density m K f) (leg K r x a p) = (f x.1 * Wind.electron p) • leg K r x a p := by
  cases p
  · rw [leg,density_create,Wind.electron,ite_eq_right (by decide),mul_one_div]
  rw [leg,density_annihilate,Wind.electron,ite_eq_left rfl,mul_neg,mul_one_div]

theorem density_move (x y : Site n d m) :
    lie (density m K f) (move K r x y) = ((f y.1-f x.1)/2) • move K r x y := by
  rw [move,lie_last,Finset.smul_sum]
  apply sum_congr rfl; intro a _
  rw [lie_mul,density_create,density_annihilate,Matrix.smul_mul,Matrix.mul_smul,
    ← add_smul,sub_div,sub_eq_add_neg]

theorem density_site (ω : ℝ) (x : Site n d m) : lie (density m K f) (siteHam K ω x) = 0 := by
  apply lie_eq_zero
  apply Commute.sum_left
  intro y _
  apply Commute.smul_left
  by_cases h : y = x
  · subst y; exact (HHM.System.site_Z ..).symm
  exact ((off_site h _).Z).symm

theorem density_local (ω t γ : ℝ) (x : Grid n d) :
    lie (density m K f) (localSum m K ω r t γ x) = 0 := by
  simp only [localSum,lie_last,lie_sub,density_site,lie_smul,bond,lie_add,density_move,
    sub_self,zero_div,zero_smul,add_zero,smul_zero,sum_const_zero]

end HHM.RT
