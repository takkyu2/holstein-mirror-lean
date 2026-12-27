module

public import Mirror.Partition
public import Mirror.Origin
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The off-diagonal sector of a charged Hamiltonian is bounded uniformly in the phonon rank. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open Plaquette.Crystal
open scoped Kronecker
namespace HHM.Full
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

def kineticCost (E : Type) [Fintype E] (t : ℝ) := |t| * ((Fintype.card E:ℝ)*16)

theorem kinetic_bound {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    (G : Net I E) (K : ℕ) (ω r t : ℝ) :
    ‖G.full K ω r t - Net.base K ω I‖ ≤ kineticCost E t := by
  rw [Net.full,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (sum_norm fun e => G.T_norm K r e) (abs_nonneg _)

theorem dbl_base {I : Type} [Fintype I] [DecidableEq I] (ω : ℝ)
    {a b : States I K × Bool} (h : a ≠ b) :
    dbl (liftR (Net.base K ω I)) a b = 0 := by
  rw [dbl_lift,kronecker_apply,Matrix.one_apply]
  split
  · next he =>
    have hn : a.1 ≠ b.1 := fun ha => h (Prod.ext ha he)
    simp only [Net.base,Matrix.sum_apply,offdiag hn,sum_const_zero,zero_mul]
  exact mul_zero _

theorem field_cost (sh : Shape n d m γ ξ) (K : ℕ) (ω r t : ℝ) (A : Field n d) :
    ‖charged m K ω r t γ ξ A - dbl (liftR (Net.base K ω (Site n d m)))‖ ≤
      price m t ξ A 1 + kineticCost (Arc n d m) t := by
  let H := ham n d m K ω r t γ ξ
  refine (norm_sub_le_norm_sub_add_norm_sub _ (dbl (liftR H)) _).trans (add_le_add ?_ ?_)
  · have hb := budget m K ω r t γ ξ A (z:=1) norm_one.le
    have hh : peierls m K ω r t γ ξ A = deformed m K ω r t γ ξ A 1 := by
      simpa only [Complex.ofReal_one,one_smul] using (real_form m K ω r t γ ξ A 1).symm
    rw [dbl_sub,← hh,norm_sub_rev] at hb
    exact hb
  let B := Net.base K ω (Site n d m)
  have hd : H ⊗ₖ (1 : Sq Bool) - B ⊗ₖ (1 : Sq Bool) = (H-B) ⊗ₖ (1 : Sq Bool) := by
    ext ⟨i,b⟩ ⟨j,e⟩
    simp only [Matrix.sub_apply,kronecker_apply,sub_mul]
  rw [dbl_lift,dbl_lift,hd]
  apply (tensor_norm _ _).trans
  rw [norm_one,mul_one]
  simpa only [Arc.identity] using kinetic_bound (Arc.net sh) K ω r t

theorem charged_moment (sh : Shape n d m γ ξ) (K : ℕ) (ω r t : ℝ) (A : Field n d)
    (i : States (Site n d m) K × Bool) :
    let H := charged m K ω r t γ ξ A
    (H * H) i i ≤ H i i ^ 2 + (price m t ξ A 1 + kineticCost (Arc n d m) t)^2 := by
  let H := charged m K ω r t γ ξ A
  let V := H - dbl (liftR (Net.base K ω (Site n d m)))
  have hh (j) (h : j ≠ i) : H j i = V j i := by
    dsimp only [V]
    rw [Matrix.sub_apply,dbl_base ω h,sub_zero]
  exact (second_moment (symmetric ..) i hh).trans
    (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (field_cost sh K ω r t A) 2) _)

end HHM.Full
