module

public import Mirror.Handed
public import Mirror.CutTrace
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Reflection of arbitrary profiles for fields on bonds parallel to
the reflecting hyperplane. No temperature or filling constraint here. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator ComplexConjugate
namespace HHM.Transverse
set_option synthInstance.maxSize 8192

open Plaquette.Crystal
variable {n d : ℕ} (a : Fin n) (b : Cycle d) (m K : ℕ) (ω r t γ ξ : ℝ)
    (k : Trans a) (f : Grid n d → ℝ)
set_option maxHeartbeats 600000
open Axis (foldBox)

theorem sum_left {I J : Type} [DecidableEq I] [Fintype J] (F : J → CM I) :
    (∑ i, F i) ⊗ₖ (1 : CM I) = ∑ i, F i ⊗ₖ (1 : CM I) := by
  ext; simp [Matrix.sum_apply,Finset.sum_mul]

theorem sum_right {I J : Type} [DecidableEq I] [Fintype J] (F : J → CM I) :
    (1 : CM I) ⊗ₖ (∑ i, F i) = ∑ i, (1 : CM I) ⊗ₖ F i := by
  ext; simp [Matrix.sum_apply,Finset.mul_sum]

def extra (l : Half a d → ℝ) := ∑ v, Wind.tilt (parallel a b m K r t ξ k v) (l v)

def wall (l : Half a d → ℝ) :=
  liftR (Axis.interior a b m K ω r t γ ξ) + extra a b m K r t ξ k l

def center (d : ℕ) :=
  liftR (∑ i, Axis.launch a d m K r t ξ i ⊗ₖ Axis.launch a d m K r t ξ i)

theorem extras :
    (foldBox a b m K).pushC
      (extra a b m K r t ξ k (f ∘ cells a b false) ⊗ₖ 1 +
        1 ⊗ₖ bar (extra a b m K r t ξ k (f ∘ cells a b true))) =
      ∑ x, Wind.tilt (directed m K r t ξ k.val x) (f x) := by
  rw [extra,extra,bar_sum,sum_left,sum_right,map_add,map_sum,map_sum,split_grid a b]
  simp only [pad_tilt,other_tilt,Function.comp_apply]
  change (∑ v, Wind.tilt (Axis.leftHalf a b m K (parallel a b m K r t ξ k v))
    (f (cells a b false v))) +
    (∑ v, Wind.tilt (Axis.rightHalf a b m K (parallel a b m K r t ξ k v))ᵀ
    (f (cells a b true v))) = _
  simp only [left_parallel,right_parallel,Fintype.sum_prod_type]
  rfl

theorem middle (he : Even d) (ht : 0 ≤ t) (hx : 0 ≤ ξ) :
    (foldBox a b m K).pushC
      (joint (liftR (Axis.interior a b m K ω r t γ ξ))
        (liftR (Axis.interior a b m K ω r t γ ξ)) (center a m K r t ξ d)) =
      -liftR (ham n d m K ω r t γ ξ) := by
  have hh := Wind.origin_push a b m K ω r t γ ξ he ht hx
  simp only [Wind.cross,wave,Finset.sum_apply,phase_at_zero,one_smul,twin,liftR_add,
    real_kron,liftR_one] at hh
  simp only [joint,bar_real,center,liftR_sum,real_kron]
  exact hh

theorem identify (he : Even d) (ht : 0 ≤ t) (hx : 0 ≤ ξ) :
    (foldBox a b m K).pushC (joint (wall a b m K ω r t γ ξ k (f ∘ cells a b false))
      (wall a b m K ω r t γ ξ k (f ∘ cells a b true)) (center a m K r t ξ d)) =
      -peierls m K ω r t γ ξ (Wind.alongAxis k.val f) := by
  rw [Wind.adjust_axis,← middle a b m K ω r t γ ξ he ht hx,← extras a b m K r t ξ k f,
    ← map_add]
  congr 1
  simp only [wall,joint,bar_add,add_kronecker,kronecker_add]
  abel

end HHM.Transverse
