module

public import Mirror.CompareRT
public import Mirror.Handed
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The tangential real current on the right half is the transpose of the corresponding insertion on the left. -/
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

open Axis (foldBox leftHalf rightHalf)
open Transverse (parallel left_parallel right_parallel)
variable (a : Fin n) (b : Cycle d) (m K : ℕ) (r t ξ : ℝ) (k : Trans a)

theorem geometry (he : Even d) (ht : 0 ≤ t) (hx : 0 ≤ ξ) (ω γ : ℝ) :
    Reflects (foldBox a b m K) (ham n d m K ω r t γ ξ) ∧
    Exchange (foldBox a b m K) (ham n d m K ω r t γ ξ) := by
  have hh := Axis.separate_box a b m K ω r t γ ξ
  rw [← Axis.beam_sum a b m K r t ξ he ht hx,map_sum] at hh
  let A := Axis.interior a b m K ω r t γ ξ
  let B := Axis.launch a d m K r t ξ
  exact ⟨reflects_of _ A B hh,exchange_of _ A B hh⟩

theorem ltr (A : Sq (States (Axis.Half a d m) K)) :
    leftHalf a b m K Aᵀ = (leftHalf a b m K A)ᵀ := by
  change twin (foldBox a b m K) Aᵀ 1 = (twin (foldBox a b m K) A 1)ᵀ
  rw [twin,twin,← Signed.push_transpose,← kroneckerMap_transpose,transpose_one]

theorem rtr (A : Sq (States (Axis.Half a d m) K)) :
    rightHalf a b m K Aᵀ = (rightHalf a b m K A)ᵀ := by
  change twin (foldBox a b m K) 1 Aᵀ = (twin (foldBox a b m K) 1 A)ᵀ
  rw [twin,twin,← Signed.push_transpose,← kroneckerMap_transpose,transpose_one]

def tangential (v : Half a d) :=
  (1/2:ℝ) • ((parallel a b m K r t ξ k v)ᵀ - parallel a b m K r t ξ k v)

theorem parallel_skew (f : Half a d → ℝ) :
    (mix (tangential a b m K r t ξ k) f)ᵀ = -mix (tangential a b m K r t ξ k) f := by
  simp only [mix,tangential,transpose_sum,transpose_smul,transpose_sub,transpose_transpose,
    ← sum_neg_distrib,← smul_neg,neg_sub]

theorem full_tangent (f : Grid n d → ℝ) :
    mix (current m K r t ξ k.val) f =
      duet (foldBox a b m K)
        (mix (tangential a b m K r t ξ k) (f ∘ cells a b false))
        (mix (tangential a b m K r t ξ k) (f ∘ cells a b true)) := by
  let g := tangential a b m K r t ξ k
  change _ = leftHalf a b m K (mix g (f ∘ cells a b false)) +
    (rightHalf a b m K (mix g (f ∘ cells a b true)))ᵀ
  have hl (v : Half a d) :
      leftHalf a b m K (g v) = current m K r t ξ k.val (cells a b false v) := by
    unfold g
    rw [tangential,map_smul,map_sub,ltr,left_parallel]; rfl
  have hr (v : Half a d) :
      (rightHalf a b m K (g v))ᵀ = current m K r t ξ k.val (cells a b true v) := by
    unfold g
    rw [tangential,map_smul,map_sub,rtr,transpose_smul,transpose_sub,
      right_parallel,current]
  rw [mix,split_grid a b]
  simp only [mix,map_sum,map_smul,transpose_sum,transpose_smul,hl,hr,Function.comp_apply,
    Fintype.sum_prod_type]
  rfl

end HHM.RT
