module

public import Mirror.Many
public import Plaquette.PlaneCov
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Reflection positivity of the measured pair across every cut,
including disjoint pairs in a plane perpendicular to the normal. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Crystal.Layer
open Plaquette.Lattice.Time
namespace HHM.Slab
set_option synthInstance.maxSize 8192
variable {n d m K N P : ℕ} {ω r t γ ξ β δ : ℝ}

open Test

theorem regular (n d m K N P : ℕ) (ω r t γ ξ β δ : ℝ) :
    Regular (Test.Q n d m K N P ω r t γ ξ β δ) := by
  let B := blocks m N P ω r δ (ham n d m K ω r t γ ξ) β site
  have he : Test.Q n d m K N P ω r t γ ξ β δ = formOf B :=
    funext fun f => expand ..
  rw [he]
  exact regular_pull B (π:=id) (fun _ _ => rfl) (fun _ _ => rfl)

theorem reflection (K : ℕ) (γ : ℝ) (he : Even d) (hm : 0 < m) (ht : 0 < t)
    (hx : 0 ≤ ξ) (hs : Sampled ω r P δ) (hb : N*span ≤ β) :
    Reflections (Test.Q n d m K N P ω r t γ ξ β δ) := by
  have hk := regular n d m K N P ω r t γ ξ β δ
  have hl := allotted hs hb
  refine ⟨hk,fun a b f w h => turn a b m K ω r t γ ξ (train N P) β δ
    (filterWeight m ω r δ) he ht.le hx hl hs.fine.le f w h.1 h.2,?_⟩
  intro a b f w h
  have hp := fold_cost a b m K ω r t γ ξ (train N P) β δ
    (filterWeight m ω r δ) he hm ht hx hl hs.fine (train_unique ..) train_at h.panel
  change Test.Q n d m K N P ω r t γ ξ β δ (f-w) ≤
    (Test.Q n d m K N P ω r t γ ξ β δ (f+w) +
     Test.Q n d m K N P ω r t γ ξ β δ (-(f+w)))/2 + _ at hp
  rw [hk.neg] at hp
  simp only [Pi.zero_apply,zero_pow (by decide : (2:ℕ) ≠ 0),sum_const_zero,mul_zero] at hp
  rw [cov]
  linarith only [hp]

end HHM.Slab
