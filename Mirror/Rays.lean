module

public import Mirror.Separate
public import Mirror.Plates
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Contractions for the whole cut and its two ends. Transfer
through either end changes by one pair, with its original sign. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Surface Plaquette.Surface.Phase
open scoped Kronecker
namespace HHM.Wind
set_option synthInstance.maxSize 8192

open Test Plaquette.Crystal.Layer
open Flow (length length_pos)
variable {n d : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (a : Fin n) (b : Cycle d) (m K : ℕ) (ω r t γ ξ : ℝ)
    (l : List T) (β δ : ℝ) (w : T → T → ℝ) (j : ℕ)

def sideWeight (a : Fin n) (d : ℕ) (c : Bool) (x : Edge a d) :=
  if x.1 = c then (length d ^ (n-1))⁻¹ else 0

def coeff (c : Bool) : Pin a d T → ℝ := weight w (sideWeight a d c)

def beam (d : ℕ) (c : Bool) :=
  takePairs (ribbon l) j (pin (d:=d) a m t δ) (coeff a w c)

abbrev base := (board a b m K ω r t γ ξ l β δ).vacuum (ribbon l) j
abbrev tally (d : ℕ) := Phase.count (flux (d:=d) a m) (subdivide j (ribbon l))
abbrev near (d : ℕ) := Phase.count (front (d:=d) a m) (subdivide j (ribbon l))

omit [Fintype T] in
theorem wired (i : Pin a d T) (s : Bool) (u : Tag T) (c : Axis.Beam a d m)
    (h : pin a m t δ i s u c ≠ 0) :
    c.1 = i.1.1 ∧ c.2.2.2.1 = i.2.1 := by
  have hh : c = portAt a m i s := by
    by_contra hh
    simp [pin,ite_apply,spur,hh] at h
  subst c
  exact ⟨rfl,rfl⟩

omit [Fintype T] [DecidableEq T] in
theorem supported (z : Bool) (i : Pin a d T) (hi : coeff a w z i ≠ 0) :
    i.1.1 = z := by
  by_contra h
  simp [coeff,weight,sideWeight,h] at hi

def pairFlux (i : Pin a d T) := -electron i.2.1 + -electron i.2.1

omit [Fintype T] in
theorem both (i : Pin a d T) :
    Shift (tally a m l j d) (pairOp (ribbon l) j (pin a m t δ i)) (pairFlux a i) := by
  apply pair_shift
  intro s u c h
  exact congrArg electron (wired a m t δ i s u c h).2

omit [Fintype T] in
theorem one (z : Bool) (i : Pin a d T) (hi : coeff a w z i ≠ 0) :
    Shift (near a m l j d) (pairOp (ribbon l) j (pin a m t δ i))
      ((if z then 0 else 1)*pairFlux a i) := by
  have hx : ((if z then 0 else 1)*pairFlux a i) =
      -(if z then 0 else electron i.2.1) + -(if z then 0 else electron i.2.1) := by
    cases z <;> simp [pairFlux]
  rw [hx]
  apply pair_shift
  intro s u c h
  obtain ⟨h₁,h₂⟩ := wired a m t δ i s u c h
  rw [front,h₁,supported a w z i hi,flux,h₂]

theorem bridge :
    Bridge (tally a m l j d) (near a m l j d) (base a b m K ω r t γ ξ l β δ j)
      (beam a m t l δ w j d false) (beam a m t l δ w j d true) := by
  refine banks ((tracker a b m K ω r t γ ξ (width l β δ)).balance (ribbon l) j)
    (t:=pairFlux a) ?_ (both a m t l δ j) (one a m t l δ w j false)
    (one a m t l δ w j true)
  intro i
  unfold pairFlux electron
  split <;> norm_num

end HHM.Wind
