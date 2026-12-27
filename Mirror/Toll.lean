module

public import Mirror.Rays
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The transverse area in the CAR cost and the sign at each end. -/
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

omit [Fintype T] [DecidableEq T] in
theorem ends :
    Apart (locate false) (locate true) (coeff (d:=d) a w true) (coeff a w false) := by
  intro i k hi hk
  have hh : i.1.1 ≠ k.1.1 := by rw [supported a w true i hi,supported a w false k hk]; decide
  exact ⟨fun he => hh (congrArg (fun x => x.1.1) he),
    fun he => hh (congrArg (fun x => x.1.1) he)⟩

theorem side_cost (d : ℕ) (c : Bool) :
    (∑ i : Edge a d, sideWeight a d c i ^ 2) = (length d ^ (n-1))⁻¹ := by
  have hp := length_pos d
  rw [Fintype.sum_prod_type]
  cases c <;> simp [sideWeight] <;> field_simp <;> rfl

omit [DecidableEq T] in
theorem fee_eq (d : ℕ) (c : Bool) :
    (∑ i : Pin a d T, coeff a w c i ^ 2 * (intensity m t δ ^ 2)^2) =
    Test.cost m t δ w / length d ^ (n-1) := by
  rw [div_eq_mul_inv,← side_cost a d c]
  exact pin_cost m t δ w _

theorem fees {u : ℝ} (hl : l.Nodup) (ha : ∀ v, v ∈ l)
    (hj : 0 < j) (hc : Test.cost m t δ w / length d ^ (n-1) ≤ u^2) :
    Charges (beam a m t l δ w j d false) (beam a m t l δ w j d true) (400*u) := by
  refine Wind.charges (matrix_pins a m t l δ hl ha) hj (ends a w) ?_ ?_
  all_goals rw [fee_eq]; linarith only [hc,sq_nonneg u]

variable {m t ω r δ β j} {N P : ℕ}

theorem cost_area {u : ℝ} (a : Fin 3) (hm : 0 < m) (ht : 0 < t)
    (hp : 0 < transfer ω r) (hs : Sampled ω r P δ)
    (h : Slab.Clock N β (rate ω r t))
    (hl : Slab.Size (length d) (Slab.scale m β (rate ω r t)) u) (hj : 0 < j) :
    Charges (beam a m t (train N P) δ (filterWeight m ω r δ) j d false)
      (beam a m t (train N P) δ (filterWeight m ω r δ) j d true) (400*u) := by
  apply fees _ _ _ _ _ _ _ (train_unique ..) train_at hj
  have hb := (normalized_fee hm h.pos ht hs hp).trans (h.unit hm (mul_pos hp (sq_pos_of_pos ht)))
  have he := hl.price hb
  rw [show (3:ℕ)-1=2 from rfl]
  have hh := length_pos d
  rw [div_le_iff₀ (by positivity)] at he ⊢
  exact he.trans (mul_le_mul_of_nonneg_left (by
    rw [sq]; exact le_mul_of_one_le_left hh.le hl.long) (sq_nonneg _))

end HHM.Wind
