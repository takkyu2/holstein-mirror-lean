module

public import Mirror.Toll
public import Mirror.Overlaps
public import Mirror.Detect
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The finite history bound needs one remaining input, the size
of the ordered eight-label trace. All other inputs follow from slabs. -/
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

open Plaquette.Lattice.Time Filter Topology

theorem overlap (a : Fin 3) {u : ℝ} (he : Even d) (hm : 0 < m) (ht : 0 < t)
    (hx : 0 ≤ ξ) (hb : l.length*δ ≤ β) (hd : 0 < δ) (hu : 0 < u)
    (hp : Slab.Plates (experiment m K ω r t γ ξ l β δ w 3 d) a u) :
    ∀ᶠ j in atTop, Bounds (base a b m K ω r t γ ξ l β δ j)
      (beam a m t l δ w j d false) (beam a m t l δ w j d true) u
      (partition (ham 3 d m K ω r t γ ξ) β) := by
  let z := partition (ham 3 d m K ω r t γ ξ) β
  have hz : 0 < z := positive (hermitian ..) _
  have hx' := (base_limit a b m K ω r t γ ξ l β δ he ht.le hx hb hd.le).eventually
    (gt_mem_nhds (show z < 2*z by linarith only [hz]))
  have hm' (c) : ∀ᶠ j in atTop, size (beam a m t l δ w j d c *ᵥ
      base a b m K ω r t γ ξ l β δ j) < 4*z := by
    refine (ray_limit a b m K ω r t γ ξ l β δ w he hm ht hx hb hd c).eventually (gt_mem_nhds ?_)
    exact mul_lt_mul_of_pos_right ((hp.upper _ _).trans_lt (by norm_num)) hz
  have hgap : ∀ᶠ j in atTop, size (gap a m t l δ w j d *ᵥ
      base a b m K ω r t γ ξ l β δ j) < 3*u^2*z := by
    refine (gap_limit a b m K ω r t γ ξ l β δ w he hm ht hx hb hd).eventually (gt_mem_nhds ?_)
    exact mul_lt_mul_of_pos_right ((hp.gap _ _ _ _).trans_lt
      (mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos hu))) hz
  have hl := (along_limit a b m K ω r t γ ξ l β δ w he hm ht hx hb hd).eventually
    (lt_mem_nhds (mul_lt_mul_of_pos_right
      ((by norm_num : (0.002:ℝ)<0.003).trans_le (hp.lower _ _)) hz))
  filter_upwards [hx',hm' false,hm' true,hgap,hl] with j hj hf ht' hg hw
  exact ⟨le_of_lt hj,hf.le,ht'.le,hg.le,le_of_lt hw⟩

end HHM.Wind
