module

public import Mirror.Across
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Limits of the three kinds of overlap on the crossing space. -/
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

def gap (d : ℕ) := beam a m t l δ w j d false - beam a m t l δ w j d true
def cascade (d : ℕ) := beam a m t l δ w j d false * beam a m t l δ w j d true

variable (he : Even d) (hm : 0 < m) (ht : 0 < t) (hx : 0 ≤ ξ)
    (hb : l.length*δ ≤ β) (hd : 0 < δ)
include he hm ht hx hb hd

theorem ray_limit (c : Bool) :
    Tendsto (fun j => size (beam a m t l δ w j d c *ᵥ base a b m K ω r t γ ξ l β δ j)) atTop
      (𝓝 (cov (experiment m K ω r t γ ξ l β δ w n d) (plane a (lhs b c)) (plane a (rhs b c)) *
        partition (ham n d m K ω r t γ ξ) β)) :=
  (cov_limit a b m K ω r t γ ξ l β δ w he ht.le hx hb hd.le _ _).congr' (Eventually.of_forall fun j =>
    (active a b m K ω r t γ ξ l β δ w j c hm ht hd).across (plane_step a b (bank d c)))

theorem gap_limit :
    Tendsto (fun j => size (gap a m t l δ w j d *ᵥ base a b m K ω r t γ ξ l β δ j)) atTop
      (𝓝 (cov (experiment m K ω r t γ ξ l β δ w n d)
        (plane a (lhs b false)-plane a (lhs b true)) (plane a (rhs b false)-plane a (rhs b true)) *
        partition (ham n d m K ω r t γ ξ) β)) :=
  (cov_limit a b m K ω r t γ ξ l β δ w he ht.le hx hb hd.le _ _).congr' (Eventually.of_forall fun j =>
    ((active a b m K ω r t γ ξ l β δ w j false hm ht hd).sub
      (active a b m K ω r t γ ξ l β δ w j true hm ht hd)).across
      (across_sub (plane_step a b (bank d false)) (plane_step a b (bank d true))))

theorem along_limit :
    Tendsto (fun j => base a b m K ω r t γ ξ l β δ j ⬝ᵥ
      (cascade a m t l δ w j d *ᵥ base a b m K ω r t γ ξ l β δ j)) atTop
      (𝓝 (cov (experiment m K ω r t γ ξ l β δ w n d) (plane a (lhs b false))
        (plane a (lhs b true)) * partition (ham n d m K ω r t γ ξ) β)) :=
  (cov_limit a b m K ω r t γ ξ l β δ w he ht.le hx hb hd.le _ _).congr' (Eventually.of_forall fun j =>
    (active a b m K ω r t γ ξ l β δ w j false hm ht hd).along
      (active a b m K ω r t γ ξ l β δ w j true hm ht hd)
      (plane_step a b _).2.1 (plane_step a b _).2.1 (commute ..))

end HHM.Wind
