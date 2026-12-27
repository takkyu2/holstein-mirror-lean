module

public import Mirror.Twice
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The overlap loses a definite fraction at an angle of order
(m β J L)⁻¹ᐟ². This statement involves no derivatives. -/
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

open Filter Topology Plaquette.Lattice.Time
open Cells
variable {ω r t γ ξ m K δ β} {N P : ℕ}
set_option maxHeartbeats 800000

def fourier (a : Fin n) (b : Cycle d) (m K : ℕ) (ω r t γ ξ : ℝ)
    (l : List T) (β δ x : ℝ) (j : ℕ) :=
  let v := base a b m K ω r t γ ξ l β δ j
  v ⬝ᵥ (cs x (near a m l j d)*v)

theorem loss (sh : Shape 3 d m γ ξ) (row : Cells.Row 3 m γ (ratio ω r))
    (hd : 2 ≤ d) (he : Even d) (hx : 0 ≤ ξ) (hx' : ξ ≤ 10^(-16:ℤ)) (hr : r^2*ω = 1)
    (hk : Atom.Accurate K ω r) (h : Window K ω r t β (transfer ω r) (ratio ω r))
    (hs : Sampled ω r P δ) (hc : Slab.Clock N β (rate ω r t)) (hl : β ≤ length d)
    (a : Fin 3) :
    ∀ᶠ j in atTop, 10^(-24:ℤ)*partition (ham 3 d m K ω r t γ ξ) β <
      2*(size (base a b m K ω r t γ ξ (train N P) β δ j) -
        fourier a b m K ω r t γ ξ (train N P) β δ
          (angle (Slab.level m d β (rate ω r t))) j) := by
  have hp := Slab.panels sh row hd he hx hx' hr hk h hs hc hl a
  have ha := overlap b m K ω r t γ ξ (train N P) β δ (filterWeight m ω r δ)
    a he sh.pos h.hg hx (allotted hs hc.fit) hs.fine (Slab.space sh h hl).pos hp
  have hu := twice (γ:=γ) a b K he sh.pos sh.cap h.hg hx hs hc.pos hc.fit
  have hz := positive (hermitian 3 d m K ω r t γ ξ) β
  have ho := Slab.space sh h hl
  have hi := transfer_pos (by linarith only [h.hw] : 0 ≤ ω) r
  filter_upwards [ha,hu,eventually_gt_atTop (0:ℕ)] with j hj hj' hj''
  exact detect ho.pos ho.tiny hz (bridge ..)
    (cost_area a sh.pos h.hg hi hs hc ho hj'') hj hj'

end HHM.Wind
