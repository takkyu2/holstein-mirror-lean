module

public import Mirror.Inherit
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Pair helicity and transverse response for the full oscillator trace.
The field is on links and is measured in pair units. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
open scoped Kronecker
namespace HHM.Full
set_option synthInstance.maxSize 8192

open Plaquette.Crystal
open Flow (length length_pos)
open Transverse (Flat)
open Test (rate)
open Wind (Witness)
variable {d m : ℕ} {ω r t γ ξ β : ℝ}
set_option maxHeartbeats 600000

def helicity (a : Fin 3) (d m : ℕ) (ω r t γ ξ β : ℝ) :=
  curvature (free β (wound a d m ω r t γ ξ β))/length d

def response (a : Fin 3) (m : ℕ) (ω r t γ ξ β : ℝ) (f : Grid 3 d → ℝ) :=
  curvature (free β (parallel a m ω r t γ ξ β f))

theorem rigid (a : Fin 3) (sh : Shape 3 d m γ ξ) (hw : 0 < ω)
    (he : Even d) (ht : 0 < t) (hx : 0 ≤ ξ) (hb : 0 < β)
    (e : Witness (wound a d m ω r t γ ξ β) (Slab.level m d β (rate ω r t))) :
    10^(-34:ℤ)*m*rate ω r t ≤ helicity a d m ω r t γ ξ β ∧
    ∀ f : Grid 3 d → ℝ, Flat a f → (∑ x, f x ^ 2)*helicity a d m ω r t γ ξ β ≤
      response a m ω r t γ ξ β f := by
  let W := wound a d m ω r t γ ξ β
  let J := rate ω r t
  have hp : ∀ x, 0 < W x := fun x => Z_pos sh hw r t hb _
  have hh : Twice W (curvature W) := Twice.of_smooth (Z_smooth sh hw r t hb _)
  have hl := length_pos d
  have hm := sh.pos
  have hj : 0 < J := mul_pos (transfer_pos hw.le r) (sq_pos_of_pos ht)
  have hu : 0 < Slab.level m d β J := by unfold Slab.level Slab.scale; positivity
  have hs : Slab.level m d β J ^ 2 = 1/(β*(m*J*length d)) := by
    rw [Slab.level,Slab.scale,Real.sq_sqrt (by positivity)]
    ring
  constructor
  · rw [helicity,le_div_iff₀ hl]
    exact le_trans (by unfold J; ring_nf; exact le_rfl) (force hh hp e hb (by positivity) hu hs)
  intro f hf
  let U := parallel a m ω r t γ ξ β f
  have hp' : ∀ x, 0 < U x := fun x => Z_pos sh hw r t hb _
  have hh' : Twice U (curvature U) := Twice.of_smooth (Z_smooth sh hw r t hb _)
  have he' : U 0 = W 0 := by simp [U,W,wound,parallel,line]
  have hc := read_off hh hp (fun x => sub_nonneg.mp (e.peak x))
    hh' hp' he' (fun x => length d * f x) (compare sh hw r t hb a f hf he ht.le hx) hb
  have hV : (Fintype.card (Grid 3 d):ℝ) = length d ^ 3 := Layer.volume_count _ _
  simp only [hV,mul_pow,← Finset.mul_sum] at hc
  rw [helicity,response,← mul_div_assoc,div_le_iff₀ hl]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hl)
  change length d ^ 2 * _ ≤ _
  unfold W U at hc
  linarith only [hc]

end HHM.Full
