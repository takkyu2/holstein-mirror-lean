module

public import Mirror.Each
public import Mirror.BareGlide
public import Mirror.BareLocal
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Bounds for off-site correlations in terms of the physical real field, uniform in both orbital labels. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal
namespace HHM.Cells
open HHM.System
set_option synthInstance.maxSize 8192
variable {n d m K : ℕ} {γ ξ ω r c δ g β : ℝ}

open Atom
def obs (n d m K : ℕ) (ω r g γ ξ β : ℝ) (a b : Fin m) (x y : Grid n d) :=
  realCorr n d m K ω r g γ ξ β a b x y / franck r ^ 2

variable {A : Grid n d → Sq (States (Site n d m) K)}

namespace Window
variable (w : Window K ω r g β c δ) (sh : Shape n d m γ ξ)
include w

theorem obs_eq (sh : Shape n d m γ ξ) (a b : Fin m) (x y : Grid n d) :
    obs n d m K ω r g γ ξ β a b x y =
    (crystal sh K r w.hw).avg g β (bare K r (x,a) * bare K r (y,b)) / franck r ^ 2 := by
  rw [obs,realCorr,System.avg,crystal_ham]; rfl

theorem off_est (sh : Shape n d m γ ξ) (hr : r^2 ≤ 1) (a b : Fin m)
    {x y : Grid n d} (hxy : x ≠ y) :
    |obs n d m K ω r g γ ξ β a b x y -
      xx ((crystal sh K r w.hw).avg g β) (x,a) (y,b) / 4| ≤ 10^(-12:ℤ) := by
  let G := crystal sh K r w.hw
  have he : (x,a) ≠ (y,b) := by simp [hxy]
  have hh := bare_two (G.law g β) (by linarith only [w.hg] : 0 ≤ 200000*g)
    (G.cold w.hw w.hb w.hg.le w.hc) r he
  have hf := pow_le_pow_left₀ (by norm_num) (franck_lo hr) 2
  have ht := w.hi
  have hp : 0 < franck r^2 := pow_pos (franck_pos r) _
  rw [w.obs_eq sh,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine hh.trans ?_
  norm_num at ht ⊢
  linarith only [ht,hf]

theorem raw_est (sh : Shape n d m γ ξ) (row : Row n m γ δ) (hx : 0 ≤ ξ)
    (hx' : ξ ≤ 10^(-16:ℤ)) (hr : r^2 ≤ 1) (hl : 10^17 ≤ β*(c*g^2))
    (a b : Fin m) {x y : Grid n d} (hxy : x ≠ y) :
    |(crystal sh K r w.hw).avg g β (raw m K x * raw m K y) -
      obs n d m K ω r g γ ξ β a b x y| ≤ 0.00006 := by
  have ha := (w.aligned sh row hx hx' hl).each (w.valid sh) hxy a b
  have hb := w.off_est sh hr a b hxy
  rw [abs_sub_comm] at hb
  exact (abs_sub_le ..).trans ((add_le_add ha hb).trans (by norm_num))

theorem correct_est (sh : Shape n d m γ ξ) (row : Row n m γ δ) (hx : 0 ≤ ξ)
    (hx' : ξ ≤ 10^(-16:ℤ)) (hr : r^2 ≤ 1) (hl : 10^17 ≤ β*(c*g^2))
    (ha : Test.Adjusted K Test.site A)
    (a b : Fin m) {x y : Grid n d} (hxy : x ≠ y) :
    (crystal sh K r w.hw).avg g β (A x * A y) ≤
      obs n d m K ω r g γ ξ β a b x y + 0.0001 := by
  have hh := (abs_le.mp (w.raw_est sh row hx hx' hr hl a b hxy)).2
  have hm : ‖raw m K x‖ ≤ 1 := (Test.probe_norm sh.pos K Test.site x).trans (by norm_num)
  have ht : ‖A x * A y - raw m K x * raw m K y‖ ≤ 10^(-13:ℤ) := by
    rw [show A x * A y - raw m K x * raw m K y =
      (A x - raw m K x) * A y + raw m K x * (A y - raw m K y) by rw [sub_mul,mul_sub]; abel]
    exact (plus_cap (product_le (ha.dist x) (ha.norm sh.pos y)) (product_le hm (ha.dist y))).trans
      (by norm_num)
  have hd := (abs_le.mp (((w.valid sh).bound _).trans ht)).2
  rw [map_sub] at hd
  norm_num at hd
  linarith only [hh,hd]

end Window
end HHM.Cells
