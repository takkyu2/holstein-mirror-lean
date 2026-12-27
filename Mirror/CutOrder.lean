module

public import Mirror.Density
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! One cutoff threshold works simultaneously in all cubic boxes
and for all inverse temperatures and hoppings in the stated range. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal
namespace HHM.Cells
open HHM.System
set_option synthInstance.maxSize 8192
variable {n d m K : ℕ} {γ ξ ω r c δ g β : ℝ}

open Filter Atom
def Ordered (m K : ℕ) (ω r γ lower : ℝ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → Even d → ∀ ξ g β : ℝ, 0 < ξ → ξ ≤ 10^(-16:ℤ) →
    0 < g → g ≤ 10^(-50:ℤ) → 100 ≤ β * (transfer ω r * g^2) →
    lower ≤ density d m K ω r g γ ξ β

theorem order_tail (row : Row 3 m γ (ratio ω r)) (hw : 1 ≤ ω) (hr : r^2*ω = 1)
    (hc : 1/20 ≤ transfer ω r) (hl : 1 ≤ ratio ω r) {L : ℝ}
    (hp : L ≤ 0.0039*franck r^2 - 1600000*10^(-50:ℤ)) :
    ∀ᶠ K in atTop, Ordered m K ω r γ L := by
  have hn : 0 ≤ ω := by linarith
  filter_upwards [Atom.accurate hn r,resolve hn hc hl row.params.2.2.1] with K hk hK
  intro d hd he ξ g β hx hx' hg hi hb
  have hs : Shape 3 d m γ ξ :=
    ⟨le_rfl,by omega,lt_of_lt_of_le (by decide : 0 < 3) row.params.2.2.2.1,
      row.params.2.2.2.2.1,row.params.2.1,
      by rw [abs_of_pos hx]; exact hx'.trans (by norm_num)⟩
  have he' := density_cut hs row hd he hx.le hx' hr hk ⟨hw,hK,hg,hi,hb⟩
  exact hp.trans ((sub_le_sub_left (mul_le_mul_of_nonneg_left hi (by norm_num)) _).trans he')

theorem three_cut :
    ∀ᶠ K in atTop, Ordered 3 K 1024 (1/32) (31/10) 0.0038 := by
  obtain ⟨hc,_,hl,hu⟩ := fast_oscillator
  refine order_tail (.three hu.le) (by norm_num) (by norm_num) (by linarith) hl.le ?_
  have hh : 0.998 ≤ franck (1/32) := by
    rw [franck]
    linarith only [Real.add_one_le_exp (-2*(1/32:ℝ)^2)]
  norm_num
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.998) hh 2]

theorem unit_cut :
    ∀ᶠ K in atTop, Ordered 32 K 1 1 6 0.00003 := by
  have hh := unit_oscillator
  have hl := ratio_gt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) ≠ 0)
  refine order_tail (.bigCube hh.2.2.2.2.le) le_rfl (by norm_num)
    (by linarith only [hh.2.2.2.1]) hl.le ?_
  norm_num
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/10)
    (franck_lo (r:=1) (by norm_num)) 2]

end HHM.Cells
