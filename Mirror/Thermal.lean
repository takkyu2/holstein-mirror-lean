module

public import Mirror.Stiffness
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Three-dimensional, grand canonical, finite positive temperature.
The constants and the hopping interval are common to every admissible β. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
open scoped Kronecker
namespace HHM.Full
set_option synthInstance.maxSize 8192

open Plaquette.Crystal
open Flow (length)
open Transverse (Flat)
open Test (rate)
open Wind (Witness)
open HHM.System
variable {d m : ℕ} {ω r t γ ξ β : ℝ}
set_option maxHeartbeats 700000

def Stiff (m : ℕ) (ω r γ : ℝ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → Even d → ∀ ξ t β : ℝ,
    0 < ξ → ξ ≤ 10^(-16:ℤ) → 0 < t → t ≤ 10^(-50:ℤ) →
    100 ≤ β * rate ω r t → β ≤ length d → ∀ a : Fin 3,
    10^(-34:ℤ)*m*rate ω r t ≤ helicity a d m ω r t γ ξ β ∧
    ∀ f : Grid 3 d → ℝ, Flat a f → (∑ x, f x ^ 2)*helicity a d m ω r t γ ξ β ≤
      response a m ω r t γ ξ β f

theorem stiffness (row : Cells.Row 3 m γ (ratio ω r)) (hw : 1 ≤ ω)
    (hr : r^2*ω=1) (hc : 1/20 ≤ transfer ω r) (hi : 1 ≤ ratio ω r) :
    Stiff m ω r γ := by
  intro d hd he ξ t β hx hx' ht ht' hb hl a
  have hp : 0 < ω := by linarith
  have hβ := positive_temp hp ht hb
  have sh : Shape 3 d m γ ξ := ⟨le_rfl,by omega,
    lt_of_lt_of_le (by decide : 0 < 3) row.params.2.2.2.1,
    row.params.2.2.2.2.1,row.params.2.1,
    by rw [abs_of_pos hx]; exact hx'.trans (by norm_num)⟩
  apply rigid a sh hp he ht hx.le hβ
  refine Witness.limit ?_ (threaded sh hp r t hβ a)
  filter_upwards [Atom.accurate hp.le r,resolve hp.le hc hi row.params.2.2.1] with K hk hK
  exact Wind.witness sh row hd he hx.le hx' hr hk ⟨hw,hK,ht,ht',hb⟩ hl a 0

def Superconducts (m : ℕ) (ω r γ b : ℝ) : Prop :=
  Condensed m ω r γ b ∧ Stiff m ω r γ

theorem H2 : Superconducts 3 1024 (1/32) (31/10) 0.0038 := by
  obtain ⟨hc,_,hl,hu⟩ := fast_oscillator
  exact ⟨three,stiffness (.three hu.le) (by norm_num) (by norm_num) (by linarith) hl.le⟩

theorem H2_unit : Superconducts 32 1 1 6 0.00003 := by
  have hh := unit_oscillator
  have hl := ratio_gt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) ≠ 0)
  exact ⟨thirty_two,stiffness (.bigCube hh.2.2.2.2.le) le_rfl (by norm_num)
    (by linarith only [hh.2.2.2.1]) hl.le⟩

end HHM.Full
