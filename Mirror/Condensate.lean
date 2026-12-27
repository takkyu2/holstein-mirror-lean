module

public import Mirror.FockTheory
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Bare uniform mode of the full Fock Gibbs state. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
namespace HHM.Full

open Tower Plaquette.Crystal
set_option synthInstance.maxSize 8192
variable {I : Type} [Fintype I] [DecidableEq I]
  {n d m : ℕ} {γ ξ ω r t β : ℝ}


def Condensed (m : ℕ) (ω r γ b : ℝ) : Prop :=
  ∀ d : ℕ, 2 ≤ d → Even d → ∀ ξ t β : ℝ,
    0 < ξ → ξ ≤ 10^(-16:ℤ) → 0 < t → t ≤ 10^(-50:ℤ) →
    100 ≤ β * (transfer ω r * t^2) → b ≤ condensate 3 d m ω r t γ ξ β

theorem positive_temp (hw : 0 < ω) (ht : 0 < t)
    (h : 100 ≤ β * (transfer ω r * t^2)) : 0 < β := by
  have he := transfer_pos hw.le r
  exact pos_of_mul_pos_left (by linarith only [h] : 0 < β * (transfer ω r * t^2))
    (by positivity)

theorem infinite_order (hm : 0 < m) (hm' : m ≤ 32) (hγ : γ ≤ 6) (hw : 0 < ω)
    {b : ℝ} (h : ∀ᶠ K in atTop, Cells.Ordered m K ω r γ b) :
    Condensed m ω r γ b := by
  intro d hd he ξ t β hx hx' ht ht' hb
  have sh : Shape 3 d m γ ξ :=
    ⟨le_rfl,by omega,hm,hm',hγ,by rw [abs_of_pos hx]; exact hx'.trans (by norm_num)⟩
  apply ge_of_tendsto (density_limit sh hw r t (positive_temp hw ht hb))
  filter_upwards [h] with k hk
  exact hk d hd he ξ t β hx hx' ht ht' hb

theorem three : Condensed 3 1024 (1/32) (31/10) 0.0038 :=
  infinite_order (by decide) (by decide) (by norm_num) (by norm_num) Cells.three_cut

theorem thirty_two : Condensed 32 1 1 6 0.00003 :=
  infinite_order (by decide) (by decide) (by norm_num) (by norm_num) Cells.unit_cut

end HHM.Full
