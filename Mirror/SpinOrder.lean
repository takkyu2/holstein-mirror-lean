module

public import Mirror.Budget3D
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Cubic ordering of the original equal-time low-energy spin,
uniform in the volume and eventually uniform in the oscillator cutoff. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal
namespace HHM.Cells
open HHM.System
set_option synthInstance.maxSize 8192
variable {n d m K : ℕ} {γ ξ ω r c δ g β : ℝ}

theorem avg_norm {X α : Type} [Fintype X] [Nonempty X] [Fintype α] [DecidableEq α]
    {A : X → Sq α} {u : ℝ} (h : ∀ x, ‖A x‖ ≤ u) : ‖HHM.avg A‖ ≤ u := by
  rw [HHM.avg,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left (sum_norm h) (by positivity)).trans_eq
    (inv_mul_cancel_left₀ (by positivity) _)

theorem raw_order {A : Grid 3 d → Sq (States (Site 3 d m) K)}
    {μ : Sq (States (Site 3 d m) K) →ₗ[ℝ] ℝ} (h : Law μ) (hm : 0 < m)
    (ha : Test.Adjusted K Test.site A)
    (he : 0.004 ≤ μ (HHM.avg A * HHM.avg A)) :
    0.0039 ≤ μ (HHM.avg (raw m K) * HHM.avg (raw m K)) := by
  have hd : ‖HHM.avg A - HHM.avg (raw m K)‖ ≤ 10^(-14:ℤ) := by
    rw [← avg_sub]
    exact avg_norm ha.dist
  have hh := (abs_le.mp (square_diff h (avg_norm (ha.norm hm)) (avg_norm
    (fun x => (Test.probe_norm hm K Test.site x).trans (by norm_num))) hd)).2
  unfold raw
  norm_num [raw] at hh ⊢
  linarith only [hh,he]

theorem spin_order (sh : Shape 3 d m γ ξ)
    (row : Row 3 m γ (ratio ω r)) (hd : 2 ≤ d) (he : Even d) (hx : 0 ≤ ξ)
    (hx' : ξ ≤ 10^(-16:ℤ)) (hr : r^2 * ω = 1)
    (hk : Atom.Accurate K ω r) (w : Window K ω r g β (transfer ω r) (ratio ω r)) :
    let μ := Time.state (ham 3 d m K ω r g γ ξ) β
    0.0039 ≤ μ (HHM.avg (raw m K) * HHM.avg (raw m K)) := by
  intro μ
  let G := crystal sh K r w.hw
  have ha := adjusted_ok G sh.pos sh.cap w.hg.le w.hi
  have hh := w.moments sh row hx hx'
  have hf : G.ham g = ham 3 d m K ω r g γ ξ := crystal_ham sh K r g w.hw
  apply raw_order (Time.law (hermitian ..) β) sh.pos ha
  apply Test.cubic_criterion sh hd he row.params.2.2.2.1 hx w.hw hr w.hg w.hi hk ha w.hr.lo w.low
  · rw [← hf]
    exact hh.1
  rw [← hf]
  exact hh.2

end HHM.Cells
