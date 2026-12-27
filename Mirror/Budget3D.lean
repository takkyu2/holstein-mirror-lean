module

public import Mirror.CellExpansion
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An explicit budget meeting the cubic infrared criterion. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal
namespace HHM.Cells
open HHM.System
set_option synthInstance.maxSize 8192
variable {n d m K : ℕ} {γ ξ ω r c δ g β : ℝ}

theorem min_bounds (m : ℕ) :
    0.09 ≤ Test.gMin m ∧ Test.gMin m + err ≤ xMin m / 4 := by
  unfold Test.gMin xMin
  split_ifs <;> norm_num [err]

theorem control_budget {S V M T X D R : ℝ}
    (hs : 0 < S) (hv : V ≤ S) (hc : 1/20 ≤ c)
    (hx : xMin m * S ≤ X) (ha : 4*S*T = X) (hm : T ≤ M + err)
    (hr : R ≤ 4.08*X + err*S)
    (hd : S*D ≤ g^2 * (c*R) + V * (10^(-20:ℤ)*g^2)) :
    Test.gMin m ≤ M ∧ D ≤ 16.5 * M * (c*g^2) := by
  have hl : Test.gMin m ≤ M := by
    have ht : xMin m / 4 ≤ T :=
      le_of_mul_le_mul_left (by linarith only [ha,hx]) hs
    linarith only [ht,hm,(min_bounds m).2]
  refine ⟨hl,?_⟩
  have hM := (min_bounds m).1.trans hl
  have hb : R ≤ (16.5 * M - 0.001) * S := by
    have h₁ := mul_le_mul_of_nonneg_right hM hs.le
    have h₂ := mul_le_mul_of_nonneg_right hm hs.le
    norm_num [err] at h₂ hr
    linarith only [ha,hr,h₁,h₂,hs]
  have hp : c*R + V * 10^(-20:ℤ) ≤ 16.5 * M * c * S := by
    norm_num
    linarith only [hv,hs,mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ c),
      mul_le_mul_of_nonneg_right hc hs.le]
  norm_num at hd hp
  exact le_of_mul_le_mul_left (by
    linarith only [hd,mul_le_mul_of_nonneg_left hp (sq_nonneg g)]) hs

theorem Window.moments (w : Window K ω r g β c δ) (sh : Shape n d m γ ξ)
    (row : Row n m γ δ) (hx : 0 ≤ ξ) (hx' : ξ ≤ 10^(-16:ℤ)) :
    let G := crystal sh K r w.hw
    let μ := G.avg g β
    let A := adjusted G g
    Test.gMin m ≤ moment μ A ∧ debit μ (G.ham g) A ≤ 16.5 * moment μ A * (c*g^2) := by
  intro G μ A
  have hv : vol n d ≤ size n d m :=
    le_mul_of_one_le_right (vol_pos ..).le (one_le_pow₀ (by exact_mod_cast sh.pos))
  have hd := w.sum_debit sh
  have ha := adjusted_ok G sh.pos sh.cap w.hg.le w.hi
  exact control_budget (size_pos n d sh.pos) hv w.hr.lo
    (cell_lower sh row (w.valid sh) hx hx' w.hr.lower (w.energy sh)) (raw_moment μ sh.pos)
    (moment_diff sh.pos (w.valid sh).toLaw ha)
    (point_bound (w.valid sh) sh row hx hx' w.hr.lower)
    ((scale_debit G g β sh.pos).le.trans hd)

end HHM.Cells
