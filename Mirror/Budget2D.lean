module

public import Mirror.RowSum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The averaged energy-weighted moment for planar smearing. This estimate is uniform in the polynomial order. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal
namespace HHM.Cells
open HHM.System
set_option synthInstance.maxSize 8192
variable {n d m K : ℕ} {γ ξ ω r c δ g β : ℝ}

open Walk
variable {N : ℕ}

def floorG (m : ℕ) : ℝ := if m=4 then 0.108 else 0.09

theorem plane_budget {S V M T X D R : ℝ}
    (hs : 0 < S) (hv : V ≤ S) (hc : 1/20 ≤ c)
    (hx : xMin m * S ≤ X) (ha : 4*S*T = X) (hm : T ≤ M + err)
    (hr : R ≤ 4.4*X + 2*err*S)
    (hd : S*D ≤ g^2 * (c*R) + V * (err*g^2)) :
    floorG m ≤ M ∧ D ≤ 17.7 * M * (c*g^2) := by
  have hl : floorG m ≤ M := by
    have ht : xMin m / 4 ≤ T :=
      le_of_mul_le_mul_left (by linarith only [ha,hx]) hs
    have hi : floorG m + err ≤ xMin m / 4 := by
      unfold floorG xMin
      split_ifs <;> subst_vars <;> norm_num [err] at *
    linarith only [ht,hm,hi]
  refine ⟨hl,?_⟩
  have hM : 0.09 ≤ M := le_trans (by unfold floorG; split <;> norm_num) hl
  have hb : R ≤ (17.7 * M - 0.001) * S := by
    have h₁ := mul_le_mul_of_nonneg_right hM hs.le
    have h₂ := mul_le_mul_of_nonneg_right hm hs.le
    norm_num [err] at h₂ hr
    linarith only [ha,hr,h₁,h₂,hs]
  have hp : c*R + V * err ≤ 17.7 * M * c * S := by
    norm_num [err]
    linarith only [hv,hs,mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ c),
      mul_le_mul_of_nonneg_right hc hs.le]
  exact le_of_mul_le_mul_left (by
    linarith only [hd,mul_le_mul_of_nonneg_left hp (sq_nonneg g)]) hs

theorem Window.planar (w : Window K ω r g β c δ) (sh : Shape 2 d m γ ξ)
    (row : Row 2 m γ δ) (hx : 0 ≤ ξ) (hx' : ξ ≤ 10^(-16:ℤ)) (hd : 2*N+2 ≤ d) :
    let G := crystal sh K r w.hw
    let μ := G.avg g β
    let A := adjusted G g
    floorG m ≤ moment μ A ∧
      debit μ (G.ham g) (fun z => mix A (slow d N z)) ≤ 17.7 * moment μ A * (c*g^2) := by
  intro G μ A
  have hv : vol 2 d ≤ size 2 d m :=
    le_mul_of_one_le_right (vol_pos ..).le (one_le_pow₀ (by exact_mod_cast sh.pos))
  have ha := adjusted_ok G sh.pos sh.cap w.hg.le w.hi
  exact plane_budget (size_pos 2 d sh.pos) hv w.hr.lo
    (cell_lower sh row (w.valid sh) hx hx' w.hr.lower (w.energy sh)) (raw_moment μ sh.pos)
    (moment_diff sh.pos (w.valid sh).toLaw ha)
    (price_cap sh row (w.valid sh) hx hx' w.hr.lower hd)
    ((debit_slow G g β N sh.pos).le.trans (w.all_rows sh hd))

end HHM.Cells
