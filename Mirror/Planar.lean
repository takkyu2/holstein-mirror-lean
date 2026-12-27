module

public import Mirror.Balance
public import Mirror.Recollect
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A planar order budget with an arbitrary fixed spatial resolution. Neither the period nor the inverse temperature has an upper bound. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal
namespace HHM.Cells
open HHM.System
set_option synthInstance.maxSize 8192
variable {n d m K : ℕ} {γ ξ ω r c δ g β : ℝ}

open Walk Test Plaquette.Lattice.Time
variable {N : ℕ}

theorem positive_margin {G D E C M J : ℝ} (row : Row 2 m γ δ)
    (hj : 0 < J) (hj' : J ≤ 10^(-100:ℤ)) (hl : floorG m ≤ G)
    (hd : D ≤ 16.5*G*J) (he : E ≤ 17.7*G*J)
    (hc : 0.4*C ≤ 0.01/J*E + (0.084/m + 0.000001))
    (hh : G-M ≤ C + 131072*D + 10^(-11:ℤ)) : 0.007 ≤ M := by
  have hm := mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 0.01/J)
  rw [show 0.01/J*(17.7*G*J) = 0.177*G by field_simp; ring] at hm
  have hg : 0 ≤ G := le_trans (by unfold floorG; split <;> norm_num) hl
  have ht := mul_le_mul_of_nonneg_right hj' hg
  cases row <;> norm_num [floorG] at hl ht hc hh <;> linarith only [hl,ht,hc,hh,hd,hm]

theorem planar_criterion (sh : Shape 2 d m γ ξ) (row : Row 2 m γ δ)
    (he : Even d) (hx : 0 ≤ ξ) (hw : 1 ≤ ω) (hr : r^2 * ω = 1)
    (hg : 0 < g) (hi : g ≤ 10^(-50:ℤ)) (hk : Atom.Accurate K ω r)
    (hδ : 1/20 ≤ transfer ω r) (hd : 2*N+2 ≤ d) (hb : 20000000 ≤ β)
    (ht : 10^14*((N:ℝ)+1)^2 ≤ β * rate ω r g)
    {A : Board d → Sq (States (Site 2 d m) K)} (ha : Adjusted K site A) :
    let H := ham 2 d m K ω r g γ ξ
    let μ := state H β
    floorG m ≤ moment μ A →
    debit μ H A ≤ 16.5*moment μ A*rate ω r g →
    debit μ H (fun z => mix A (slow d N z)) ≤ 17.7*moment μ A*rate ω r g →
    0.007 ≤ spreadCorr (residue d N) (fun x y => μ (A x * A y)) := by
  intro H μ hl hp hq
  obtain ⟨P,u,hs⟩ := mesh_exists (by linarith : 0 ≤ ω) hr hδ
  have hm : |g| ≤ 10^(-50:ℤ) := by rwa [abs_of_pos hg]
  have hu := recollect (sh.ready hw hr hk hm) hs ha (hermitian ..) hb N
  have hc := avg_mono (mixed_fast sh hs he hw hg hi hx hb ht hd ha)
  rw [avg_mul,avg_add,avg_const,avg_mul,← debit] at hc
  have hj : 0 < rate ω r g := mul_pos (by linarith : 0 < transfer ω r) (by positivity)
  exact positive_margin row hj (rate_max hw r hm) hl hp hq hc hu

theorem plane_order (sh : Shape 2 d m γ ξ) (row : Row 2 m γ (ratio ω r))
    (he : Even d) (hx : 0 ≤ ξ) (hx' : ξ ≤ 10^(-16:ℤ)) (hr : r^2 * ω = 1)
    (hk : Atom.Accurate K ω r) (w : Window K ω r g β (transfer ω r) (ratio ω r))
    (hd : 2*N+2 ≤ d) (hb : 20000000 ≤ β)
    (ht : 10^14*((N:ℝ)+1)^2 ≤ β * rate ω r g) :
    let G := crystal sh K r w.hw
    let A := adjusted G g
    0.007 ≤ spreadCorr (residue d N) (fun x y => G.avg g β (A x * A y)) := by
  intro G A
  have ha := adjusted_ok G sh.pos sh.cap w.hg.le w.hi
  have hh := w.moments sh row hx hx'
  have ho := w.planar sh row hx hx' hd
  have hu := planar_criterion sh row he hx w.hw hr w.hg w.hi hk w.hr.lo hd hb ht ha
  have hf : G.ham g = ham 2 d m K ω r g γ ξ := crystal_ham sh K r g w.hw
  rw [← hf] at hu
  exact hu ho.1 hh.2 ho.2

end HHM.Cells
