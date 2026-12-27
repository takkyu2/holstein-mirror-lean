module

public import Mirror.CutTrace
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A uniform bound on the characteristic function at an explicit
angle, together with a doubling inequality at every angle. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Surface Plaquette.Surface.Phase
open scoped Kronecker
namespace HHM.Wind
set_option synthInstance.maxSize 8192

open Plaquette.Mirror Plaquette.Lattice.Time Test Cells
open Flow (length length_pos)
open Filter Topology
set_option maxHeartbeats 700000
variable {d m K : ℕ} {ω r t γ ξ β : ℝ}

structure Witness (Z : ℝ → ℝ) (u : ℝ) : Prop where
  loss : 10^(-24:ℤ)*Z 0 ≤ 2*(Z 0-Z (angle u))
  peak : ∀ x, 0 ≤ Z 0 - Z x
  double : ∀ x, Z 0 - Z (2*x) ≤ 4*(Z 0-Z x)

theorem witness (sh : Shape 3 d m γ ξ) (row : Cells.Row 3 m γ (ratio ω r))
    (hd : 2 ≤ d) (he : Even d) (hx : 0 ≤ ξ) (hx' : ξ ≤ 10^(-16:ℤ)) (hr : r^2*ω = 1)
    (hk : Atom.Accurate K ω r) (h : Window K ω r t β (transfer ω r) (ratio ω r))
    (hl : β ≤ length d) (a : Fin 3) (b : Cycle d) :
    Witness (cutZ a b m K ω r t γ ξ β) (Slab.level m d β (rate ω r t)) := by
  have hc (x : ℝ) := (kernel a b m K ω r t γ ξ β h.pos.le).cost x
  simp only [defect,physical a b m K ω r t γ ξ β he h.hg.le hx] at hc
  refine ⟨?_,fun x => (hc x).1,fun x => (hc x).2⟩
  rw [cut_origin]
  have hw : 0 ≤ ω := by linarith only [h.hw]
  have ht := rate_max h.hw r (t:=t) (by rw [abs_of_pos h.hg]; exact h.hi)
  obtain ⟨P,δ,hs⟩ := mesh_exists hw hr h.hr.lo
  have hp : 0 < rate ω r t := mul_pos (transfer_pos hw _) (sq_pos_of_pos h.hg)
  obtain ⟨N,hN⟩ := Slab.clock_exists hp
    ((mul_le_mul_of_nonneg_right ht span_pos.le).trans (by norm_num [span])) h.low
  have hh := allotted hs hN.fit
  have hm := fourier_limit a b m K ω r t γ ξ (train N P) β δ hh hs.fine.le
    (angle (Slab.level m d β (rate ω r t)))
  rw [physical _ _ _ _ _ _ _ _ _ _ he h.hg.le hx] at hm
  apply ge_of_tendsto (((base_limit a b m K ω r t γ ξ (train N P) β δ
    he h.hg.le hx hh hs.fine.le).sub hm).const_mul 2)
  exact (loss b sh row hd he hx hx' hr hk h hs hN hl a).mono fun _ hk' => hk'.le

theorem Witness.limit {Z : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {u : ℝ}
    (h : ∀ᶠ k in atTop, Witness (Z k) u) (ht : ∀ x, Tendsto (fun k => Z k x) atTop (𝓝 (F x))) :
    Witness F u := by
  have hd x := (ht 0).sub (ht x)
  exact ⟨le_of_tendsto_of_tendsto ((ht 0).const_mul _) ((hd _).const_mul _) (h.mono fun _ h => h.loss),
    fun x => ge_of_tendsto (hd x) (h.mono fun _ h => h.peak x),
    fun x => le_of_tendsto_of_tendsto (hd _) ((hd x).const_mul _) (h.mono fun _ h => h.double x)⟩

end HHM.Wind
