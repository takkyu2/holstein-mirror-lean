module

public import Mirror.Patch
public import Mirror.Planar
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The planar signal survives in any local limit. A fixed finite set of exceptional displacements carries arbitrarily little mass. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Mirror Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open Filter Topology
namespace HHM.Ground
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r g γ ξ β : ℝ}

open Cells Walk Test
variable {q : Params 2 m} {F : Filter Box} {C : Data 2 m}
    {s : Box} {N : ℕ}

theorem plane_upper (h : q.Fits s)
    (hd : 4*N+2 ≤ s.d) (ht : 10^14*((N:ℝ)+1)^2 ≤ s.β * q.J)
    (B : Finset (Point 2)) {ε : ℝ} (he : 0 ≤ ε) (hc : B.card*ε ≤ 0.0002)
    (hn : 1 ≤ (3*(N:ℝ)+1)*ε^2)
    (a b : Fin m) (hw : ∀ z ∈ patch (2*N+1), z ∉ B → q.atBox s a b z ≤ 0.0032)
    (hb : 0 ∈ B) : False := by
  let G := crystal h.shape s.k q.r q.hw
  let A := adjusted G q.t
  let μ := G.avg q.t s.β
  have ha := adjusted_ok G h.shape.pos h.shape.cap q.ht.le q.hi
  have hl : 0.007 ≤ spreadCorr (residue s.d N) (fun x y => μ (A x * A y)) :=
    plane_order h.shape q.row h.he q.hx.le q.hu q.hr h.hk h.win (by omega) h.late ht
  have hu : spreadCorr (residue s.d N) (fun x y => μ (A x * A y)) ≤ 0.0035 := by
    apply avg_le
    intro x
    let S := B.image (fun z => x + red s.d z)
    have hm : (S.card:ℝ) ≤ B.card := by exact_mod_cast (card_image_le (s:=B)
      (f:=fun z => x + red s.d z))
    refine avoid S (fun y => residue_nn x y N) (residue_sum x N)
      (fun y => diffuse x y hd he hn) ((mul_le_mul_of_nonneg_right hm he).trans hc) ?_ ?_
    · intro y
      exact (le_abs_self _).trans (((G.law q.t s.β).bound _).trans
        ((product_le (ha.norm h.shape.pos x) (ha.norm h.shape.pos y)).trans (by norm_num)))
    intro y hy hy'
    obtain ⟨z,hz,rfl⟩ := near x y hy
    have hz' : z ∉ B := fun hh => hy' (mem_image_of_mem _ hh)
    have hg : x ≠ x+red s.d z := fun he => hy' (mem_image.mpr ⟨0,hb,by rw [map_zero,add_zero,← he]⟩)
    have hj := h.win.correct_est h.shape q.row q.hx.le q.hu q.small h.long ha a b hg
    rw [obs_step] at hj
    exact hj.trans ((add_le_add_left (hw z hz hz') _).trans (by norm_num))
  linarith only [hl,hu]

theorem Limit.plane (h : Limit q F C) (a b : Fin m) :
    ∃ᶠ z in cofinite, 0.003 ≤ C a b z := by
  intro ho
  have he := eventually_cofinite.mp ho
  let B := insert 0 he.toFinset
  obtain ⟨N,ε,hε,hc,hn⟩ := degree_for B.card
  have hw : ∀ᶠ s in F, ∀ z ∈ patch (2*N+1), z ∉ B → q.atBox s a b z ≤ 0.0032 := by
    refine (Finset.eventually_all _).mpr ?_
    intro z _
    by_cases hz : z ∈ B
    · exact Eventually.of_forall fun _ h => (h hz).elim
    have hq : ¬ 0.003 ≤ C a b z := by
      by_contra hh
      exact hz (mem_insert_of_mem (he.mem_toFinset.mpr (not_not.mpr hh)))
    exact ((h.corr a b z).eventually (ge_mem_nhds (by linarith :
      C a b z < 0.0032))).mono fun _ hu _ => hu
  let := h.proper
  obtain ⟨s,hs,hd,ht,hy⟩ := (h.fits.and
    ((h.large.eventually (eventually_ge_atTop (4*N+2))).and
      ((h.low.eventually (eventually_ge_atTop (10^14*((N:ℝ)+1)^2))).and hw))).exists
  exact plane_upper hs hd ht B hε hc hn a b hy (mem_insert_self ..)

end HHM.Ground
