module

public import Mirror.LocalRT
public import Mirror.PointOrder
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Choose many distinct cells that correlate with every orbital in a prescribed finite set. The sampling size is fixed before the local limit. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open Plaquette.Crystal HHM.Ground
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

open Atom Cells
variable {q : Params n m} {u : Box} {δ a b : ℝ}

variable {F : Filter Box} {C : Data n m}

def facing (q : Params n m) (u : Box) (S : Finset (Point n)) (M : Op n m u) (c : ℝ) :=
  ∀ z ∈ S, ∀ i : Fin m, q.μ u (axisY (samplePoint u i z) u.k * M) ≤ -c

theorem far_signal (h : Limit q F C) (i j : Fin m) (z : Point n) :
    ∀ᶠ y in cofinite, ∀ᶠ u in F,
      q.μ u (axisY (samplePoint u i z) u.k * axisY (samplePoint u j y) u.k) ≤ -0.011 := by
  obtain ⟨c,hc,ht⟩ := h.order i j
  have hh : Tendsto (fun y => y-z) cofinite cofinite :=
    Function.Injective.tendsto_cofinite fun _ _ he => sub_left_inj.mp he
  filter_upwards [eventually_cofinite_ne z,
    (ht.comp hh).eventually (lt_mem_nhds (by linarith only [hc] : 0.0028 < c))] with y hy hy'
  change 0.0028 < C i j (y-z) at hy'
  filter_upwards [h.fits,h.distinct hy,(h.corr i j (y-z)).eventually
    (lt_mem_nhds (by linarith only [hy'] : 0.00279 < C i j (y-z)))] with u hu hn he
  have hd := (abs_le.mp (hu.win.off_est hu.shape q.small i j hn.symm)).2
  have hz : red u.d z + red u.d (y-z) = red u.d y := by rw [map_sub]; abel
  rw [← hz,obs_step, hz, (hu.win.valid hu.shape).same, hu.rate_eq] at hd
  change 0.00279 < q.atBox u i j (y-z) at he
  rw [Params.atBox,map_sub] at he
  unfold samplePoint
  norm_num at hd
  linarith only [hd,he]

theorem remote (h : Limit q F C) (S : Finset (Point n)) (N : ℕ) :
    ∀ᶠ u in F, ∃ p : Fin (N+1) → Site n u.d m,
      Function.Injective (fun i => (p i).1) ∧ facing q u S (gather u.k p) 0.011 := by
  have : Nonempty (Fin n) := ⟨⟨0,q.dim⟩⟩
  let j : Fin m := ⟨0,(q.shape (by decide : 0 < 2)).pos⟩
  have ht : ∀ᶠ y in cofinite, ∀ᶠ u in F, facing q u S
      (axisY (samplePoint u j y) u.k) 0.011 := by
    have hh : ∀ᶠ y in cofinite, ∀ z ∈ S, ∀ i,
        ∀ᶠ u in F, q.μ u (axisY (samplePoint u i z) u.k * axisY (samplePoint u j y) u.k)
          ≤ -0.011 :=
      (eventually_all_finset _).mpr fun z _ => eventually_all.mpr fun i => far_signal h i j z
    filter_upwards [hh] with y hy
    exact (eventually_all_finset _).mpr fun z hz => eventually_all.mpr fun i => hy z hz i
  obtain ⟨p,hp,_,_,hp'⟩ := Ground.extract ⟨0,q.dim⟩ N ht.frequently
  filter_upwards [h.injective hp,eventually_all.mpr hp'] with u hu hr
  refine ⟨samplePoint u j ∘ p,hu,?_⟩
  intro z hz i
  rw [gather,← avg_left,← avg_map]
  exact avg_le fun k => hr k z hz i

end HHM.RT
