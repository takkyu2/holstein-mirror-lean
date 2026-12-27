module

public import Mirror.TranslateMean
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Persistence of the cubic signal at arbitrarily distant points in every local limit. We only use finite spatial lists, chosen before the box. -/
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

open Cells Test
variable {q : Params 3 m} {F : Filter Box} {C : Data 3 m}
    {s : Box} {R : Type} [Fintype R] [Nonempty R]

theorem cube_upper (h : q.Fits s) (B : Finset (Point 3))
    (e : R → Point 3) (hi : Function.Injective e)
    (hu : (B.card:ℝ) ≤ 0.0002*Fintype.card R)
    (a b : Fin m)
    (hw : ∀ i j, e j - e i ∉ B →
      red s.d (e j - e i) ≠ 0 ∧ q.atBox s a b (e j - e i) ≤ 0.0032) : False := by
  let A := raw (n:=3) (d:=s.d) m s.k
  have hl : 0.0039 ≤ q.μ s (avg A * avg A) :=
    spin_order h.shape q.row h.hd h.he q.hx.le q.hu q.hr h.hk h.win
  have ha (x : Grid 3 s.d) : (A x)ᵀ = A x := probe_sym ..
  have hn (x : Grid 3 s.d) : ‖A x‖ ≤ 1 := (probe_norm h.shape.pos s.k site x).trans (by norm_num)
  have hb := hl.trans (mix_lower (q.law s) ha (fun i => red s.d (e i)))
  suffices (0.0039:ℝ) ≤ 0.0035 by norm_num at this
  refine hb.trans (avg_le (fun x => avg_le fun i => ?_))
  have hj : Function.Injective (fun j => e j-e i) := fun _ _ he => hi (sub_left_inj.mp he)
  refine sparse_list _ hj B hu ?_ ?_
  · intro j
    exact (le_abs_self _).trans (((q.law s).bound _).trans
      ((product_le (hn _) (hn _)).trans (by norm_num)))
  intro j hji
  obtain ⟨hz,ht⟩ := hw i j hji
  have hh := h.raw a b (x+red s.d (e i)) hz
  rw [map_sub,show x+red s.d (e i)+(red s.d (e j)-red s.d (e i)) =
    x+red s.d (e j) by abel] at hh
  exact hh.trans ((add_le_add_left ht _).trans (by norm_num))

theorem Limit.cube (h : Limit q F C) (a b : Fin m) :
    ∃ᶠ z in cofinite, 0.003 ≤ C a b z := by
  intro ho
  have he := eventually_cofinite.mp ho
  let B := insert 0 he.toFinset
  let N := 5000*B.card+1
  have : NeZero N := ⟨Nat.succ_ne_zero _⟩
  let e (i : Fin N) : Point 3 := fun _ => (i.val:ℤ)
  have hi : Function.Injective e := by
    intro i j hij
    have hh : (i.val:ℤ) = (j.val:ℤ) := congrFun hij 0
    exact Fin.ext (by exact_mod_cast hh)
  have hw : ∀ᶠ s in F, ∀ i j, e j - e i ∉ B →
      red s.d (e j - e i) ≠ 0 ∧ q.atBox s a b (e j - e i) ≤ 0.0032 := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases hz : e j - e i ∈ B
    · exact Eventually.of_forall fun _ h => (h hz).elim
    have hq : ¬ 0.003 ≤ C a b (e j-e i) := by
      by_contra hh
      exact hz (mem_insert_of_mem (he.mem_toFinset.mpr (not_not.mpr hh)))
    have hne : e j-e i ≠ 0 := fun hh => hz (hh.symm ▸ mem_insert_self ..)
    filter_upwards [h.away hne,(h.corr a b (e j-e i)).eventually
      (ge_mem_nhds (by linarith : C a b (e j-e i) < 0.0032))] with s hs hh
    exact fun _ => ⟨hs,hh⟩
  let := h.proper
  obtain ⟨s,hs,hw'⟩ := (h.fits.and hw).exists
  refine cube_upper hs B e hi ?_ a b hw'
  rw [Fintype.card_fin]
  unfold N
  push_cast
  linarith

end HHM.Ground
