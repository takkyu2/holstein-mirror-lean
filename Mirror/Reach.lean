module

public import Mirror.Respond
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An exactly finite support for every row of the corrected double commutator. All cardinality estimates are independent of the box. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

def grow (s : Finset I) := s ∪ (G.touch s).biUnion G.ends
def three (s : Finset I) := G.grow (G.grow (G.grow s))

variable {s t : Finset I} {e : E} {B : Sq (States I K)}
omit [Fintype I] in
theorem growing : s ⊆ G.grow s := subset_union_left

omit [Fintype I] in
theorem grown (he : e ∈ G.touch s) : G.ends e ⊆ G.grow s :=
  fun _ hi => mem_union_right _ (mem_biUnion.mpr ⟨e,he,hi⟩)

variable [DecidableEq E]
omit [Fintype I] in
theorem growing_card (s : Finset I) : (G.grow s).card ≤ s.card * 513 := by
  have hm : ((G.touch s).biUnion G.ends).card ≤ (G.touch s).card * 2 := by
    exact card_biUnion_le.trans (by simp)
  exact (card_union_le ..).trans (by linarith only [hm,G.touch_cap s])

omit [Fintype I] in
theorem three_card (hs : s.card ≤ 32) : (G.three s).card ≤ 5000000000 := by
  rw [three]
  linarith only [hs,G.growing_card s,G.growing_card (G.grow s),G.growing_card (G.grow (G.grow s))]

variable {G}
omit [DecidableEq E]
theorem On.spin (hb : G.On s B) : G.On (G.grow s) (lie G.rotation B) := by
  rw [hb.local_sum]
  intro i hi
  exact Skip.many _ _ fun e he =>
    (((G.on_S e).bracket hb).weaken (union_subset (G.grown he) G.growing)) i hi

theorem On.mobile (hb : G.On s B) : G.On (G.grow s) (lie G.hopping B) := by
  rw [hopping,lie_first,← sum_subset (subset_univ (G.touch s))
    (fun e _ he => lie_eq_zero (hb.block he).1)]
  intro i hi
  exact Skip.many _ _ fun e he =>
    (((G.on_T e).bracket hb).weaken (union_subset (G.grown he) G.growing)) i hi

theorem On.free (hb : G.On s B) : G.On s (lie G.initial B) := by
  rw [initial,lie_first,← sum_subset (subset_univ s)
    (fun i _ hi => lie_eq_zero ((hb i hi).site G.ω).symm)]
  intro i hi
  apply Skip.many
  intro j hj
  have he := off_site (K:=K) (show i ≠ j by rintro rfl; contradiction) G.ω
  exact (he.mul (hb i hi)).sub ((hb i hi).mul he)

theorem On.ham (hb : G.On s B) (g : ℝ) : G.On (G.grow s) (lie (G.ham g) B) := by
  rw [System.ham,lie_both,lie_scale]
  exact (hb.free.weaken G.growing).plus (hb.mobile.scale _)

theorem On.separate (hb : G.On s B) (h : Disjoint t s) : lie (G.pole t) B = 0 := by
  rw [hb.pole_local,disjoint_iff_inter_eq_empty.mp h,pole,sum_empty,zero_lie]

theorem On.separated (hb : G.On s B) (g : ℝ) (h : Disjoint t (G.grow s)) :
    lie (G.probe t g) B = 0 := by
  have hh := hb.separate (h.mono_right G.growing)
  have he := lie_deriv G.rotation (G.pole t) B
  rw [hh,lie_zero,hb.spin.separate h,add_zero] at he
  rw [probe,bend,lie_diff,lie_scale,hh,← he,smul_zero,sub_zero]

variable (G)

theorem on_probe (s : Finset I) (g : ℝ) : G.On (G.grow s) (G.probe s g) :=
  ((G.on_pole s).weaken G.growing).minus ((G.on_pole s).spin.scale _)

theorem probe_apart (g : ℝ) (h : Disjoint t (G.three s)) :
    lie (G.probe t g) (lie (G.ham g) (G.probe s g)) = 0 :=
  ((G.on_probe _ _).ham g).separated _ h

theorem respond_apart (c δ : ℝ) (h : Disjoint t (G.three s)) (e : E) :
    G.response c δ s t e = 0 := by
  by_cases he : e ∈ G.touch s
  · exact ((G.on_ideal c δ e).inner_pole s).separate
      (h.mono_right ((G.grown he).trans (G.growing.trans G.growing)))
  exact G.response_on c δ s t he

end HHM.System
