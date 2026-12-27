module

public import Mirror.Travel
public import Mirror.Dynamic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Cut all edges incident on the source. The isolated evolution commutes with a disjoint target, even if that target is a single fermion. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open HHM.Atom HHM.System
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    {K : ℕ} (G : System I E K) {A B : Sq (States I K)} {s u : Finset I} {g : ℝ}

def Located (u : Finset I) (B : Sq (States I K)) : Prop :=
  ∀ X, (∀ i ∈ u, Skip i X) → Commute X B

def island (g : ℝ) (s : Finset I) := G.ham g - g • ∑ e ∈ G.touch s, G.T e
def core (s : Finset I) := ∑ i ∈ s, siteHam K G.ω i
def sea (g : ℝ) (s : Finset I) :=
  (∑ i ∈ univ \ s, siteHam K G.ω i) + g • ∑ e ∈ univ \ G.touch s, G.T e

omit [DecidableEq E] in
theorem island_sym (g : ℝ) (s : Finset I) : (island G g s).IsSymm := by
  refine (G.ham_sym g).sub (IsSymm.smul ?_ _)
  rw [IsSymm,transpose_sum]
  exact sum_congr rfl fun e _ => (G.T_sym e).eq

theorem island_eq (g : ℝ) (s : Finset I) :
    island G g s = core G s + sea G g s := by
  rw [island,sea,core,System.ham,System.initial,System.hopping,sum_sdiff_eq_sub (subset_univ s),
    sum_sdiff_eq_sub (subset_univ _),smul_sub]
  abel

omit [DecidableEq E] in
theorem core_on (s : Finset I) : G.On s (core G s) := by
  intro i hi
  exact Skip.many (fun j : I => siteHam K G.ω j) s fun j hj =>
    off_site (show i ≠ j from fun e => hi (e.symm ▸ hj)) _

theorem sea_comm (ha : G.On s A) (g : ℝ) : Commute (sea G g s) A := by
  refine Commute.add_left ?_ ((Commute.sum_left _ _ _ ?_).smul_left g)
  · exact Commute.sum_left _ _ _ fun i hi => ((ha i (mem_sdiff.mp hi).2).site _).symm
  intro e he
  exact (ha.block (mem_sdiff.mp he).2).1

theorem island_comm (ha : G.On s A) (hb : Located u B) (hs : Disjoint s u) (g t : ℝ) :
    Commute (tau (island G g s) t (liftR A)) (liftR B) := by
  have hk {X : Sq (States I K)} (hx : G.On s X) : Commute X B :=
    hb X fun i hi => hx _ (fun h => disjoint_left.mp hs h hi)
  rw [island_eq,split_tau (sea_comm G (core_on G s) g).symm (sea_comm G ha g),tau]
  exact ((wave_comm (hk (core_on G s)) t).mul_left (lifted (hk ha))).mul_left
    (wave_comm (hk (core_on G s)) (-t))

def Distant (u : Finset I) : ℕ → Finset I → Prop
  | 0, _ => True
  | n+1, s => Disjoint s u ∧ ∀ e ∈ G.touch s, Distant u n (G.ends e)

end HHM.RT
