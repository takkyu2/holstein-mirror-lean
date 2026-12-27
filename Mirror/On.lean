module

public import Mirror.Edge
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Commutants of the complete one-site matrix algebra. We do not
use commutation of odd fermionic operators on separated sites. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

def On (_G : System I E K) (s : Finset I) (B : Sq (States I K)) : Prop :=
  ∀ i ∉ s, Skip i B

variable {G} {s t : Finset I} {A B : Sq (States I K)}

theorem On.tr (ha : G.On s A) : G.On s Aᵀ := fun i hi => (ha i hi).tr
theorem On.weaken (ha : G.On s A) (he : s ⊆ t) : G.On t A :=
  fun i hi => ha i (fun h => hi (he h))
theorem On.plus (ha : G.On s A) (hb : G.On s B) : G.On s (A+B) :=
  fun i hi => (ha i hi).add (hb i hi)
theorem On.minus (ha : G.On s A) (hb : G.On s B) : G.On s (A-B) :=
  fun i hi => (ha i hi).sub (hb i hi)
theorem On.mul (ha : G.On s A) (hb : G.On s B) : G.On s (A*B) :=
  fun i hi => (ha i hi).mul (hb i hi)
theorem On.scale (ha : G.On s A) (r : ℝ) : G.On s (r • A) :=
  fun i hi => (ha i hi).scale r

theorem On.bracket (ha : G.On s A) (hb : G.On t B) : G.On (s ∪ t) (lie A B) := by
  have x := ha.weaken (show s ⊆ s ∪ t from subset_union_left)
  have y := hb.weaken (show t ⊆ s ∪ t from subset_union_right)
  exact (x.mul y).minus (y.mul x)

variable (G) (e : E)


theorem on_P : G.On (G.ends e) (G.P e) := by
  intro i hi
  rw [Net.at_end,not_or] at hi
  exact bed_skip _ _ K hi.1 hi.2

theorem on_T : G.On (G.ends e) (G.T e) := fun _ hi => G.toNet.T_skip K G.r e hi

theorem on_X : G.On (G.ends e) (G.X e) := by
  refine On.mul (On.mul ?_ (G.on_T e)) (G.on_P e)
  intro i hi
  rw [Net.at_end,not_or] at hi
  exact res_skip _ _ K _ hi.1 hi.2

theorem on_S : G.On (G.ends e) (G.S e) := (G.on_X e).minus (G.on_X e).tr
theorem on_O : G.On (G.ends e) (G.O e) :=
  ((G.on_T e).mul (G.on_P e)).plus ((G.on_P e).mul (G.on_T e))
theorem on_Y : G.On (G.ends e) (G.Y e) := (G.on_T e).minus ((G.on_O e).scale _)
theorem on_R : G.On (G.ends e) (G.R e) := (G.on_T e).minus (G.on_O e)


theorem on_W : G.On (G.ends e) (G.W e) :=
  ((G.on_P e).mul (G.on_T e)).mul (G.on_X e)

variable {G e}

theorem passes {x y : I} (hx : Skip x A) (hy : Skip y A) (r : ℝ) :
    Commute (move K r x y) A := by
  apply Commute.sum_left
  intro σ _
  exact (hy.make r σ).symm.mul_left (hx.mark r true σ).symm

theorem On.block (ha : G.On s B) (he : e ∉ G.touch s) :
    Commute (G.T e) B ∧ Commute (G.P e) B ∧ Commute (G.A e) B := by
  rw [Net.in_touch,not_or] at he
  have hl := ha _ he.1
  have hr := ha _ he.2
  exact ⟨((passes hl hr _).add_left (passes hr hl _)).smul_left _,
    hl.vacuum.symm.mul_left hr.vacuum.symm, (hl.site _).symm.add_left (hr.site _).symm⟩

theorem levels {x : I} (hx : Skip x A) (n : Ph K) : Commute (N x n) A := by
  rw [N_eq]
  exact Commute.sum_left _ _ _ fun i _ => (hx i i _).symm

theorem On.mixer (ha : G.On s B) (he : e ∉ G.touch s) :
    Commute (G.X e) B := by
  obtain ⟨ht,hp,_⟩ := ha.block he
  rw [Net.in_touch,not_or] at he
  apply Commute.mul_left _ hp
  apply Commute.mul_left _ ht
  exact Commute.sum_left _ _ _ fun _ _ => Commute.sum_left _ _ _ fun _ _ =>
    ((levels (ha _ he.1) _).mul_left (levels (ha _ he.2) _)).smul_left _

theorem On.commute (ha : G.On s B) (he : e ∉ G.touch s) :
    Commute (G.S e) B := by
  have ht := congrArg Matrix.transpose (ha.tr.mixer he).eq
  rw [transpose_mul,transpose_mul,transpose_transpose] at ht
  exact (ha.mixer he).sub_left (show Commute _ _ from ht.symm)

theorem On.local_sum (ha : G.On s B) :
    lie G.rotation B = ∑ e ∈ G.touch s, lie (G.S e) B := by
  rw [rotation,lie_first]
  exact (sum_subset (subset_univ _) fun i _ h => lie_eq_zero (ha.commute h)).symm

end HHM.System
