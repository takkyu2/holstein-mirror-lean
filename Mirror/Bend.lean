module

public import Mirror.Pole
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Local correction and an exact cubic expansion of the double commutator. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

def pushEdge (s : Finset I) (e : E) := lie (G.S e) (G.pole s)
def bend (s : Finset I) := lie G.rotation (G.pole s)
def probe (s : Finset I) (g : ℝ) := G.pole s - g • G.bend s

theorem bend_sym (s : Finset I) : (G.bend s)ᵀ = G.bend s := by
  rw [bend,lie_tr,G.rotation_skew,lie_neg,G.pole_tr,neg_neg]

theorem probe_sym (s : Finset I) (g : ℝ) : (G.probe s g)ᵀ = G.probe s g := by
  rw [probe,transpose_sub,transpose_smul,G.bend_sym,G.pole_tr]

theorem on_push (s : Finset I) (e : E) : G.On (G.ends e) (G.pushEdge s e) :=
  (G.on_S e).inner_pole s

theorem push_norm (s : Finset I) (e : E) : ‖G.pushEdge s e‖ ≤ 250 := by
  rw [pushEdge,(G.on_S e).local_pole]
  exact (bracket_norm (G.S_norm e) (G.shade_norm s e)).trans (by norm_num)

theorem bend_sum (s : Finset I) : G.bend s = ∑ e ∈ G.touch s, G.pushEdge s e :=
  (G.on_pole s).local_sum

theorem R_sum (s : Finset I) :
    lie G.remainder (G.pole s) = ∑ e ∈ G.touch s, lie (G.R e) (G.pole s) := by
  rw [remainder,lie_first]
  apply Eq.symm
  apply sum_subset (subset_univ _)
  intro e _ h
  obtain ⟨ht,hp,_⟩ := (G.on_pole s).block h
  exact lie_eq_zero (ht.sub_left ((ht.mul_left hp).add_left (hp.mul_left ht)))

theorem push_sum (s : Finset I) (e : E) :
    lie G.hopping (G.pushEdge s e) =
      ∑ f ∈ G.touch (G.ends e), lie (G.T f) (G.pushEdge s e) := by
  rw [hopping,lie_first]
  exact (sum_subset (subset_univ _) fun f _ h =>
    lie_eq_zero ((G.on_push s e).block h).1).symm

omit [Fintype I] in
theorem touch_two [DecidableEq E] (e : E) : ((G.touch (G.ends e)).card:ℝ) ≤ 512 := by
  have ht := G.touch_cap (G.ends e)
  rw [G.ends_card] at ht
  exact_mod_cast ht

omit [Fintype I] in
theorem edge_cap [DecidableEq E] {s : Finset I} (hs : s.card ≤ 64) :
    ((G.touch s).card:ℝ) ≤ 16384 := by
  have ht := G.touch_cap s
  exact_mod_cast (show (G.touch s).card ≤ 16384 by omega)

theorem probe_law (s t : Finset I) (g : ℝ) :
    lie (G.probe t g) (lie (G.ham g) (G.probe s g)) =
      g • lie (G.pole t) (lie G.remainder (G.pole s)) -
      g^2 • (lie (G.bend t) (lie G.remainder (G.pole s)) +
        lie (G.pole t) (lie G.hopping (G.bend s))) +
      g^3 • lie (G.bend t) (lie G.hopping (G.bend s)) := by
  have he : lie G.initial (G.bend s) = lie (G.hopping-G.remainder) (G.pole s) := by
    rw [G.rem_eq]
    exact first_correct (G.initial_pole s) G.cancel
  exact double_change (G.initial_pole s) he g

variable [DecidableEq E] {s : Finset I} (hs : s.card ≤ 64)
include hs

theorem bend_cost : ‖G.bend s‖ ≤ 4480000 := by
  rw [G.bend_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun e _ => G.push_norm s e).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  linarith only [G.edge_cap hs]

theorem probe_difference {g : ℝ} (hg : 0 ≤ g) :
    ‖G.probe s g - G.pole s‖ ≤ 4480000*g := by
  rw [probe,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hg,
    mul_comm g]
  exact mul_le_mul_of_nonneg_right (G.bend_cost hs) hg

omit hs in
theorem push_cost (s : Finset I) (e : E) : ‖lie G.hopping (G.pushEdge s e)‖ ≤ 4480000 := by
  rw [G.push_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun f _ =>
    bracket_norm (G.T_norm f) (G.push_norm s e)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  linarith only [G.touch_two e]

theorem cubic_cost {t : Finset I} (ht : t.card ≤ 64) :
    ‖lie (G.bend t) (lie G.hopping (G.bend s))‖ ≤ 700000000000000000 := by
  have he : ‖lie G.hopping (G.bend s)‖ ≤ 74000000000 := by
    rw [G.bend_sum,lie_last]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun e _ => G.push_cost s e).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    linarith only [G.edge_cap hs]
  exact (bracket_norm (G.bend_cost ht) he).trans (by norm_num)

end HHM.System
