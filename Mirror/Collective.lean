module

public import Mirror.Density
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A spatial average of the raw transverse component commutes
with the entire on-site energy. Its double commutator costs inverse volume. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

open Time
theorem east_edge (e : E) (s : Finset I) :
    ‖double (G.T e) (G.pole s)‖ ≤ 64 := by
  rw [double,((G.on_T e).inner_pole s).pole_local,(G.on_T e).local_pole]
  exact (bracket_norm (G.shade_norm s e) (bracket_norm (G.T_norm e)
    (G.shade_norm s e))).trans (by norm_num)

theorem raw_double (t : ℝ) :
    ‖double (G.ham t) (G.pole univ)‖ ≤ |t| * (Fintype.card I * 8192 : ℝ) := by
  have he : lie (G.ham t) (G.pole univ) = t • ∑ e, lie (G.T e) (G.pole univ) := by
    rw [ham,show ∀ A B C : Sq (States I K), lie (A+B) C = lie A C + lie B C from by
      intros; rw [lie,lie,lie,Matrix.add_mul,Matrix.mul_add]; abel,
      lie_eq_zero (G.initial_pole _),zero_add,lie_scale,hopping,lie_first]
  rw [double,he,lie_smul,lie_last,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((sum_norm fun e => G.east_edge e univ).trans
    (by linarith only [G.edge_count])) (abs_nonneg t)

theorem collective [Nonempty I] (t : ℝ) :
    ‖double (G.ham t) (HHM.avg G.east)‖ ≤ |t| * 8192 / (Fintype.card I:ℝ) := by
  let a := (Fintype.card I:ℝ)⁻¹
  change ‖double _ (a • G.pole univ)‖ ≤ _
  rw [double,lie_scale,lie_smul,lie_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos
    (by unfold a; positivity : 0 < a)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (G.raw_double t)
    (by unfold a; positivity)) (by unfold a; positivity)).trans_eq ?_
  unfold a; field_simp

end HHM.System
