module

public import Mirror.On
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Local size estimates for the rotation. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

variable (e : E)

theorem S_norm : ‖G.S e‖ ≤ 32 :=
  (minus_cap (G.X_norm e) ((norm_tr _).le.trans (G.X_norm e))).trans (by norm_num)

theorem O_norm : ‖G.O e‖ ≤ 32 := by
  have hp := short (G.P_proj e)
  exact (plus_cap (product_le (G.T_norm e) hp)
    (product_le hp (G.T_norm e))).trans (by norm_num)

theorem Y_norm : ‖G.Y e‖ ≤ 32 := by
  have ho : ‖(1/2:ℝ) • G.O e‖ ≤ 16 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [G.O_norm e]
  exact (minus_cap (G.T_norm e) ho).trans (by norm_num)

theorem R_norm : ‖G.R e‖ ≤ 48 :=
  (minus_cap (G.T_norm e) (G.O_norm e)).trans (by norm_num)

theorem S_comm (B : Sq (States I K)) : ‖lie (G.S e) B‖ ≤ 100 * ‖B‖ := by
  exact (lie_norm _ _).trans (mul_le_mul_of_nonneg_right (by linarith [G.S_norm e]) (norm_nonneg _))

variable {G} [DecidableEq E] {U : Finset I} {B : Sq (States I K)}

theorem On.speed (ha : G.On U B) :
    ‖lie G.rotation B‖ ≤ U.card * 25600 * ‖B‖ := by
  rw [ha.local_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun e _ => G.S_comm e B).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have ht : ((G.touch U).card : ℝ) ≤ U.card * 256 := by exact_mod_cast G.touch_cap U
  linarith only [mul_le_mul_of_nonneg_right ht (norm_nonneg B)]

theorem On.accel (ha : G.On U B) :
    ‖lie G.rotation (lie G.rotation B)‖ ≤
      U.card * (U.card + 2 : ℝ) * 25600^2 * ‖B‖ := by
  rw [ha.local_sum,lie_last]
  refine (norm_sum_le _ _).trans ?_
  have hm (e : E) : ‖lie G.rotation (lie (G.S e) B)‖ ≤
      (U.card + 2:ℝ) * 25600 * (100 * ‖B‖) := by
    have hh := card_union_le (G.ends e) U
    rw [Net.ends_card,add_comm 2] at hh
    apply ((G.on_S e).bracket ha).speed.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by norm_num))
      (G.S_comm e B) (norm_nonneg _) (by positivity)
  refine (sum_le_sum fun e _ => hm e).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have ht : ((G.touch U).card : ℝ) ≤ U.card * 256 := by exact_mod_cast G.touch_cap U
  exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq (by ring)

end HHM.System
