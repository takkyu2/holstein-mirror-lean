module

public import Mirror.Island
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exponential locality by induction on the number of separating edges. Both the time sign and the phonon rank are unrestricted. -/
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

omit [DecidableEq E] in
theorem cut_speed (g t : ℝ) (s : Finset I) (B : Sq (States I K)) :
    ‖comm (tau (G.ham g) t (liftR (island G g s - G.ham g))) (liftR B)‖ ≤
      |g| * ∑ e ∈ G.touch s, ‖comm (tau (G.ham g) t (liftR (G.T e))) (liftR B)‖ := by
  have he : island G g s - G.ham g = (-g) • ∑ e ∈ G.touch s, G.T e := by
    rw [island,neg_smul]; abel
  rw [he,liftR_smul,liftR_sum]
  simp only [tau,comm,Matrix.mul_smul,Matrix.smul_mul,Finset.mul_sum,Finset.sum_mul,
    ← smul_sub,← sum_sub_distrib]
  rw [norm_smul,Real.norm_eq_abs,abs_neg,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg g)
  apply norm_sum_le

theorem lieb (hg : |g| ≤ 10^(-50:ℤ)) (hb : Located u B) (n : ℕ)
    (ha : G.On s A) (hc : s.card ≤ 64) (hd : Distant G u n s) (t : ℝ) :
    ‖comm (tau (G.ham g) t (liftR A)) (liftR B)‖ ≤
      2 * ‖A‖ * ‖B‖ * (1/2)^n * Real.exp |t| := by
  induction n generalizing A s t with
  | zero =>
    refine (comm_bound ..).trans ?_
    rw [tau_norm (G.ham_sym _),pow_zero,mul_one]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (lift_norm _) (by norm_num)) (lift_norm _)
      (norm_nonneg _) (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (abs_nonneg _)))
  | succ n ih =>
    rw [Distant] at hd
    have hv (t : ℝ) :
        ‖comm (tau (G.ham g) t (liftR (island G g s - G.ham g))) (liftR B)‖ ≤
          (‖B‖ * (1/2)^(n+1)) * Real.exp |t| := by
      apply (cut_speed G g t s B).trans
      refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun e he =>
        (ih (G.on_T e) (by rw [Net.ends_card]; decide) (hd.2 e he) t).trans
          (show _ ≤ 2 * 16 * ‖B‖ * (1/2)^n * Real.exp |t| from by
            gcongr
            exact G.T_norm e)) (abs_nonneg g)) ?_
      rw [sum_const,nsmul_eq_mul]
      have hcap : ((G.touch s).card:ℝ) ≤ 16384 := by
        exact_mod_cast (G.touch_cap s).trans (Nat.mul_le_mul_right 256 hc)
      calc
        _ ≤ 10^(-50:ℤ) * (16384 * (2 * 16 * ‖B‖ * (1/2)^n * Real.exp |t|)) := by gcongr
        _ = (10^(-50:ℤ) * 16384 * 32) * (‖B‖ * (1/2)^n * Real.exp |t|) := by ring
        _ ≤ (1/2) * (‖B‖ * (1/2)^n * Real.exp |t|) := by gcongr; norm_num
        _ = _ := by ring
    refine (travel (G.ham_sym _) (island_sym G g s) _ _ t
      (island_comm G ha hb hd.1 g t) hv).trans ?_
    simp only [mul_assoc]
    gcongr
    exact lift_norm A

end HHM.RT
