module

public import Mirror.Through
public import Mirror.Damping
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Inserting the full intermediate sum before cutting the external matrix indices. A short positive heat collar makes the error summable in the two external indices. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y z : I}

open Real Filter Topology

def dusk (ω t : ℝ) (j : ℕ) := exp (-t*(ω*j))
def drift (K : ℕ) (r ω ρ a c : ℝ) (j k : ℕ) :=
  dusk ω (ρ-a) j * through K r ω (a+c) j k * dusk ω (ρ-c) k -
    dusk ω ρ j * undress r j k * dusk ω ρ k

def rim (K : ℕ) (ω r ρ : ℝ) :=
  damp K ω 0 ρ * (bareShift K r)ᵀ * damp K ω 0 ρ

theorem drift_eq (K : ℕ) (r ω ρ a c : ℝ) (j k : Ph K) :
    (bridge K ω r (ρ-a) (a+c) (ρ-c) - rim K ω r ρ) j k = drift K r ω ρ a c j k := by
  simp only [bridge,rim,damp,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,
    Matrix.transpose_apply,bareShift,Matrix.of_apply,drift,dusk,add_zero]
  congr 3
  rw [Matrix.mul_apply,through]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_diagonal,displacement,Matrix.of_apply,shift_swap r i.val j.val]
  ring

variable {ω ρ a c : ℝ}

theorem dusk_le (hw : 0 ≤ ω) (ha : ρ/2 ≤ a) (j : ℕ) :
    dusk ω a j ≤ exp (-(ρ/2)*ω)^j := by
  rw [dusk,← Real.exp_nat_mul,exp_le_exp]
  convert mul_le_mul_of_nonneg_right (neg_le_neg ha) (by positivity : (0:ℝ) ≤ ω*j) using 1
  ring

def dome (ω ρ : ℝ) (i : ℕ × ℕ) :=
  4 * (exp (-(ρ/2)*ω)^i.1 * exp (-(ρ/2)*ω)^i.2)

theorem drift_le (K : ℕ) (r : ℝ) (hw : 0 ≤ ω) (ha : 0 ≤ a) (ha' : a ≤ ρ/2)
    (hc : 0 ≤ c) (hc' : c ≤ ρ/2) (j k : ℕ) :
    |drift K r ω ρ a c j k| ≤ dome ω ρ (j,k) := by
  have h (l u z : ℝ) (hl : ρ/2 ≤ l) (hu : ρ/2 ≤ u) (hz : |z| ≤ 2) :
      |dusk ω l j * z * dusk ω u k| ≤
        exp (-(ρ/2)*ω)^j * 2 * exp (-(ρ/2)*ω)^k := by
    rw [abs_mul,abs_mul,abs_of_pos (show 0 < dusk ω l j from exp_pos _),
      abs_of_pos (show 0 < dusk ω u k from exp_pos _)]
    exact mul_le_mul
      (mul_le_mul (dusk_le hw hl j) hz (abs_nonneg _) (by positivity)) (dusk_le hw hu k)
        (exp_pos _).le (by positivity)
  exact (abs_sub _ _).trans ((add_le_add
    (h _ _ _ (by linarith) (by linarith) (through_cap hw (add_nonneg ha hc) K r j k))
    (h ρ ρ _ (by linarith) (by linarith) (undress_cap r j k))).trans
      (le_of_eq (by unfold dome; dsimp; ring)))

theorem dome_sum (hw : 0 < ω) (hp : 0 < ρ) : Summable (dome ω ρ) := by
  have h := summable_geometric_of_norm_lt_one (x := exp (-(ρ/2)*ω))
    (by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_lt_one_iff]
        exact mul_neg_of_neg_of_pos (neg_neg_of_pos (half_pos hp)) hw)
  exact (h.mul_of_nonneg h (fun _ => by exact pow_nonneg (exp_pos _).le _)
      (fun _ => by exact pow_nonneg (exp_pos _).le _)).mul_left 4

theorem drift_limit {α : Type} {f : Filter α} {k : α → ℕ} {b d : α → ℝ}
    (hw : 0 ≤ ω) (hk : Tendsto k f atTop) (hb : Tendsto b f (𝓝 0)) (hd : Tendsto d f (𝓝 0))
    (hn : ∀ x, 0 ≤ b x + d x) (r ρ : ℝ) (j l : ℕ) :
    Tendsto (fun x => |drift (k x) r ω ρ (b x) (d x) j l|) f (𝓝 0) := by
  have hl := through_limit hw hk (show Tendsto (fun x => b x + d x) f (𝓝 0) by
    simpa only [zero_add] using hb.add hd) hn r j l
  have hh {w : α → ℝ} (he : Tendsto w f (𝓝 0)) (i : ℕ) :
      Tendsto (fun x => dusk ω (ρ-w x) i) f (𝓝 (dusk ω ρ i)) := by
    simpa only [sub_zero,dusk] using (((he.const_sub ρ).neg.mul_const (ω*i)).rexp)
  simpa only [drift,sub_self,abs_zero] using
    ((((hh hb j).mul hl).mul (hh hd l)).sub_const (dusk ω ρ j * undress r j l * dusk ω ρ l)).abs

end HHM.Atom
