module

public import Mirror.Amplitude
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Joint removal of the intermediate oscillator cutoff and closure of the two imaginary-time gaps at fixed external oscillator levels. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y z : I}

open Filter Topology Real
def through (K : ℕ) (r ω t : ℝ) (j k : ℕ) :=
  ∑ n : Ph K, shift (-r) j n.val * shift r k n.val *
    exp (-t*(ω*n.val+1/2))

def major (r : ℝ) (j k i : ℕ) :=
  shift (-r) j i * shift (-r) j i + shift r k i * shift r k i

theorem major_sum (r : ℝ) (j k : ℕ) : HasSum (major r j k) 2 := by
  unfold major
  simpa only [ite_true,one_add_one_eq_two] using
    (shift_orth (-r) j j).add (shift_orth r k k)

theorem major_bound (r : ℝ) (j k n : ℕ) :
    |shift (-r) j n * shift r k n| ≤ major r j k n := by
  rw [major,abs_mul]
  nlinarith only [sq_nonneg (|shift (-r) j n| - |shift r k n|),sq_abs (shift (-r) j n),
    sq_abs (shift r k n),abs_nonneg (shift (-r) j n),abs_nonneg (shift r k n)]

theorem undress_cap (r : ℝ) (j k : ℕ) : |undress r j k| ≤ 2 :=
  (abs_le.mpr ⟨by
      have h := hasSum_le (fun n => (abs_le.mp (major_bound r j k n)).1)
        (major_sum r j k).neg (bare_sum r j k)
      exact h, hasSum_le (fun n => (abs_le.mp (major_bound r j k n)).2)
        (bare_sum r j k) (major_sum r j k)⟩)

theorem through_cap {ω t : ℝ} (hw : 0 ≤ ω) (ht : 0 ≤ t) (K : ℕ) (r : ℝ) (j k : ℕ) :
    |through K r ω t j k| ≤ 2 := by
  rw [through,Fin.sum_univ_eq_sum_range (fun n =>
    shift (-r) j n * shift r k n * exp (-t*(ω*n+1/2)))]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ?_).trans
    (sum_le_hasSum _ (fun n _ => (abs_nonneg _).trans (major_bound r j k n)) (major_sum r j k)))
  rw [abs_mul,abs_of_pos (exp_pos _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (by positivity)))).trans
      (major_bound ..)

theorem through_limit {α : Type} {f : Filter α} {k : α → ℕ} {t : α → ℝ} {ω : ℝ}
    (hw : 0 ≤ ω) (hk : Tendsto k f atTop) (ht : Tendsto t f (𝓝 0))
    (hn : ∀ x, 0 ≤ t x) (r : ℝ) (j l : ℕ) :
    Tendsto (fun x => through (k x) r ω (t x) j l) f (𝓝 (undress r j l)) := by
  let a (x : α) (i : ℕ) := if i < k x+1 then
    shift (-r) j i * shift r l i * exp (-(t x)*(ω*i+1/2)) else 0
  have he (x : α) : through (k x) r ω (t x) j l = ∑' i, a x i := by
    rw [tsum_eq_sum (s:=range (k x+1)) (fun i hi => by
      unfold a; exact ite_eq_right (mt mem_range.mpr hi)),
      through,Fin.sum_univ_eq_sum_range (fun i =>
        shift (-r) j i * shift r l i * exp (-(t x)*(ω*i+1/2)))]
    exact sum_congr rfl fun i hi => by unfold a; rw [ite_eq_left (mem_range.mp hi)]
  simp only [he,undress]
  refine tendsto_tsum_of_dominated_convergence (major_sum r j l).summable ?_
    (Eventually.of_forall fun x i => ?_)
  · intro i
    have hh := ((ht.neg.mul_const (ω*i+1/2)).rexp).const_mul (shift (-r) j i * shift r l i)
    simp only [neg_zero,zero_mul,exp_zero,mul_one] at hh
    refine hh.congr' ?_
    filter_upwards [hk.eventually (eventually_ge_atTop i)] with x hx
    unfold a
    rw [ite_eq_left (by omega : i < k x + 1)]
  unfold a
  rw [Real.norm_eq_abs]
  split
  · rw [abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hn x)) (by positivity)))).trans
        (major_bound ..)
  rw [abs_zero]
  exact (abs_nonneg _).trans (major_bound ..)

end HHM.Atom
