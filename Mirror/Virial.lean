module

public import Mirror.Mixed
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Cutoff-uniform expansion for two local observables. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

theorem price_sum {g a b c d z : ℝ} (hg : 0 ≤ g) (hi : g ≤ 10^(-50:ℤ))
    (ha : |a| ≤ 6400000*(200000*g)^2) (hb : |b| ≤ 60000000000000*(200000*g))
    (hc : |c+z| ≤ 10000000000000*(200000*g)) (hd : |d| ≤ 700000000000000000) :
    |g*a - g^2*(b+c) + g^3*d - g^2*z| ≤ 10^(-28:ℤ)*g^2 := by
  have He : |g*a - g^2*(b+c) + g^3*d - g^2*z| ≤
      g*|a| + g^2*(|b|+|c+z|) + g^3*|d| := by
    rw [show g*a - g^2*(b+c) + g^3*d - g^2*z = g*a - g^2*(b+(c+z)) + g^3*d by ring]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
    · rw [abs_mul,abs_mul (g^2),abs_of_nonneg hg,abs_of_nonneg (sq_nonneg g)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _))
    · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ g^3)]
  refine He.trans ?_
  norm_num at hi ⊢
  linarith only [mul_le_mul_of_nonneg_left ha hg,
    mul_le_mul_of_nonneg_left (add_le_add hb hc) (sq_nonneg g),
    mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ g^3),
    mul_le_mul_of_nonneg_left hi (sq_nonneg g),sq_nonneg g]


variable [DecidableEq E]
variable {s : Finset I} {μ : Sq (States I K) →ₗ[ℝ] ℝ} {g : ℝ}

theorem mixed_virial {t : Finset I} (h : Law μ) (hg : 0 ≤ g) (hi : g ≤ 10^(-50:ℤ))
    (hc : G.Cold μ (200000*g)) (hs : s.card ≤ 64) (ht : t.card ≤ 64) :
    |μ (lie (G.probe t g) (lie (G.ham g) (G.probe s g))) - g^2 * ∑ e, μ (G.coCost s t e)| ≤ 10^(-28:ℤ)*g^2 := by
  simp only [G.probe_law,map_add,map_sub,map_smul,smul_eq_mul]
  exact price_sum hg hi (G.first_part (t := t) h hc hs) (G.mixed_part h (by positivity) hc hs ht)
    (G.matching_sum h (by positivity) hc ht hs) ((h.bound _).trans (G.cubic_cost hs ht))

theorem virial (h : Law μ) (hg : 0 ≤ g) (hi : g ≤ 10^(-50:ℤ))
    (hc : G.Cold μ (200000*g)) (hs : s.card ≤ 64) :
    |μ (double (G.ham g) (G.probe s g)) - g^2 * ∑ e, μ (G.cost s e)| ≤ 10^(-28:ℤ)*g^2 :=
  G.mixed_virial h hg hi hc hs hs

end HHM.System
