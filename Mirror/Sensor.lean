module

public import Mirror.Shelf
public import Mirror.Reach
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact locality, shortness and bounded commutator of the finite-level measuring field. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y z : I}

def sensor (K M : ℕ) (r : ℝ) (x : I) :=
  shelf K M x * bare K r x * shelf K M x

theorem sensor_norm (K M : ℕ) (r : ℝ) (x : I) : ‖sensor K M r x‖ ≤ 1 :=
  (product_le (product_le (short (shelf_proj ..)) (bare_norm ..)) (short (shelf_proj ..))).trans
    (by norm_num)

theorem sensor_sym (K M : ℕ) (r : ℝ) (x : I) : (sensor K M r x)ᵀ = sensor K M r x := by
  rw [sensor,transpose_mul,transpose_mul,bare_sym,(shelf_proj ..).symm.eq,Matrix.mul_assoc]

theorem sensor_off (h : x ≠ y) (K M : ℕ) (r : ℝ) : Skip x (sensor K M r y) :=
  ((shelf_off h _ _).mul (bare_off h _)).mul (shelf_off h _ _)

theorem Skip.sensor_comm {R : Sq (States I K)} (h : Skip x R) (M : ℕ) (r : ℝ) :
    Commute R (sensor K M r x) :=
  ((h.shelf_comm M).mul_right (h.bare_comm r)).mul_right (h.shelf_comm M)

theorem sensor_error {μ : Sq (States I K) →ₗ[ℝ] ℝ} (h : Law μ) (hne : y ≠ x)
    {ω ε : ℝ} (hw : 1 ≤ ω) (hc : μ (siteHam K ω y) ≤ 1)
    {M : ℕ} (he : 0 < ε) (hm : 4 ≤ ((M:ℝ)+1)*ε^2) (r : ℝ) :
    |μ (bare K r x * bare K r y) - μ (bare K r x * sensor K M r y)| ≤ ε := by
  have hp := h.tail_replace (shelf_proj K M y) (bare K r x * bare K r y)
  rw [← Matrix.mul_assoc,((bare_off hne r).shelf_comm M).symm.eq,
    Matrix.mul_assoc (bare K r x),Matrix.mul_assoc (bare K r x)] at hp
  refine hp.trans ((mul_le_of_le_one_right (by positivity)
    ((product_le (bare_norm ..) (bare_norm ..)).trans (by norm_num))).trans ?_)
  apply le_of_sq_le_sq _ he.le
  rw [mul_pow,Real.sq_sqrt (h.proj_le (shelf_proj K M y).compl).2]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (M:ℝ)+1)
  linarith only [hm,(shelf_cost h y hw M).trans hc]

def priceM (ω t : ℝ) (M : ℕ) := 2 * wage ω M + 2 * (|t| * 4096)

theorem sensor_site {ω : ℝ} (hw : 0 ≤ ω) (K M : ℕ) (r : ℝ) (x : I) :
    ‖lie (siteHam K ω x) (sensor K M r x)‖ ≤ 2 * wage ω M := by
  have he : ‖siteHam K ω x * sensor K M r x‖ ≤ wage ω M := by
    rw [sensor,← Matrix.mul_assoc,← Matrix.mul_assoc]
    exact (product_le (product_le (shelf_speed hw ..) (bare_norm ..))
      (short (shelf_proj ..))).trans_eq (by ring)
  have ht := he
  rw [← norm_tr,transpose_mul,(site_symm ..).eq,sensor_sym] at ht
  exact (minus_cap he ht).trans_eq (two_mul _).symm

end HHM.Atom
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {K : ℕ}
    (G : System I E K)

theorem sensor_speed (hw : 0 ≤ G.ω) (t : ℝ) (M : ℕ) (x : I) :
    ‖lie (G.ham t) (sensor K M G.r x)‖ ≤ priceM G.ω t M := by
  have hi : ‖G.incident t x‖ ≤ |t| * 4096 := G.toNet.slit_norm K G.r t x
  have he : G.ham t = G.rest t x + siteHam K G.ω x + G.incident t x := by
    rw [← G.cut_eq,cut,sub_add_cancel]
  rw [he,lie_both,lie_both,lie_eq_zero ((G.cut_skip t x).sensor_comm M G.r),zero_add]
  refine plus_cap (sensor_site hw ..) ((lie_norm _ _).trans ?_)
  rw [← mul_one (2*(|t| * 4096))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hi (by norm_num)) (sensor_norm ..)
    (norm_nonneg _) (by positivity)

theorem sensor_far (t : ℝ) (M : ℕ) {x y : I} (h : x ∉ G.grow {y}) :
    lie (sensor K M G.r x) (lie (G.ham t) (sensor K M G.r y)) = 0 := by
  have he : G.On {y} (sensor K M G.r y) :=
    fun _ hh => sensor_off (mt mem_singleton.mpr hh) _ _ _
  exact lie_eq_zero (((he.ham t) x h).sensor_comm _ _).symm

end HHM.System
