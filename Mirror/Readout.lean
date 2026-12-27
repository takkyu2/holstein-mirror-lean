module

public import Mirror.Sensor
public import Mirror.SpinOrder
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The number of nonzero commutators in a row is at most 513, even when the sampled points are chosen after seeing the local limit. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y z : I}

open Plaquette.Lattice.Time
variable {R : Type} [Fintype R] [Nonempty R]
def readout (K M : ℕ) (r : ℝ) (p : R → I) :=
  avg fun i => sensor K M r (p i)

theorem readout_norm (K M : ℕ) (r : ℝ) (p : R → I) :
    ‖readout K M r p‖ ≤ 1 := Cells.avg_norm fun _ => sensor_norm ..

omit [Nonempty R] in
theorem readout_sym (K M : ℕ) (r : ℝ) (p : R → I) :
    (readout K M r p)ᵀ = readout K M r p := avg_tr fun _ => sensor_sym ..

theorem readout_cor {μ : Sq (States I K) →ₗ[ℝ] ℝ} (h : Law μ) {ω ε : ℝ} (hw : 1 ≤ ω)
    (p : R → I) (hne : ∀ i, p i ≠ x) (hc : ∀ y, μ (siteHam K ω y) ≤ 1)
    {M : ℕ} (he : 0 < ε) (hm : 4 ≤ ((M:ℝ)+1)*ε^2) (r : ℝ) :
    |(avg fun i => μ (bare K r x * bare K r (p i))) -
      μ (bare K r x * readout K M r p)| ≤ ε := by
  rw [readout,← avg_left,← avg_map,← avg_sub,abs_le]
  have hi (i : R) := abs_le.mp (sensor_error h (hne i) hw (hc _) he hm r)
  exact ⟨(avg_const (X:=R) _).symm.le.trans (avg_mono fun i => (hi i).1),
    avg_le fun i => (hi i).2⟩

omit [DecidableEq I] [Nonempty R] in
theorem double_avg (H : Sq I) (B : R → Sq I) (μ : Sq I →ₗ[ℝ] ℝ) :
    μ (double H (avg B)) =
      avg fun j => avg fun i => μ (lie (B i) (lie H (B j))) := by
  simp only [double,lie,avg_sub,avg_map,avg_left,avg_right]

variable {E : Type} [Fintype E] [DecidableEq E] (G : HHM.System I E K)
def rowCap (ω t : ℝ) (M : ℕ) := 513 * (2 * priceM ω t M)

theorem readout_cost {t β : ℝ} (hw : 0 ≤ G.ω) (M : ℕ)
    {p : R → I} (hp : Function.Injective p) :
    G.avg t β (double (G.ham t) (readout K M G.r p)) ≤ rowCap G.ω t M / (Fintype.card R:ℝ) := by
  let B := fun i => sensor K M G.r (p i)
  rw [readout,double_avg]
  refine avg_le fun j => ?_
  let s := univ.filter (fun i => p i ∈ G.grow {p j})
  have hh : s.card ≤ 513 := by
    have hsub : s.image p ⊆ G.grow {p j} := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi).2
    rw [← card_image_of_injective s hp]
    exact (card_le_card hsub).trans ((G.growing_card _).trans (by simp))
  have hq : 0 ≤ priceM G.ω t M := (norm_nonneg _).trans (G.sensor_speed hw t M (p j))
  let v := fun i => G.avg t β (lie (B i) (lie (G.ham t) (B j)))
  have hc (i : R) : v i ≤ 2 * priceM G.ω t M := by
    refine (le_abs_self _).trans (((G.law t β).bound _).trans ((lie_norm _ _).trans ?_))
    simpa only [mul_one] using
      mul_le_mul (mul_le_mul_of_nonneg_left (sensor_norm K M G.r (p i)) (by norm_num : (0:ℝ) ≤ 2))
        (G.sensor_speed hw t M (p j)) (norm_nonneg _) (by norm_num)
  have he : (∑ i, v i) = ∑ i ∈ s, v i := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    have hn : p i ∉ G.grow {p j} := fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    unfold v B
    rw [G.sensor_far _ _ hn,map_zero]
  change avg v ≤ _
  rw [avg,smul_eq_mul,div_eq_inv_mul,he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sum_le_sum fun i _ => hc i).trans ?_
  rw [sum_const,nsmul_eq_mul,rowCap]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)

end HHM.Atom
