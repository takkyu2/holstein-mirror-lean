module

public import Mirror.ColumnError
public import Mirror.Signal
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Pointwise compactness on the countable ambient basis and continuity on each fixed finite block. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open scoped Kronecker
open Filter Topology HHM.Full Plaquette.Lattice.Time
namespace HHM.Strand.Cut
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


variable {M : ℕ → Type} {Ω : Type} (T : Tower M Ω)

def projected (v : ∀ l, M l → ℝ) (k l : ℕ) := extend (T.loc l) (v l) ∘ T.loc k

theorem projected_eq (v : ∀ l, M l → ℝ) {k l : ℕ} (h : k ≤ l) :
    projected T v k l = (v l ∘ T.more h) := by
  funext i
  simp only [projected,Function.comp_apply,← T.agree h,extend_at]

variable [∀ k, Fintype (M k)]

theorem select (v : ∀ l, M l → ℝ) (hv : ∀ l, v l ⬝ᵥ v l = 1) :
    ∃ (U : Filter ℕ) (w : Ω → ℝ), U.NeBot ∧ U ≤ atTop ∧
      ∀ k, Tendsto (projected T v k) U (𝓝 (w ∘ T.loc k)) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have ht (x : Ω) : ∃ a, Tendsto (fun l => extend (T.loc l) (v l) x) U (𝓝 a) := by
    apply HHM.Ground.converge_interval (M:=1)
    refine Eventually.of_forall fun l => ?_
    by_cases hx : ∃ i, T.loc l i = x
    · obtain ⟨i,rfl⟩ := hx
      rw [extend_at]
      have hb : v l i * v l i ≤ 1 := (single_le_sum (f:=fun i => v l i * v l i)
        (fun _ _ => mul_self_nonneg _) (mem_univ i)).trans_eq (hv l)
      exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
    rw [extend_out _ _ hx,abs_zero]
    exact zero_le_one
  choose w hw using ht
  exact ⟨U,w,inferInstance,Ultrafilter.of_le _,fun k =>
    tendsto_pi_nhds.mpr fun i => hw (T.loc k i)⟩

theorem sum_one [DecidableEq Ω] (w : Ω → ℝ)
    (hle : ∀ k, (w ∘ T.loc k) ⬝ᵥ (w ∘ T.loc k) ≤ 1)
    (ht : Tendsto (fun k => (w ∘ T.loc k) ⬝ᵥ (w ∘ T.loc k)) atTop (𝓝 1)) :
    HasSum (fun x => w x ^ 2) 1 := by
  have hh (k : ℕ) : ∑ x ∈ univ.map (T.loc k), w x ^ 2 = (w ∘ T.loc k) ⬝ᵥ (w ∘ T.loc k) := by
    rw [sum_map]; simp only [sq,dotProduct,Function.comp_apply]
  have hs : Summable (fun x => w x ^ 2) := by
    apply summable_of_sum_le (fun x => sq_nonneg _) (c:=1)
    intro s
    obtain ⟨k,hk⟩ := (T.allPoints.eventually (eventually_ge_atTop s)).exists
    exact (sum_le_sum_of_subset_of_nonneg hk (fun _ _ _ => sq_nonneg _)).trans
      ((hh k).le.trans (hle k))
  have he := hs.hasSum.comp T.allPoints
  simp only [Function.comp_def,hh] at he
  exact (tendsto_nhds_unique he ht) ▸ hs.hasSum

variable {A : Type} [Fintype A] {f : Filter ℕ} {v : ℕ → A → ℝ} {u : A → ℝ}

theorem mass_limit (hv : Tendsto v f (𝓝 u)) :
    Tendsto (fun l => v l ⬝ᵥ v l) f (𝓝 (u ⬝ᵥ u)) :=
  tendsto_finsetSum univ fun i _ => (tendsto_pi_nhds.mp hv i).mul (tendsto_pi_nhds.mp hv i)

theorem matrix_limit (hv : Tendsto v f (𝓝 u)) (G : Sq A) :
    Tendsto (fun l => G *ᵥ v l) f (𝓝 (G *ᵥ u)) :=
  tendsto_pi_nhds.mpr fun _ => tendsto_finsetSum univ fun i _ =>
    (tendsto_pi_nhds.mp hv i).const_mul _

theorem error_limit (hv : Tendsto v f (𝓝 u)) (G : Sq A) {s : ℕ → ℝ} {y : ℝ}
    (hy : Tendsto s f (𝓝 y)) :
    Tendsto (fun l => discrepancy G (v l) (s l)) f (𝓝 (discrepancy G u y)) :=
  mass_limit ((matrix_limit hv G).sub (hy.smul hv))

end HHM.Strand.Cut
