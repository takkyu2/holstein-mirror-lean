module

public import Mirror.CellSources
public import Mirror.Cubic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Recover the normalized cell probe in the original Gibbs state, with its
first-order correction and the spatially averaged moment. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal
namespace HHM.Cells
open HHM.System
set_option synthInstance.maxSize 8192
variable {n d m K : ℕ} {γ ξ ω r c δ g β : ℝ}

abbrev Model (n d m K : ℕ) :=
  HHM.System (Site n d m) (Arc n d m) K

variable (G : Model n d m K)
def adjusted (g : ℝ) (x : Grid n d) := (m:ℝ)⁻¹ • G.probe (sites m x) g
def raw (m K : ℕ) (x : Grid n d) := Test.probe K (m:=m) Test.site x

theorem pole_cell (x : Grid n d) : (m:ℝ)⁻¹ • G.pole (sites m x) = raw m K x := by
  rw [pole,sites,sum_map]
  change (m:ℝ)⁻¹ • (∑ a, (1/2:ℝ) • Atom.axisX (x,a) K) = _
  rw [← Finset.smul_sum,smul_smul,raw,Test.probe]
  congr 1
  ring

theorem adjusted_ok (hm : 0 < m) (hu : m ≤ 32) (hg : 0 ≤ g) (hi : g ≤ 10^(-50:ℤ)) :
    Test.Adjusted K Test.site (adjusted G g) where
  sym x := by rw [adjusted,transpose_smul,G.probe_sym]
  dist x := by
    change ‖_ - raw m K x‖ ≤ _
    rw [adjusted,← pole_cell G x,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    have hs : (sites m x).card ≤ 64 := by rw [sites_card]; omega
    refine (mul_le_mul (inv_le_one_of_one_le₀ (by exact_mod_cast hm)) (G.probe_difference hs hg)
      (norm_nonneg _) zero_le_one).trans ?_
    norm_num at hi ⊢
    linarith only [hi]

variable {μ : Sq (States (Site n d m) K) →ₗ[ℝ] ℝ}

theorem raw_moment (μ : Sq (States (Site n d m) K) →ₗ[ℝ] ℝ) (hm : 0 < m) :
    4 * size n d m * moment μ (raw m K) = high (xx μ) := by
  have he (x : Grid n d) : μ (raw m K x * raw m K x) =
      (2*(m:ℝ))⁻¹ * ((2*(m:ℝ))⁻¹ * block (xx μ) x x) := by
    rw [raw,Test.probe,Matrix.smul_mul,Matrix.mul_smul,map_smul,map_smul,smul_eq_mul,
      smul_eq_mul,Finset.sum_mul]
    simp only [Finset.mul_sum,map_sum,block,xx,Test.site]
  rw [moment,HHM.avg,high,smul_eq_mul]
  simp only [he,← Finset.mul_sum,size,vol]
  field_simp
  norm_num

theorem square_diff {α : Type} [Fintype α] [DecidableEq α]
    {ν : Sq α →ₗ[ℝ] ℝ} (h : Law ν) {A B : Sq α} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1)
    {ε : ℝ} (he : ‖A-B‖ ≤ ε) : |ν (A*A)-ν (B*B)| ≤ 2*ε := by
  have hu := plus_cap (product_le he ha) (product_le hb he)
  rw [sub_mul,mul_sub,sub_add_sub_cancel] at hu
  rw [← map_sub]
  exact (h.bound _).trans (hu.trans_eq (by ring))

variable {A : Grid n d → Sq (States (Site n d m) K)}
theorem moment_diff (hm : 0 < m) (h : Law μ) (ha : Test.Adjusted K Test.site A) :
    moment μ (raw m K) ≤ moment μ A + err := by
  have he (x : Grid n d) : μ (raw m K x * raw m K x) - μ (A x * A x) ≤ err := by
    have hh := (abs_le.mp (square_diff h (ha.norm hm x)
      ((Test.probe_norm hm K Test.site x).trans (by norm_num)) (ha.dist x))).1
    unfold raw
    norm_num [err] at hh ⊢
    linarith only [hh]
  have hh := avg_le he
  rw [avg_sub] at hh
  rw [moment,moment]
  linarith

end HHM.Cells
