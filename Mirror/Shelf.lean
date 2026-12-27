module

public import Mirror.Bare
public import Mirror.Cold
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A second cutoff applied only to a single measuring device. It is kept fixed when increasing the number of such devices. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y z : I}

def floors (K M : ℕ) := univ.filter fun n : Ph K => n.val ≤ M
def shelf (K M : ℕ) (x : I) := ∑ n ∈ floors K M, N x n

theorem floor_bound (K M : ℕ) : (floors K M).card ≤ M+1 := by
  have h : (floors K M).image Fin.val ⊆ range (M+1) := by
    intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp hn).2)
  simpa only [card_image_of_injective _ Fin.val_injective,card_range] using card_le_card h

theorem shelf_proj (K M : ℕ) (x : I) : Projection (shelf K M x) where
  symm := by simp only [IsSymm,shelf,transpose_sum,N_tr]
  idem := by
    rw [shelf,Finset.sum_mul]
    refine sum_congr rfl fun n hn => ?_
    rw [Finset.mul_sum]
    simp [N_mul,hn]

theorem shelf_off (h : x ≠ y) (K M : ℕ) : Skip x (shelf K M y) :=
  Skip.many _ _ fun n _ => N_off h n

theorem Skip.shelf_comm {R : Sq (States I K)} (h : Skip x R) (M : ℕ) :
    Commute R (shelf K M x) := Commute.sum_right _ _ _ (fun _ _ => N_comm x h _)

theorem shelf_compl (K M : ℕ) (x : I) :
    1 - shelf K M x =
      ∑ i, ∑ n : Ph K, if n.val ≤ M then 0 else u x i i n n := by
  rw [shelf,floors,sum_filter,← N_sum x K,← sum_sub_distrib,sum_comm]
  refine sum_congr rfl fun n _ => ?_
  split <;> simp [*,N_eq]

theorem shelf_cost {μ : Sq (States I K) →ₗ[ℝ] ℝ} (h : Law μ) (x : I) {ω : ℝ} (hw : 1 ≤ ω)
    (M : ℕ) : ((M:ℝ)+1) * μ (1-shelf K M x) ≤ μ (siteHam K ω x) := by
  have he : siteHam K ω x = ∑ i, ∑ n : Ph K, energy ω i n • u x i i n n := by
    conv_lhs => rw [← mul_one (siteHam K ω x),← u_sum x K]
    simp only [Finset.mul_sum,energy_unit]
  rw [he,shelf_compl]
  simp only [map_sum,Finset.mul_sum,map_smul,smul_eq_mul]
  refine sum_le_sum fun i _ => sum_le_sum fun n _ => ?_
  have hn := (h.proj_le (idem x i n)).2
  have hf : 0 ≤ fee i := by unfold fee; split <;> norm_num
  have hg : (n.val:ℝ) ≤ energy ω i n :=
    (le_mul_of_one_le_left (by positivity) hw).trans (le_add_of_nonneg_right hf)
  split
  · rw [map_zero,mul_zero]
    exact mul_nonneg ((Nat.cast_nonneg _).trans hg) hn
  next hh =>
    exact mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast
      (show M+1 ≤ n.val by omega)) hg) hn

def wage (ω : ℝ) (M : ℕ) := ((M:ℝ)+1) * (4 * (ω*M + 1))

theorem shelf_speed {ω : ℝ} (hw : 0 ≤ ω) (K M : ℕ) (x : I) :
    ‖siteHam K ω x * shelf K M x‖ ≤ wage ω M := by
  rw [shelf,Finset.mul_sum]
  have he (n : Ph K) (hn : n ∈ floors K M) : ‖siteHam K ω x * N x n‖ ≤ 4 * (ω*M+1) := by
    have hm : (n.val:ℝ) ≤ M := by exact_mod_cast (mem_filter.mp hn).2
    rw [N_eq,Finset.mul_sum]
    refine (norm_sum_le _ _).trans ?_
    have hc (i : Fin 4) : ‖siteHam K ω x * u x i i n n‖ ≤ ω*M+1 := by
      have hf : 0 ≤ fee i ∧ fee i ≤ 1 := by unfold fee; split <;> norm_num
      rw [energy_unit,norm_smul,Real.norm_eq_abs,energy,abs_of_nonneg
        (add_nonneg (by positivity) hf.1)]
      exact (mul_le_of_le_one_right (add_nonneg (by positivity) hf.1) (u_norm ..)).trans
        (add_le_add (mul_le_mul_of_nonneg_left hm hw) hf.2)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
      sum_le_sum (s:=univ) (fun i _ => hc i)
  refine (norm_sum_le _ _).trans ((sum_le_sum he).trans ?_)
  rw [sum_const,nsmul_eq_mul,wage]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast floor_bound K M) (by positivity)

end HHM.Atom
