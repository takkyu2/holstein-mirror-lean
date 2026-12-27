module

public import Mirror.Column
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A vector outside the first k+1 levels has at least one oscillator of energy ω(k+1). This prevents loss of norm. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open scoped Kronecker
open Filter Topology HHM.Full Plaquette.Lattice.Time
namespace HHM.Strand.Cut
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


variable {I : Type} [Fintype I] [DecidableEq I] {k l : ℕ} {ω : ℝ}

theorem site_price (v : States I l) (x : I) (ω : ℝ) :
    ω * (v.2 x).val ≤ siteHam l ω x v v := by
  obtain ⟨s,z⟩ := v
  simp only [siteHam,oscillator,oddSite,kronecker_apply,Matrix.add_apply,Matrix.smul_apply,
    Plaquette.Mirror.hub,number,diagonal_mul_diagonal,Matrix.sub_apply,diagonal_apply,
    Matrix.one_apply,localPh,levelOp,Matrix.of_apply,ite_true,implies_true,one_mul,mul_one,smul_eq_mul]
  split_ifs <;> linarith

theorem base_off {i j : States I l} (h : i ≠ j) (ω : ℝ) : Net.base l ω I i j = 0 := by
  simp only [Net.base,Matrix.sum_apply,offdiag h,sum_const_zero]

theorem base_nn (hw : 0 ≤ ω) (v : States I l) : 0 ≤ Net.base l ω I v v := by
  rw [Net.base,Matrix.sum_apply]
  exact sum_nonneg fun x _ => (mul_nonneg hw (Nat.cast_nonneg _)).trans (site_price v x ω)

omit [DecidableEq I] in
theorem outside (h : k ≤ l) (v : States I l)
    (hx : ¬∃ a, (fockTower I).more h a = v) : ∃ i, k < (v.2 i).val := by
  by_contra! hh
  apply hx
  refine ⟨(v.1,fun i => ⟨(v.2 i).val,Nat.lt_succ_of_le (hh i)⟩),Prod.ext rfl ?_⟩
  exact funext fun i => Fin.ext rfl

theorem high (h : k ≤ l) (hw : 0 ≤ ω) (v : States I l)
    (hx : ¬∃ a, (fockTower I).more h a = v) :
    ((k:ℝ)+1)*ω ≤ Net.base l ω I v v := by
  obtain ⟨x,hx'⟩ := outside h v hx
  have hb : (k:ℝ)+1 ≤ (v.2 x).val := by exact_mod_cast Nat.succ_le_of_lt hx'
  rw [mul_comm,Net.base,Matrix.sum_apply]
  exact ((mul_le_mul_of_nonneg_left hb hw).trans (site_price v x ω)).trans
    (single_le_sum (f:=fun i => siteHam l ω i v v) (fun i _ =>
      (mul_nonneg hw (Nat.cast_nonneg _)).trans (site_price v i ω)) (mem_univ _))

theorem trapped (h : k ≤ l) (hw : 0 ≤ ω) (v : States I l → ℝ) :
    ((k:ℝ)+1)*ω*(rest ((fockTower I).more h) v ⬝ᵥ rest ((fockTower I).more h) v) ≤
      v ⬝ᵥ (Net.base l ω I *ᵥ v) := by
  rw [dotProduct,Finset.mul_sum,dotProduct]
  refine sum_le_sum fun j _ => ?_
  have he : (Net.base l ω I *ᵥ v) j = Net.base l ω I j j * v j := by
    rw [mulVec,dotProduct,sum_eq_single_of_mem j (mem_univ j)]
    intro i _ hi
    rw [base_off hi.symm,zero_mul]
  rw [he,mul_left_comm (v j)]
  by_cases hh : ∃ i, (fockTower I).more h i = j
  · obtain ⟨i,rfl⟩ := hh
    rw [rest_at,zero_mul,mul_zero]
    exact mul_nonneg (base_nn hw _) (mul_self_nonneg _)
  rw [rest_out _ _ hh]
  exact mul_le_mul_of_nonneg_right (high h hw j hh) (mul_self_nonneg _)

end HHM.Strand.Cut
