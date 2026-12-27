module

public import Mirror.Exclude
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Energy lower bounds on arbitrary subspaces, using orthogonality only to the eigenvectors strictly below the threshold. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator

namespace HHM.Strand
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {B : Type} [Fintype B] [DecidableEq B] {H : Sq B} {c : ℝ}

theorem rayleigh (h : H.IsSymm) (v : B → ℝ)
    (hv : ∀ i, level h i < c → mode h i ⬝ᵥ v = 0) :
    c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v) := by
  let y := (Q h)ᵀ *ᵥ v
  have hr : Q h *ᵥ y = v := by unfold y; rw [mulVec_mulVec,unitR,one_mulVec]
  have he : y ⬝ᵥ (fourier h H *ᵥ y) = v ⬝ᵥ (H *ᵥ v) := by
    rw [fourier,act,transpose_transpose,← mulVec_mulVec,hr,← mulVec_mulVec,dotProduct_mulVec,
      ← mulVec_transpose,transpose_transpose,hr]
  have hn : v ⬝ᵥ v = y ⬝ᵥ y := by
    rw [← hr,dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,unitL,one_mulVec]
  rw [← he,hn,fourier_base,dotProduct,dotProduct,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal,mul_left_comm (y i)]
  rcases lt_or_ge (level h i) c with hl|hl
  · have hy : y i = 0 := hv i hl
    rw [hy,mul_zero,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right hl (mul_self_nonneg _)

theorem bottom [Nonempty B] (h : H.IsSymm) : ∃ i, Lower H (level h i) := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ (level h) univ_nonempty
  exact ⟨i,fun v => rayleigh h v fun j hj => (not_lt.mpr (hi j (mem_univ _)) hj).elim⟩

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {K : ℕ} {G : System I E K}
    {t T ε : ℝ}

theorem sector_cost (ht : Budget G t T) (hT : 0 ≤ T) (hm : 0 ≤ margin T)
    (he : Lower (G.ham t) ε) (v : States I K → ℝ)
    (hv : ∀ j, v j ≠ 0 → c ≤ |singleSpin j|) :
    (ε + margin T * c) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (G.ham t *ᵥ v) := by
  apply rayleigh (G.ham_sym t)
  intro i hi
  apply sum_eq_zero
  intro j _
  by_cases hj : v j = 0
  · exact mul_eq_zero_of_right _ hj
  by_cases hz : mode (G.ham_sym t) i j = 0
  · exact mul_eq_zero_of_left hz _
  have hh := gap_vector ht hT hm he (mode_eigen (G.ham_sym t) i) j hz
  exact (not_lt.mpr ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (hv j hj) hm)).trans hh) hi).elim

end HHM.Strand
