module

public import Mirror.Change
public import Plaquette.Laws
import Mathlib.Tactic.Positivity

/-! Local oscillator representations and operator-norm contraction
for real matrix star homomorphisms. -/
@[expose] public section
noncomputable section
open Finset Matrix Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Kronecker Matrix.Norms.L2Operator
namespace HHM

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {K : ℕ}

theorem loc_entry (x : I) (A : Sq (Ph K)) (z : Baths I K) (n : Ph K) :
    localPh x A z (Function.update z x n) = A (z x) n := by
  simp only [localPh,of_apply,Function.update_self]
  exact ite_eq_left fun y hy => (Function.update_of_ne hy ..).symm

theorem loc_other (x : I) (A : Sq (Ph K)) (z w : Baths I K)
    (h : w ≠ Function.update z x (w x)) : localPh x A z w = 0 := by
  rw [localPh,of_apply,ite_eq_right]
  intro he
  apply h; funext y
  by_cases hy : y = x
  · subst y; rw [Function.update_self]
  rw [Function.update_of_ne hy,he y hy]

theorem loc_sum {M : Type} [AddCommMonoid M] (x : I) (z : Baths I K)
    (f : Baths I K → M) (h : ∀ w, w ≠ Function.update z x (w x) → f w = 0) :
    ∑ w, f w = ∑ n : Ph K, f (Function.update z x n) := by
  let u (j : Ph K) := Function.update z x j
  have hi : Function.Injective u := by
    intro n m he; simpa [u] using congrFun he x
  change _ = ∑ n : Ph K, f (u n)
  rw [← sum_image hi.injOn]
  exact (sum_subset (subset_univ _) (fun w _ hw => h w fun he =>
    hw (mem_image.mpr ⟨_,mem_univ (w x),he.symm⟩))).symm

theorem loc_mul (x : I) (A B : Sq (Ph K)) :
    localPh x A * localPh x B = localPh x (A*B) := by
  ext z w
  rw [Matrix.mul_apply,loc_sum x z _ (fun v hv => by rw [loc_other x A z v hv,zero_mul])]
  simp only [loc_entry]
  simp only [localPh,of_apply,Function.update_self]
  have h (n : Ph K) : (∀ y, y ≠ x → Function.update z x n y = w y) ↔
      ∀ y, y ≠ x → z y = w y := by
    apply forall_congr'; intro y
    exact forall_congr' fun (hy : y ≠ x) => by rw [Function.update_of_ne hy]
  simp only [h,mul_ite,mul_zero,← ite_sum_zero,Matrix.mul_apply]

theorem loc_one (x : I) : localPh x (1 : Sq (Ph K)) = 1 := by
  ext z w
  simp only [localPh,of_apply,Matrix.one_apply]
  by_cases h : z = w
  · subst w; simp
  rw [ite_eq_right h]
  split
  · next he =>
    rw [ite_eq_right]
    exact fun hx => h (funext fun y => by
      by_cases hy : y=x
      · subst y; exact hx
      exact he y hy)
  rfl

def place (x : I) (K : ℕ) : Sq (Ph K) →ₐ[ℝ] Sq (Baths I K) := AlgHom.ofLinearMap
  { toFun := localPh x
    map_add' := by intro A B; ext; simp [localPh]; split <;> simp
    map_smul' := by intro a B; ext; simp [localPh] }
  (loc_one _) (fun A B => (loc_mul x A B).symm)

theorem lift_norm (u : Sq I →ₐ[ℝ] Sq J) (ht : ∀ A, u Aᵀ = (u A)ᵀ) (A : Sq I) :
    ‖u A‖ ≤ ‖A‖ := by
  let F := u.toLinearMap.toContinuousLinearMap
  have hF (B : Sq I) : F B = u B := rfl
  have he (B : Sq I) : ‖F B‖^2 ≤ ‖F‖*‖B‖^2 := by
    rw [hF,← gram_norm,← ht,← map_mul,← gram_norm,← hF]
    exact F.le_opNorm _
  have hh : ‖F‖ ≤ Real.sqrt ‖F‖ := by
    refine F.opNorm_le_bound (by positivity) fun B => ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (norm_nonneg F)]
    exact he B
  have hm : ‖F‖ ≤ 1 := by nlinarith [Real.sq_sqrt (norm_nonneg F),norm_nonneg F]
  rw [← hF]
  exact (F.le_opNorm A).trans (mul_le_of_le_one_left (norm_nonneg A) hm)

theorem loc_norm (x : I) (A : Sq (Ph K)) : ‖localPh x A‖ ≤ ‖A‖ :=
  lift_norm (place x K) (fun B => (localPh_T x B).symm) A

def placeR (I : Type) [Fintype I] [DecidableEq I] : Sq J →ₐ[ℝ] Sq (I × J) := AlgHom.ofLinearMap
  { toFun := fun B => (1 : Sq I) ⊗ₖ B
    map_add' := fun _ _ => kronecker_add ..
    map_smul' := fun _ _ => kronecker_smul .. }
  one_kronecker_one
  (fun A B => by
    change (1 : Sq I) ⊗ₖ (A * B) = (1 ⊗ₖ A) * (1 ⊗ₖ B)
    rw [← mul_kronecker_mul,mul_one])

theorem tensor_norm (A : Sq I) (B : Sq J) : ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  have hh : A ⊗ₖ B = pad J A * placeR I B := by
    change _ = (A ⊗ₖ 1) * (1 ⊗ₖ B)
    rw [← mul_kronecker_mul,mul_one,one_mul]
  rw [hh]
  apply product_le (lift_norm (pad J) (pad_transpose J) A)
  apply lift_norm
  intro C
  change (1 : Sq I) ⊗ₖ Cᵀ = (1 ⊗ₖ C)ᵀ
  rw [← kroneckerMap_transpose,transpose_one]

theorem matrix_cap (A : Sq I) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ v, (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ a^2 * (v ⬝ᵥ v)) : ‖A‖ ≤ a := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ ha fun v => ?_
  apply le_of_sq_le_sq _ (by positivity)
  change ‖(EuclideanSpace.equiv I ℝ).symm (A *ᵥ v.ofLp)‖^2 ≤
    (a * ‖(EuclideanSpace.equiv I ℝ).symm v.ofLp‖)^2
  rw [mul_pow,norm_vec,norm_vec]
  exact h _

end HHM
