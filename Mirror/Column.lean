module

public import Mirror.Gap
public import Mirror.FieldMoment
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Zero extension of a trial vector and exact energy comparison on a smaller block. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open scoped Kronecker
open Filter Topology HHM.Full Plaquette.Lattice.Time
namespace HHM.Strand.Cut
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


variable {A B : Type} (e : A ↪ B)

def extend (v : A → ℝ) : B → ℝ := Function.extend e v 0
def rest (v : B → ℝ) := v - extend e (v ∘ e)

theorem extend_at (v : A → ℝ) (i : A) : extend e v (e i) = v i :=
  e.injective.extend_apply _ _ _

theorem extend_out (v : A → ℝ) {j : B} (hj : ¬ ∃ i, e i = j) : extend e v j = 0 :=
  Function.extend_apply' _ _ _ hj

theorem rest_at (v : B → ℝ) (i : A) : rest e v (e i) = 0 := by
  rw [rest,Pi.sub_apply,extend_at,Function.comp_apply,sub_self]

theorem rest_out (v : B → ℝ) {j : B} (hj : ¬ ∃ i, e i = j) : rest e v j = v j := by
  rw [rest,Pi.sub_apply,extend_out e _ hj,sub_zero]

variable [Fintype A] [Fintype B]

theorem dot_extend (v : A → ℝ) (w : B → ℝ) :
    w ⬝ᵥ extend e v = (w ∘ e) ⬝ᵥ v := by
  rw [dotProduct,← sum_subset (subset_univ (univ.map e)) ?_,sum_map]
  · simp only [extend_at,dotProduct,Function.comp_apply]
  intro j _ hj
  rw [extend_out e _ (fun h => hj (by simpa only [Finset.mem_map,mem_univ,true_and] using h)),mul_zero]

theorem norm_extend (v : A → ℝ) : extend e v ⬝ᵥ extend e v = v ⬝ᵥ v := by
  rw [dot_extend,show extend e v ∘ e = v from funext (extend_at e v)]

theorem form_extend (H : Sq B) (v : A → ℝ) :
    extend e v ⬝ᵥ (H *ᵥ extend e v) = v ⬝ᵥ (H.submatrix e e *ᵥ v) := by
  rw [dotProduct_comm,dot_extend,dotProduct_comm]
  exact congrArg (fun x => v ⬝ᵥ x) (funext fun i => dot_extend e v (H (e i)))

theorem norm_rest (v : B → ℝ) :
    rest e v ⬝ᵥ rest e v = v ⬝ᵥ v - (v ∘ e) ⬝ᵥ (v ∘ e) := by
  rw [rest,sub_dotProduct,dotProduct_sub,dotProduct_sub,norm_extend,
    dotProduct_comm (extend e _) v,dot_extend,sub_self,sub_zero]

theorem nn (v : B → ℝ) : 0 ≤ v ⬝ᵥ v := sum_nonneg fun _ _ => mul_self_nonneg _

theorem norm_restrict (v : B → ℝ) : (v ∘ e) ⬝ᵥ (v ∘ e) ≤ v ⬝ᵥ v :=
  sub_nonneg.mp ((norm_rest e v) ▸ nn (rest e v))

theorem variational {H : Sq B} {G : Sq A} (he : H.submatrix e e = G) {y : ℝ}
    (hy : Lower H y) : Lower G y := by
  intro v
  simpa only [norm_extend,form_extend,he] using hy (extend e v)

end HHM.Strand.Cut
