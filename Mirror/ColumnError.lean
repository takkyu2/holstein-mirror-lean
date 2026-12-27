module

public import Mirror.Column
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The norm of a projected eigenvalue residual is paid only by the omitted mass and the bounded off-diagonal operator. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open scoped Kronecker
open Filter Topology HHM.Full Plaquette.Lattice.Time
namespace HHM.Strand.Cut
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


variable {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B)
    {v : B → ℝ} {H : Sq B} {G : Sq A} {y : ℝ}

def discrepancy (G : Sq A) (u : A → ℝ) (a : ℝ) :=
  let w := G *ᵥ u - a • u
  w ⬝ᵥ w

theorem corner (he : H.submatrix e e = G) (hv : H *ᵥ v = y • v) :
    G *ᵥ (v ∘ e) - y • (v ∘ e) = -((H *ᵥ rest e v) ∘ e) := by
  subst G
  rw [rest,mulVec_sub,hv]
  funext i
  simp only [Pi.neg_apply,Function.comp_apply,Pi.sub_apply,neg_sub,Pi.smul_apply]
  exact congrArg (fun u => u - y • v (e i)) (dot_extend e (v ∘ e) (H (e i))).symm

theorem drop_rest {B₀ : Sq B}
    (ho : ∀ (i : A) j, (¬∃ a, e a = j) → B₀ (e i) j = 0) :
    (B₀ *ᵥ rest e v) ∘ e = 0 := by
  funext i
  apply sum_eq_zero
  intro j _
  by_cases hj : ∃ a, e a = j
  · obtain ⟨a,rfl⟩ := hj
    rw [rest_at,mul_zero]
  exact mul_eq_zero_of_left (ho i j hj) _

variable [DecidableEq B]

theorem residual {B₀ : Sq B} (he : H.submatrix e e = G)
    (ho : ∀ i j : B, i ≠ j → B₀ i j = 0) {C : ℝ} (hn : ‖H-B₀‖ ≤ C)
    (hv : H *ᵥ v = y • v) (hu : v ⬝ᵥ v = 1) :
    discrepancy G (v ∘ e) y ≤ C^2 * (1 - (v ∘ e) ⬝ᵥ (v ∘ e)) := by
  have hr : ((H-B₀) *ᵥ rest e v) ∘ e = (H *ᵥ rest e v) ∘ e := by
    rw [sub_mulVec,Pi.sub_comp,drop_rest e (B₀:=B₀) (fun i j hj =>
      ho _ _ (fun h => hj ⟨i,h⟩)),sub_zero]
  dsimp only [discrepancy]
  rw [corner e he hv,neg_dotProduct,dotProduct_neg,neg_neg,← hr,← hu,← norm_rest]
  exact (norm_restrict e _).trans ((norm_form _ _).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn 2) (nn _)))

end HHM.Strand.Cut
