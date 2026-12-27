module

public import Mirror.Local
import Mathlib.Tactic.Positivity

/-! Bessel estimates with the infinite intermediate sum retained for
the bare pair. Tensor and local embeddings never increase these bounds. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Kronecker Matrix.Norms.L2Operator
namespace HHM
set_option maxHeartbeats 500000
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}

def component (r : ℝ) (v : Ph K → ℝ) (n : ℕ) := ∑ i, v i * shift r i n

theorem overlap (r s : ℝ) (v w : Ph K → ℝ) (A : Sq (Ph K))
    (h : ∀ i j : Ph K, HasSum (fun n => shift r i n * shift s j n) (A i j)) :
    HasSum (fun n => component r v n * component s w n) (v ⬝ᵥ A *ᵥ w) := by
  have hs (i j : Ph K) := ((h i j).mul_right (w j)).mul_left (v i)
  have hh := hasSum_sum (s:=univ) fun i _ => hasSum_sum (s:=univ) fun j _ => hs i j
  convert hh using 1
  · funext n; unfold component
    rw [Finset.sum_mul]
    apply sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [mulVec,dotProduct,Finset.mul_sum]

theorem component_sum (r : ℝ) (v : Ph K → ℝ) :
    HasSum (fun n => component r v n ^ 2) (v ⬝ᵥ v) := by
  simpa only [one_mulVec,sq] using overlap r r v v 1 (fun i j => by
    simpa only [Matrix.one_apply,Fin.val_inj] using shift_orth r i.val j.val)

theorem disp_short (K : ℕ) (r : ℝ) : ‖displacement K r‖ ≤ 1 := by
  apply matrix_cap _ zero_le_one
  intro v
  have he : (displacement K r *ᵥ v) = fun i => component r v i.val := by
    funext i
    simp only [mulVec,dotProduct,component,displacement,of_apply,mul_comm]
  rw [one_pow,one_mul,he]
  simp only [dotProduct,← sq]
  rw [Fin.sum_univ_eq_sum_range (fun i => component r v i ^ 2)]
  simpa only [dotProduct,← sq] using
    sum_le_hasSum (range (K+1)) (fun _ _ => sq_nonneg _) (component_sum r v)

theorem bare_short (K : ℕ) (r : ℝ) : ‖bareShift K r‖ ≤ 1 := by
  apply matrix_cap _ zero_le_one
  intro v
  let w := bareShift K r *ᵥ v
  have he := overlap r (-r) w v (bareShift K r) (fun i j => by
    simp only [bareShift,of_apply]
    simpa only [mul_comm] using bare_sum r j.val i.val)
  have hh := (component_sum r w).add (component_sum (-r) v)
  have hi := hasSum_le (fun n => by
    change 2 * (component r w n * component (-r) v n) ≤
      component r w n ^ 2 + component (-r) v n ^ 2
    nlinarith only [sq_nonneg (component r w n - component (-r) v n)])
    (he.mul_left 2) hh
  change 2 * (w ⬝ᵥ w) ≤ w ⬝ᵥ w + v ⬝ᵥ v at hi
  rw [one_pow,one_mul]
  change w ⬝ᵥ w ≤ _
  linarith only [hi]

theorem num_proj (i : I) : Projection (number i) where
  symm := diagonal_transpose _
  idem := by
    rw [number,diagonal_mul_diagonal]
    congr 1; funext j; split <;> simp

theorem create_short (i : I) : ‖create order i‖ ≤ 1 := by
  have h := short (num_proj i).compl
  rw [← vacancy order,gram_norm] at h
  nlinarith

theorem tensor_short {J : Type} [Fintype J] [DecidableEq J] {A : Sq I} {B : Sq J}
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) : ‖A ⊗ₖ B‖ ≤ 1 :=
  (tensor_norm A B).trans ((mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem createW_short (K : ℕ) (r : ℝ) (x : I) (q : Bool) : ‖createW K r x q‖ ≤ 1 :=
  tensor_short (create_short _) ((loc_norm ..).trans (disp_short ..))

theorem pair_short (K : ℕ) (r : ℝ) (x : I) : ‖pair K r x‖ ≤ 1 := by
  refine tensor_short ?_ ((loc_norm ..).trans (bare_short ..))
  rw [norm_tr]
  exact (product_le (create_short _) (create_short _)).trans_eq (one_mul _)

theorem move_short (K : ℕ) (r : ℝ) (x y : I) : ‖move K r x y‖ ≤ 2 := by
  have he (q : Bool) : ‖createW K r y q * (createW K r x q)ᵀ‖ ≤ 1 :=
    (product_le (createW_short ..) ((norm_tr _).le.trans (createW_short ..))).trans_eq (one_mul _)
  exact (sum_norm he).trans (by norm_num)

theorem bond_short (K : ℕ) (r : ℝ) (x y : I) : ‖bond K r x y‖ ≤ 4 :=
  (plus_cap (move_short ..) (move_short ..)).trans (by norm_num)

end HHM
