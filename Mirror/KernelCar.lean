module

public import Plaquette.SeamCost
import Mathlib.Tactic.Module

/-! The cost of an arbitrary bipartite two-clock kernel. A slot may
occur in many pairs. The off-diagonal contractions are sums of
negative squares grouped by the slot common to two pairs. -/
@[expose] public section
noncomputable section
open Finset Matrix Plaquette Plaquette.Tensor Plaquette.Surface
namespace HHM
variable {J B C : Type} [DecidableEq B] [Fintype C] [DecidableEq C]
    {X Y : J → Sq C} {p q : J → B} {d : ℝ}

def hit (p : J → B) (d : ℝ) (i j : J) := if p i = p j then d else 0

structure Slots (X Y : J → Sq C) (p q : J → B) (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  unique : ∀ i j, p i = p j → q i = q j → i = j
  cross : ∀ i j, anti (X i) (Y j)ᵀ = 0
  left : ∀ i j, anti (X i) (X j)ᵀ = hit p d i j • (1:Sq C)
  right : ∀ i j, anti (Y i) (Y j)ᵀ = hit q d i j • (1:Sq C)

namespace Slots
variable (h : Slots X Y p q d)
include h

theorem reverse (i j : J) : anti (Y i) (X j)ᵀ = 0 := by
  have he := congrArg Matrix.transpose (h.cross j i)
  rwa [anti,transpose_add,transpose_mul,transpose_mul,transpose_transpose,transpose_zero] at he

theorem contribution [DecidableEq J] (i j : J) :
    X i * Y i * (X j * Y j)ᵀ - (X j * Y j)ᵀ * (X i * Y i) =
      (if i = j then d^2 • (1:Sq C) else 0) -
      hit q d i j • ((X j)ᵀ * X i) - hit p d i j • ((Y j)ᵀ * Y i) := by
  have he := h.left i j
  rw [anti,← eq_sub_iff_add_eq] at he
  have hδ : hit q d i j • (hit p d i j • (1:Sq C)) =
      if i = j then d^2 • (1:Sq C) else 0 := by
    by_cases hi : i = j
    · subst j; simp [hit,sq,smul_smul]
    by_cases hp : p i = p j
    · have hq : q i ≠ q j := fun e => hi (h.unique i j hp e)
      simp [hit,hi,hq]
    simp [hit,hi,hp]
  rw [pair_expand,h.cross,h.reverse,h.right,h.left,Matrix.mul_smul,mul_one,
    Matrix.smul_mul,he,mul_zero,sub_zero,zero_mul,zero_mul,add_zero,Matrix.mul_smul,
    mul_one,Matrix.smul_mul,smul_sub,hδ]

omit h [DecidableEq C] in
theorem exchange (x : C → ℝ) (A B : Sq C) :
    x ⬝ᵥ ((Aᵀ*B) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
  rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]

variable [Fintype J] [Fintype B]

omit h [DecidableEq C] in
theorem price_nonneg (p : J → B) (v : J → C → ℝ) (w : J → ℝ) (hd : 0 ≤ d) :
    0 ≤ ∑ i, ∑ j, w i * w j * (hit p d i j * (v j ⬝ᵥ v i)) := by
  let f (b : B) (i : J) := if p i = b then w i else 0
  have hh (i j : J) : w i * w j * (hit p d i j * (v j ⬝ᵥ v i)) =
      d * ∑ b, f b i * (f b j * (v j ⬝ᵥ v i)) := by
    rw [sum_eq_single_of_mem (p i) (mem_univ _)]
    · simp only [f,hit,ite_true]
      by_cases h : p i = p j
      · rw [ite_eq_left h,ite_eq_left h.symm]; ring
      simp [h,Ne.symm h]
    intro b _ hb
    simp [f,hb.symm]
  simp only [hh,← Finset.mul_sum]
  apply mul_nonneg hd
  rw [show (∑ i, ∑ j, ∑ b, f b i * (f b j * (v j ⬝ᵥ v i))) =
    ∑ b, ∑ i, ∑ j, f b i * (f b j * (v j ⬝ᵥ v i)) from by
      rw [sum_comm (s := (univ : Finset B))]
      exact sum_congr rfl fun i _ => sum_comm]
  apply sum_nonneg
  intro b _
  simpa only [combine,sum_dotProduct,dotProduct_sum,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    Finset.mul_sum] using quad_self (combine (f b) v)

theorem upper (w : J → ℝ) (x : C → ℝ) :
    let L := operatorSum w (fun i => X i * Y i)
    x ⬝ᵥ ((L * Lᵀ - Lᵀ * L) *ᵥ x) ≤ (∑ i, w i ^ 2 * d^2) * (x ⬝ᵥ x) := by
  classical
  let L := operatorSum w (fun i => X i * Y i)
  have hc : L * Lᵀ - Lᵀ * L = ∑ i, ∑ j, (w i * w j) •
      (X i * Y i * (X j * Y j)ᵀ - (X j * Y j)ᵀ * (X i * Y i)) := by
    simp only [L,operatorSum,transpose_sum,transpose_smul]
    rw [Finset.sum_mul,Finset.mul_sum univ (fun i => w i • (X i * Y i)),← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
    simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,mul_comm _ (w i),← smul_sub]
  change x ⬝ᵥ ((L * Lᵀ - Lᵀ * L) *ᵥ x) ≤ _
  rw [hc]
  simp only [h.contribution,sum_mulVec,dotProduct_sum,smul_mulVec,dotProduct_smul,smul_eq_mul,
    sub_mulVec,dotProduct_sub,exchange,mul_sub,sum_sub_distrib]
  refine le_trans (sub_le_self _ (price_nonneg p (fun i => Y i *ᵥ x) w h.nonneg)) ?_
  refine le_trans (sub_le_self _ (price_nonneg q (fun i => X i *ᵥ x) w h.nonneg)) ?_
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i _
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [ite_eq_left rfl,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul,sq (w i)]
    exact le_of_eq (by ring)
  intro j _ hj
  simp [Ne.symm hj]

end Slots
end HHM
