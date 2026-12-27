module

public import Plaquette.TwoHalves
public import Mirror.Reflect
import Mathlib.Tactic.NoncommRing

/-! Relative signs in the particle–hole coordinates and in the two
orders of a pair transfer. No ordering of the physical sites is required. -/
@[expose] public section
noncomputable section
open Plaquette Plaquette.Mirror Plaquette.Tensor Matrix Finset
open scoped Kronecker
namespace HHM

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem face_hop (e : ι ⊕ ι ≃ κ) (r : Signs ι) (i j : ι) :
    (port e r).push (create order i ⊗ₖ create order j) =
      r.val j • hop order (e (.inl i)) (e (.inr j)) := by
  rw [hop,← left_up e r,← right_up e r,← Signed.push_transpose,← map_mul,lC,rC,
    ← kroneckerMap_transpose,parity_T,transpose_smul,transpose_transpose,← mul_kronecker_mul,
    one_mul,Matrix.mul_assoc,parity_sq,mul_one,kronecker_smul,map_smul,smul_smul,r.sq,one_smul]

theorem face_hop_rev (e : ι ⊕ ι ≃ κ) (r : Signs ι) (i j : ι) :
    (port e r).push ((create order i)ᵀ ⊗ₖ (create order j)ᵀ) =
      r.val j • hop order (e (.inr j)) (e (.inl i)) := by
  rw [kroneckerMap_transpose,Signed.push_transpose,face_hop,
    transpose_smul,hop,hop,transpose_mul,transpose_transpose]

theorem normal_order {i j : ι} (h : i ≠ j) :
    (create order i)ᵀ * create order j = -(create order j * (create order i)ᵀ) := by
  have hh := car_mp order order_injective i j
  rwa [ite_eq_right h,add_eq_zero_iff_eq_neg] at hh

theorem reverse_creation (i j : ι) :
    create order i * create order j = -(create order j * create order i) :=
  add_eq_zero_iff_eq_neg.mp (car_pp order order_injective i j)

theorem correct_hop_order (i j a b : ι) (h : j ≠ a) :
    hop order i j * hop order a b =
    create order a * create order i * (create order j)ᵀ * (create order b)ᵀ := by
  rw [hop,hop,← Matrix.mul_assoc,Matrix.mul_assoc (create order i),normal_order h,
    Matrix.mul_neg,← Matrix.mul_assoc,reverse_creation i a]
  simp only [Matrix.neg_mul,neg_neg]

/-- Creation is up followed by down. The transpose is down followed by up. -/
def electronPair (i : Bool → ι) := create order (i false) * create order (i true)

theorem same_direction (x y : Bool → ι) (h : ∀ i j, x i ≠ y j) (σ : Bool) :
    hop order (y σ) (x σ) * hop order (y (!σ)) (x (!σ)) =
       electronPair y * (electronPair x)ᵀ := by
  rw [correct_hop_order _ _ _ _ (h _ _),electronPair,electronPair,transpose_mul]
  cases σ
  · simp only [Bool.not_false]
    have hc := congrArg Matrix.transpose (reverse_creation (x true) (x false))
    rw [transpose_mul,transpose_neg,transpose_mul] at hc
    rw [Matrix.mul_assoc (_ * _) _ _,hc,reverse_creation (y true) (y false),
      Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  · simp only [Bool.not_true,Matrix.mul_assoc]

theorem time_crossing (x : Bool → ι) :
    -(create order (x true) * create order (x false)) = electronPair x := by
  rw [electronPair,reverse_creation,neg_neg]

end HHM
