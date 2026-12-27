module

public import Mirror.Fold
public import Plaquette.OrbitCar

/-! Even observables and odd generators on the two sides. -/
@[expose] public section
noncomputable section
open Finset Matrix Plaquette Plaquette.Tensor Plaquette.Mirror
open scoped Kronecker
namespace HHM
set_option synthInstance.maxSize 8192
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {K : ℕ} (e : I ⊕ I ≃ J) (u : Signs I)

def putL (K : ℕ) : Sq (States I K) →ₐ[ℝ] Sq (States J K) :=
  (assemble e u K).push.comp (pad _)

def putR (K : ℕ) : Sq (States I K) →ₐ[ℝ] Sq (States J K) :=
  (assemble e u K).push.comp padR

theorem joint_one (I : Type) [Fintype I] [DecidableEq I] (K : ℕ) :
    (1 : Op (Spin I)) ⊗ₖ (1 : Sq (Baths I K)) = 1 := one_kronecker_one

theorem putL_tensor (A : Op (Spin I)) (B : Sq (Baths I K)) :
    putL e u K (A ⊗ₖ B) =
      left (spinCut e) (spinSign u) A ⊗ₖ (phJoin e K).push (B ⊗ₖ 1) := by
  change (assemble e u K).push (_ ⊗ₖ 1) = _
  rw [← joint_one I K,assemble_push]; rfl

theorem putR_tensor (A : Op (Spin I)) (B : Sq (Baths I K)) :
    putR e u K (A ⊗ₖ B) =
      right (spinCut e) (spinSign u) A ⊗ₖ (phJoin e K).push (1 ⊗ₖ B) := by
  change (assemble e u K).push (1 ⊗ₖ _) = _
  rw [← joint_one I K,assemble_push]; rfl

variable (K : ℕ) (ω r : ℝ)

theorem putL_ham (x : I) :
    putL e u K (siteHam K ω x) = siteHam K ω (L e x) := by
  simp only [siteHam,map_add,map_smul,oscillator,oddSite,putL_tensor,map_one,one_kronecker_one,
    left_hub,ph_left]
  rfl

theorem putR_ham (x : I) :
    putR e u K (siteHam K ω x) = siteHam K ω (R e x) := by
  simp only [siteHam,map_add,map_smul,oscillator,oddSite,putR_tensor,map_one,one_kronecker_one,
    right_hub,ph_right,parity_level]
  rfl

theorem putL_move (x y : I) :
    putL e u K (move K r x y) = move K r (L e x) (L e y) := by
  rw [move_tensor,move_tensor,putL_tensor]
  simp only [map_sum,left_hop]
  rw [← mul_one (1 : Sq (Baths I K)),mul_kronecker_mul,map_mul,ph_left,ph_left]
  rfl

theorem putR_move {x y : I} (h : x ≠ y) :
    putR e u K (move K r x y) =
      (-(u.val x * u.val y)) • move K r (R e y) (R e x) := by
  have hn (q : Bool) : (y,q) ≠ (x,q) := by simp [h.symm]
  rw [move_tensor,move_tensor,putR_tensor]
  simp only [map_sum,fun q => right_hop (spinCut e) (spinSign u) (hn q)]
  simp only [spinSign,← Finset.smul_sum,smul_kronecker]
  rw [← mul_one (1 : Sq (Baths I K)),mul_kronecker_mul,map_mul,ph_right,ph_right,parity_disp,
    disp_T,parity_disp,disp_T,neg_neg,ph_commute ((R_inj e).ne h.symm),mul_comm (u.val y)]
  rfl

theorem putL_bond (x y : I) :
    putL e u K (bond K r x y) = bond K r (L e x) (L e y) := by
  rw [bond,bond,map_add,putL_move,putL_move]

theorem putR_bond {x y : I} (h : x ≠ y) :
    putR e u K (bond K r x y) =
      (-(u.val x * u.val y)) • bond K r (R e x) (R e y) := by
  rw [bond,bond,map_add,putR_move e u K r h,putR_move e u K r h.symm,
    mul_comm (u.val y),add_comm,smul_add]

def grade (I : Type) [Fintype I] [DecidableEq I] (K : ℕ) : Sq (States I K) :=
  parity (Spin I) ⊗ₖ (1 : Sq (Baths I K))

theorem grade_T : (grade I K)ᵀ = grade I K := by
  rw [grade,← kroneckerMap_transpose,parity_T,transpose_one]

theorem grade_sq : grade I K * grade I K = 1 := by
  rw [grade,← mul_kronecker_mul,parity_sq,one_mul,one_kronecker_one]

theorem bringL (x : I) (q : Bool) :
    (assemble e u K).push ((createW K r x q * grade I K) ⊗ₖ 1) =
      createW K r (L e x) q := by
  rw [createW,grade,← mul_kronecker_mul,mul_one,
    ← joint_one I K,assemble_push,ph_left]
  change (port (spinCut e) (spinSign u)).push (lC (x,q)) ⊗ₖ _ = _
  rw [left_up]; rfl

theorem bringR (x : I) (q : Bool) :
    (assemble e u K).push (grade I K ⊗ₖ (u.val x • (createW K r x q)ᵀ)) =
      createW K r (R e x) q := by
  rw [grade,createW,← kroneckerMap_transpose,localPh_T,← smul_kronecker,assemble_push,ph_right,
    disp_T,parity_disp,disp_T,neg_neg]
  change (port (spinCut e) (spinSign u)).push (rC (spinSign u) (x,q)) ⊗ₖ _ = _
  rw [right_up]; rfl

theorem moveLR (x y : I) (q : Bool) :
    (assemble e u K).push (createW K r x q ⊗ₖ createW K r y q) =
      u.val y • (createW K r (L e x) q * (createW K r (R e y) q)ᵀ) := by
  rw [← bringL e u,← bringR e u,← Signed.push_transpose,← map_mul,
    ← kroneckerMap_transpose,grade_T,transpose_smul,transpose_transpose,← mul_kronecker_mul,
    one_mul,Matrix.mul_assoc,grade_sq,mul_one,kronecker_smul,map_smul,smul_smul,u.sq,one_smul]

theorem moveRL (x y : I) (q : Bool) :
    (assemble e u K).push ((createW K r x q)ᵀ ⊗ₖ (createW K r y q)ᵀ) =
      u.val y • (createW K r (R e y) q * (createW K r (L e x) q)ᵀ) := by
  rw [kroneckerMap_transpose,Signed.push_transpose,moveLR,transpose_smul,transpose_mul,
    transpose_transpose]

end HHM
