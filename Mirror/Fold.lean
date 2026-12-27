module

public import Mirror.Change
import Mathlib.Tactic.Ring

/-! Folding a finite section along an arbitrary bijective cut. The
two electron copies are combined with CAR signs. The bath on the
right is reflected in its number basis. -/
@[expose] public section
noncomputable section
open Finset Matrix Plaquette Plaquette.Tensor Plaquette.Mirror
open scoped Kronecker
namespace HHM
set_option synthInstance.maxSize 8192
variable {I J : Type}
    {K : ℕ} (e : I ⊕ I ≃ J) (u : Signs I)

def L (x : I) := e (.inl x)
def R (x : I) := e (.inr x)

theorem L_inj : Function.Injective (L e) := e.injective.comp Sum.inl_injective
theorem R_inj : Function.Injective (R e) := e.injective.comp Sum.inr_injective
theorem L_ne_R (x y : I) : L e x ≠ R e y := e.injective.ne (by simp)

def phIso (K : ℕ) : Baths I K × Baths I K ≃ Baths J K :=
  (Equiv.sumArrowEquivProdArrow I I (Ph K)).symm.trans (Equiv.arrowCongr e (.refl _))

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def phJoin (K : ℕ) : Signed (Baths I K × Baths I K) (Baths J K) :=
  ⟨phIso e K,fun p => mirrorBath p.2,fun p => mirror_sq p.2⟩

omit [Fintype J] [DecidableEq J] [DecidableEq I] in
theorem phL (z w : Baths I K) (x : I) : (phJoin e K).perm (z,w) (L e x) = z x := by
  simp [phJoin,phIso,L]

omit [Fintype J] [DecidableEq J] [DecidableEq I] in
theorem phR (z w : Baths I K) (x : I) : (phJoin e K).perm (z,w) (R e x) = w x := by
  simp [phJoin,phIso,R]

theorem ph_left (x : I) (A : Sq (Ph K)) :
    (phJoin e K).push (localPh x A ⊗ₖ 1) = localPh (L e x) A := by
  apply (phJoin e K).ext
  rintro ⟨z,w⟩ ⟨p,q⟩
  let F := (phJoin e K).perm
  have he : (∀ j, j ≠ L e x → F (z,w) j = F (p,q) j) ↔
      (∀ y, y ≠ x → z y = p y) ∧ w = q := by
    constructor
    · intro h
      exact ⟨fun y hy => by simpa only [F,phL] using h (L e y) ((L_inj e).ne hy),
        funext fun y => by simpa only [F,phR] using h (R e y) (L_ne_R e x y).symm⟩
    · rintro ⟨h,rfl⟩ j hn
      obtain ⟨y,rfl⟩ := e.surjective j
      rcases y with y|y
      · rw [show e (.inl y) = L e y from rfl]
        simpa only [F,phL] using h y (fun hy => hn (congrArg (L e) hy))
      · change (phJoin e K).perm (z,w) (R e y) = (phJoin e K).perm (p,w) (R e y)
        rw [phR,phR]
  change (phJoin e K).conjugate _ _ _ = _
  rw [Signed.entry,kronecker_apply,Matrix.one_apply]
  change mirrorBath w * mirrorBath q * (localPh x A z p * if w = q then 1 else 0) =
    localPh (L e x) A (F (z,w)) (F (p,q))
  simp only [localPh,of_apply,he,F,phL]
  by_cases h : w = q
  · subst q; simp [mirror_sq]
  simp [h]

theorem ph_right (x : I) (A : Sq (Ph K)) :
    (phJoin e K).push (1 ⊗ₖ localPh x A) = localPh (R e x) (reversed A) := by
  apply (phJoin e K).ext
  rintro ⟨z,w⟩ ⟨p,q⟩
  let F := (phJoin e K).perm
  have he : (∀ j, j ≠ R e x → F (z,w) j = F (p,q) j) ↔
      z = p ∧ (∀ y, y ≠ x → w y = q y) := by
    constructor
    · intro h
      exact ⟨funext fun y => by simpa only [F,phL] using h (L e y) (L_ne_R e y x),
        fun y hy => by simpa only [F,phR] using h (R e y) ((R_inj e).ne hy)⟩
    · rintro ⟨rfl,h⟩ j hn
      obtain ⟨y,rfl⟩ := e.surjective j
      rcases y with y|y
      · change (phJoin e K).perm (z,w) (L e y) = (phJoin e K).perm (z,q) (L e y)
        rw [phL,phL]
      · rw [show e (.inr y) = R e y from rfl]
        simpa only [F,phR] using h y (fun hy => hn (congrArg (R e) hy))
  change (phJoin e K).conjugate _ _ _ = _
  rw [Signed.entry,kronecker_apply,Matrix.one_apply]
  change mirrorBath w * mirrorBath q * ((if z = p then 1 else 0) * localPh x A w q) =
    localPh (R e x) (reversed A) (F (z,w)) (F (p,q))
  by_cases h : z = p
  · rw [ite_eq_left h,one_mul,← parity_local]
    simp only [localPh,of_apply,he,F,phR]
    simp only [h,true_and]
  simp only [localPh,of_apply,he,h,false_and,ite_false,zero_mul,mul_zero]

def spinCut : Spin I ⊕ Spin I ≃ Spin J :=
  (Equiv.sumProdDistrib I I Bool).symm.trans (e.prodCongr (.refl _))

def shuffle (A B : Type) : Signed ((A × B) × (A × B)) ((A × A) × (B × B)) :=
  ⟨Equiv.prodProdProdComm A B A B, fun _ => 1, fun _ => mul_one _⟩

theorem shuffle_push (A B : Sq I) (X Y : Sq J) :
    (shuffle I J).push ((A ⊗ₖ X) ⊗ₖ (B ⊗ₖ Y)) = (A ⊗ₖ B) ⊗ₖ (X ⊗ₖ Y) := by
  apply (shuffle I J).ext
  rintro ⟨⟨i,x⟩,j,y⟩ ⟨⟨i',x'⟩,j',y'⟩
  change (shuffle I J).conjugate _ _ _ =
    ((A ⊗ₖ B) ⊗ₖ (X ⊗ₖ Y)) ((i,j),x,y) ((i',j'),x',y')
  rw [Signed.entry]
  simp only [kronecker_apply,shuffle,one_mul]
  exact mul_mul_mul_comm _ _ _ _

def assemble (K : ℕ) : Signed (States I K × States I K) (States J K) :=
  joinSign (shuffle _ _) (crossed (port (spinCut e) (spinSign u)) (phJoin e K))

theorem assemble_push (A B : Op (Spin I)) (X Y : Sq (Baths I K)) :
    (assemble e u K).push ((A ⊗ₖ X) ⊗ₖ (B ⊗ₖ Y)) =
      (port (spinCut e) (spinSign u)).push (A ⊗ₖ B) ⊗ₖ (phJoin e K).push (X ⊗ₖ Y) := by
  rw [assemble,join_push,shuffle_push,crossed_push]

end HHM
