module

public import Mirror.Basic
public import Mirror.Oscillator
import Mathlib.Tactic.LinearCombination

/-! Reflection of a whole array of displaced oscillators. Occupation
parity reverses the displacement. -/
@[expose] public section
noncomputable section
open Finset Matrix Plaquette Plaquette.Tensor
open scoped Kronecker
namespace HHM

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {K : ℕ}

theorem disp_T (K : ℕ) (r : ℝ) : (displacement K r)ᵀ = displacement K (-r) := by
  ext i j; exact shift_swap _ _ _

def phSign (a : Ph K) := (-1:ℝ)^a.val
def mirrorBath (z : Baths I K) := ∏ i, phSign (z i)

omit [DecidableEq I] in
theorem mirror_sq (z : Baths I K) : mirrorBath z * mirrorBath z = 1 := by
  rw [mirrorBath,← prod_mul_distrib]
  exact prod_eq_one fun i _ => by simp [phSign,← mul_pow]

omit [DecidableEq I] in
theorem local_sign (z w : Baths I K) (x : I)
    (he : ∀ y, y ≠ x → z y = w y) :
    mirrorBath z * mirrorBath w = phSign (z x) * phSign (w x) := by
  rw [mirrorBath,mirrorBath,← prod_mul_distrib]
  refine prod_eq_single_of_mem x (mem_univ _) fun y _ hy => ?_
  simp [he y hy,phSign,← mul_pow]

def reversed (A : Sq (Ph K)) := Matrix.of fun i j => phSign i * phSign j * A i j

theorem parity_level (K : ℕ) : reversed (levelOp K) = levelOp K := by
  ext i j
  by_cases h : i = j
  · subst j; simp [reversed,levelOp,phSign,← mul_pow]
  · simp [reversed,levelOp,diagonal_apply,h]

theorem parity_disp (K : ℕ) (r : ℝ) :
    reversed (displacement K r) = (displacement K r)ᵀ := by
  rw [disp_T]
  ext i j
  simp only [displacement,reversed,of_apply,shift_flip,phSign,pow_add,mul_comm ((-1:ℝ)^i.val)]

theorem parity_local (x : I) (A : Sq (Ph K)) (z w : Baths I K) :
    localPh x (reversed A) z w = mirrorBath z * mirrorBath w * localPh x A z w := by
  simp only [localPh,reversed,of_apply]
  split
  · next h => rw [local_sign z w x h]
  · simp

def bathChange (e : I ≃ J) (K : ℕ) : Signed (Baths I K) (Baths J K) :=
  ⟨Equiv.arrowCongr e (Equiv.refl _),mirrorBath,mirror_sq⟩

omit [Fintype J] [DecidableEq J] [DecidableEq I] in
theorem bathChange_at (e : I ≃ J) (z : Baths I K) (x : I) :
    (bathChange e K).perm z (e x) = z x := by simp [bathChange]

theorem relocate_ph (e : I ≃ J) (x : I) (A : Sq (Ph K)) :
    (bathChange e K).push (localPh x A) = localPh (e x) (reversed A) := by
  apply (bathChange e K).ext
  intro z w
  let F := (bathChange e K).perm
  have hi : (∀ y, y ≠ e x → F z y = F w y) ↔ ∀ y, y ≠ x → z y = w y := by
    constructor
    · intro h y hy
      simpa only [F,bathChange_at] using h (e y) (e.injective.ne hy)
    · intro h y
      obtain ⟨u,rfl⟩ := e.surjective y
      simp only [F,bathChange_at,ne_eq,e.injective.eq_iff]
      exact h u
  change (bathChange e K).conjugate _ _ _ = _
  rw [Signed.entry]
  change mirrorBath z * mirrorBath w * localPh x A z w =
    localPh (e x) (reversed A) (F z) (F w)
  rw [← parity_local]
  simp only [localPh,of_apply,hi,F,bathChange_at]

variable {E D : Type} [Fintype E] [Fintype D] [DecidableEq E] [DecidableEq D]

def crossed (S : Signed E D) (P : Signed I J) : Signed (E × I) (D × J) where
  perm := S.perm.prodCongr P.perm
  phase := fun p => S.phase p.1 * P.phase p.2
  sq := by intro p; rw [mul_mul_mul_comm,S.sq,P.sq,mul_one]

theorem crossed_push (S : Signed E D) (P : Signed I J) (A : Sq E) (B : Sq I) :
    (crossed S P).push (A ⊗ₖ B) = S.push A ⊗ₖ P.push B := by
  apply (crossed S P).ext
  rintro ⟨i,x⟩ ⟨j,y⟩
  change (crossed S P).conjugate _ _ _ =
    (S.conjugate A ⊗ₖ P.conjugate B) (S.perm i,P.perm x) (S.perm j,P.perm y)
  rw [Signed.entry,kronecker_apply,kronecker_apply,Signed.entry,Signed.entry]
  simp only [crossed]; ring

end HHM
