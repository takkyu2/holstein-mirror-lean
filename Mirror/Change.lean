module

public import Mirror.Bath
public import Mirror.PairSigns
public import Plaquette.Relocation
public import Plaquette.Paths
import Mathlib.Tactic.Module

/-! A signed permutation of the entire finite section implements
particle-hole and reversal of the oscillator coordinate. -/
@[expose] public section
noncomputable section
open Finset Matrix Plaquette Plaquette.Tensor Plaquette.Mirror
open scoped Kronecker
namespace HHM

variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]
    [DecidableEq I] [DecidableEq J] [DecidableEq D]
variable {K : ℕ}

theorem disjoint_ph {x y : I} (h : x ≠ y) (A B : Sq (Ph K)) (z w : Baths I K) :
    (localPh x A * localPh y B) z w =
      if ∀ a, a ≠ x → a ≠ y → z a = w a then A (z x) (w x) * B (z y) (w y) else 0 := by
  let v := Function.update z x (w x)
  have hx : v x = w x := Function.update_self ..
  have ha (a : I) (hne : a ≠ x) : v a = z a := Function.update_of_ne hne ..
  have hv : (∀ a, a ≠ y → v a = w a) ↔ ∀ a, a ≠ x → a ≠ y → z a = w a := by
    constructor
    · intro hp a h1 h2; rw [← ha _ h1,hp a h2]
    · intro hp a h2
      by_cases h1 : a = x
      · subst a; exact hx
      rw [ha _ h1,hp a h1 h2]
  rw [Matrix.mul_apply,sum_eq_single_of_mem v (mem_univ _)]
  · simp only [localPh,of_apply,hv,hx,ha _ h.symm,mul_ite,mul_zero]
    rw [ite_eq_left (show ∀ a, a ≠ x → z a = v a from fun a he => (ha _ he).symm)]
  intro a _ hn
  simp only [localPh,of_apply]
  split
  · next h1 =>
    split
    · next h2 =>
      exfalso
      apply hn; funext b
      by_cases hb : b = x
      · subst b; rw [hx,h2 x h]
      exact (h1 b hb).symm.trans (ha _ hb).symm
    · rw [mul_zero]
  · rw [zero_mul]

theorem ph_commute {x y : I} (h : x ≠ y) (A B : Sq (Ph K)) :
    localPh x A * localPh y B = localPh y B * localPh x A := by
  ext z w
  rw [disjoint_ph h,disjoint_ph h.symm]
  exact if_congr ⟨fun f a b c => f a c b,fun f a b c => f a c b⟩ (mul_comm _ _) rfl

theorem move_tensor (K : ℕ) (r : ℝ) (x y : I) :
    move K r x y =
      (∑ q : Bool, hop order (y,q) (x,q)) ⊗ₖ
      (localPh y (displacement K r) * localPh x (displacement K r)ᵀ) := by
  simp only [move,createW,← kroneckerMap_transpose,← mul_kronecker_mul,
    localPh_T,hop,Fintype.sum_bool,add_kronecker]

def joinSign (S : Signed I J) (T : Signed J D) : Signed I D where
  perm := S.perm.trans T.perm
  phase := fun i => S.phase i * T.phase (S.perm i)
  sq := by intro i; rw [mul_mul_mul_comm,S.sq,T.sq,mul_one]

theorem join_push (S : Signed I J) (T : Signed J D) (A : Sq I) :
    (joinSign S T).push A = T.push (S.push A) := by
  apply (joinSign S T).ext
  intro i j
  change (joinSign S T).conjugate _ _ _ =
    T.conjugate (S.conjugate A) (T.perm (S.perm i)) (T.perm (S.perm j))
  rw [Signed.entry,Signed.entry,Signed.entry]
  simp only [joinSign]; ring

variable (e : I ≃ J) (u : Signs I)

def spinIso (e : I ≃ J) : Spin I ≃ Spin J := e.prodCongr (.refl _)
def spinSign (u : Signs I) : Signs (Spin I) := ⟨fun v => u.val v.1, fun v => u.sq v.1⟩

def invert (K : ℕ) : Signed (States I K) (States J K) :=
  crossed (joinSign (holes (spinSign u)) (Wedge.change (spinIso e) order order)) (bathChange e K)

theorem invert_tensor (A : Op (Spin I)) (B : Sq (Baths I K)) :
    (invert e u K).push (A ⊗ₖ B) =
    relocate (spinSign u) (spinIso e) A ⊗ₖ (bathChange e K).push B := by
  rw [invert,crossed_push,join_push]; rfl

theorem invert_site (K : ℕ) (ω : ℝ) (x : I) :
    (invert e u K).push (siteHam K ω x) = siteHam K ω (e x) := by
  simp only [siteHam,oscillator,oddSite,map_add,map_smul,invert_tensor,map_one,relocate_hub,
    relocate_ph,parity_level]
  rfl

theorem invert_charge (K : ℕ) (x : I) :
    (invert e u K).push (charge K x) = -charge K (e x) := by
  simp only [charge,invert_tensor,map_one,map_sub,map_add,relocate_occ]
  rw [← Surface.neg_kronecker]
  congr 1
  change 1 - number (e x,false) + (1 - number (e x,true)) - 1 =
    -(number (e x,false) + number (e x,true) - 1)
  abel

theorem invert_move (K : ℕ) (r : ℝ) {x y : I} (h : x ≠ y) :
    (invert e u K).push (move K r x y) =
      (-(u.val x * u.val y)) • move K r (e y) (e x) := by
  have hn (q : Bool) : (y,q) ≠ (x,q) := by simp [h.symm]
  rw [move_tensor,move_tensor,invert_tensor]
  simp only [map_mul,map_sum,fun q => relocate_link (spinSign u) (spinIso e) (hn q),
    relocate_ph,parity_disp,disp_T,neg_neg]
  simp only [spinSign,← Finset.smul_sum,smul_kronecker]
  rw [ph_commute (e.injective.ne h.symm),mul_comm (u.val y)]
  rfl

theorem invert_bond (K : ℕ) (r : ℝ) {x y : I} (h : x ≠ y) :
    (invert e u K).push (bond K r x y) =
      (-(u.val x * u.val y)) • bond K r (e x) (e y) := by
  rw [bond,bond,map_add,invert_move e u K r h,invert_move e u K r h.symm,
    mul_comm (u.val y),add_comm,smul_add]

end HHM
