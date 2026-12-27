module

public import Mirror.Sharp
import Mathlib.Tactic.Module

/-! Finite simple signed graphs used to count the local interactions
of the periodic crystal. Each unoriented link occurs exactly once. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM
open Atom

structure Net (I E : Type) [Fintype E] [DecidableEq I] where
  left : E → I
  right : E → I
  weight : E → ℝ
  price : ∀ e, |weight e| ≤ 4
  diff : ∀ e, left e ≠ right e
  simple : ∀ ⦃e f⦄, ({left e,right e} : Finset I) = {left f,right f} → e = f
  degree : ∀ i, (univ.filter (fun e => i = left e ∨ i = right e)).card ≤ 256

namespace Net
variable {I E : Type} [DecidableEq I] [Fintype E] (G : Net I E)

def ends (e : E) : Finset I := {G.left e,G.right e}
def starAt (i : I) : Finset E := univ.filter (fun e => i ∈ G.ends e)
def touch (s : Finset I) : Finset E := univ.filter (fun e => G.left e ∈ s ∨ G.right e ∈ s)

@[simp] theorem at_end (e : E) (i : I) : i ∈ G.ends e ↔ i = G.left e ∨ i = G.right e := by
  simp [ends]

@[simp] theorem in_star (e : E) (i : I) : e ∈ G.starAt i ↔ i ∈ G.ends e := by
  simp [starAt]

@[simp] theorem in_touch (e : E) (s : Finset I) :
    e ∈ G.touch s ↔ G.left e ∈ s ∨ G.right e ∈ s := by simp [touch]

@[simp] theorem ends_card (e : E) : (G.ends e).card = 2 := by simp [ends,G.diff]

theorem lone {e f : E} (h : e ≠ f) : ∃ i ∈ G.ends e, i ∉ G.ends f := by
  by_contra! hs
  exact h (G.simple (Finset.eq_of_subset_of_card_le (fun i hi => hs i hi)
    (by change (G.ends f).card ≤ (G.ends e).card; rw [G.ends_card,G.ends_card])))

theorem star_cap (i : I) : (G.starAt i).card ≤ 256 := by
  simpa only [starAt,at_end] using G.degree i

theorem touch_cap [DecidableEq E] (s : Finset I) : (G.touch s).card ≤ s.card * 256 := by
  have he : G.touch s = s.biUnion G.starAt := by
    ext e
    simp only [in_touch,mem_biUnion,in_star,at_end]
    constructor
    · rintro (h|h)
      · exact ⟨_,h,Or.inl rfl⟩
      · exact ⟨_,h,Or.inr rfl⟩
    · rintro ⟨i,hi,rfl|rfl⟩
      · exact Or.inl hi
      · exact Or.inr hi
  rw [he]
  refine Finset.card_biUnion_le.trans ?_
  simpa using (sum_le_sum fun i (_ : i ∈ s) => G.star_cap i)


variable [Fintype I] (K : ℕ) (ω r t : ℝ)

def T (e : E) := (-G.weight e) • bond K r (G.left e) (G.right e)
def base (K : ℕ) (ω : ℝ) (I : Type) [Fintype I] [DecidableEq I] := ∑ i : I, siteHam K ω i
def full := base K ω I + t • ∑ e, G.T K r e
def slit (i : I) := t • ∑ e ∈ G.starAt i, G.T K r e

theorem T_eq (e : E) : (G.T K r e)ᵀ = G.T K r e := by rw [T,transpose_smul,bond_T]

theorem T_norm (e : E) : ‖G.T K r e‖ ≤ 16 := by
  rw [T,norm_smul,Real.norm_eq_abs,abs_neg]
  exact (mul_le_mul (G.price e) (bond_short ..) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem slit_norm (i : I) : ‖G.slit K r t i‖ ≤ |t| * 4096 := by
  rw [slit,norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
  refine (norm_sum_le _ _).trans ((sum_le_sum fun e _ => G.T_norm K r e).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (show ((G.starAt i).card:ℝ) ≤ 256 by exact_mod_cast G.star_cap i)
    (by norm_num : (0:ℝ) ≤ 16)).trans (by norm_num)

theorem T_skip (e : E) {i : I} (h : i ∉ G.ends e) : Skip i (G.T K r e) := by
  rw [at_end,not_or] at h
  exact (off_bond h.1 h.2 _).scale _

theorem base_skip (i : I) : Skip i (base K ω I - siteHam K ω i) := by
  rw [base,← sum_erase_eq_sub (mem_univ i)]
  exact Skip.many _ _ fun j hj => off_site (mem_erase.mp hj).1.symm _

theorem remove (i : I) : ∃ R, Detached i ω (G.full K ω r t - G.slit K r t i) R := by
  classical
  let A := ∑ e ∈ univ \ G.starAt i, G.T K r e
  have ha : Skip i A := Skip.many _ _ (fun e he => G.T_skip K r e (i:=i)
    (fun h => (mem_sdiff.mp he).2 ((G.in_star ..).mpr h)))
  refine ⟨_,((base_skip K ω i).add (ha.scale t)),?_⟩
  have he : A = (∑ e, G.T K r e) - ∑ e ∈ G.starAt i, G.T K r e :=
    sum_sdiff_eq_sub (subset_univ _)
  rw [full,slit,he,smul_sub]
  abel

theorem clean (ht : |t| ≤ 10^(-50:ℤ)) (i : I) : Sliceable ω i (G.full K ω r t) := by
  obtain ⟨R,h⟩ := G.remove K ω r t i
  exact ⟨G.slit K r t i,R,(G.slit_norm K r t i).trans
    ((mul_le_mul_of_nonneg_right ht (by norm_num)).trans (by norm_num [allowance])),h⟩

end Net
end HHM
