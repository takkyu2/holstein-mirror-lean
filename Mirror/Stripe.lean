module

public import Mirror.Timeline
import Mathlib.Tactic.LinearCombination

/-! Exact signed decomposition of a pair in one window into two
single-fermion insertions in disjoint bins, in chronological order. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Mirror Plaquette.Surface
open Plaquette.Local Plaquette.Lattice.Time
open scoped Matrix.Norms.Operator
namespace HHM.Test
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 500000
variable {I X : Type} [Fintype I] [DecidableEq I] {m N P K : ℕ}

def stripe (P : ℕ) (i : Fin N) := (row P i).map some

def subindex (a : Ink P) (q : Bool) := if q then a.2.2 else a.2.1

theorem arranged {a : Ink P} (h : a.2.1 ≠ a.2.2) :
    ∃ q, subindex a q < subindex a (!q) ∧
      gapBins a.2.1.val a.2.2.val = (subindex a (!q)).val - (subindex a q).val := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨false,h,by simp [subindex,gapBins,Nat.sub_eq_zero_of_le h.le]⟩
  exact ⟨true,h,by simp [subindex,gapBins,Nat.sub_eq_zero_of_le h.le]⟩

def ages {i j : Fin P} (δ : ℝ) :=
  ((i.val:ℝ)*δ, (j.val-i.val-1:ℕ)*δ, (P-j.val-1:ℕ)*δ)

theorem times {i j : Fin P} (h : i < j) {δ : ℝ} (hd : 0 ≤ δ) :
    let a := ages (i:=i) (j:=j) δ
    0 ≤ a.1 ∧ 0 ≤ a.2.1 ∧ 0 ≤ a.2.2 ∧
    a.1 + δ + a.2.1 + δ + a.2.2 = P * δ ∧ a.2.1 + δ = (j.val-i.val:ℕ)*δ := by
  simp only [ages]
  have ha : 1 ≤ j.val - i.val := by omega
  have hb : 1 ≤ P - j.val := by omega
  rw [Nat.cast_sub ha,Nat.cast_sub hb,Nat.cast_sub (show i.val ≤ j.val from h.le),
    Nat.cast_sub j.isLt.le,Nat.cast_one]
  exact ⟨by positivity, mul_nonneg (by rw [sub_nonneg,le_sub_iff_add_le]; exact_mod_cast
      (show 1+i.val ≤ j.val by omega)) hd,
    mul_nonneg (by rw [sub_nonneg,le_sub_iff_add_le]; exact_mod_cast
      (show 1+j.val ≤ P by omega)) hd,by ring,by ring⟩

variable (H : Sq (States I K)) (β δ r : ℝ) (σ : X → Fin m → I) (x : X) (i : Fin N)

def parcel (a : Ink P) :=
  jets (evolve H (train N P) β δ) Bool.toNat (code σ K r (stamp x i a)) (stripe P i) univ

def col (K : ℕ) (r : ℝ) (σ : X → Fin m → I) (x : X) (p q : Bool) :=
  ∑ b, leg K r (σ x b) q p

theorem parcel_eq (a : Ink P) (q : Bool) (h : subindex a q < subindex a (!q)) :
    let t := ages (i:=subindex a q) (j:=subindex a (!q)) δ
    parcel H β δ r σ x i a = polarity q •
      Word.burst H δ t.1 t.2.1 t.2.2 (col K r σ x a.1 q) (col K r σ x a.1 (!q)) := by
  let z := subindex a q
  let w := subindex a (!q)
  let f (k : Fin P) := some (i,k)
  let G := code σ K r (stamp x i a)
  have hg (s : Bool) (k : Fin P) :
      G s (f k) = if k = subindex a s then col K r σ x a.1 s else 0 := by
    cases s <;> simp [G,f,code,stamp,subindex,slot,col]
  have idle (l : List (Fin P)) (hl : z ∉ l ∧ w ∉ l) :
      ∀ t ∈ l.map f, ∀ s, G s t = 0 := by
    intro t ht s
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
    rw [hg,ite_eq_right]
    rintro rfl
    have hh : s = q ∨ s = !q := by cases s <;> cases q <;> decide
    rcases hh with rfl|rfl
    · exact hl.1 hk
    exact hl.2 hk
  obtain ⟨l,b,y,he,hl,hb,hy,ul,ub,uy⟩ := Word.slices z w h
  have ha : stripe P i = l.map f ++ f z :: (b.map f ++ f w :: y.map f) := by
    simpa only [stripe,row,List.map_ofFn,Function.comp_def,id_eq,List.map_append,List.map_cons,f]
      using congrArg (List.map f) he
  have hv (u : List (Fin P)) : bareProduct (evolve H (train N P) β δ) (u.map f) =
      heat H (u.length * δ) := by
    rw [free]; simp [f,width,Function.comp_def]
  change jets _ _ G _ _ = _
  rw [ha,Word.two_bins _ H δ _ _ _ _ _ _ q (idle _ ul) (idle _ ub) (idle _ uy)
    (by rw [hg,ite_eq_right h.ne]) (by rw [hg,ite_eq_right h.ne']) rfl rfl,
    hv,hv,hv,hl,hb,hy,hg,hg,ite_eq_left rfl,ite_eq_left rfl]
  rfl

theorem burst_expand (p q : Bool) (l t u : ℝ) :
    Word.burst H δ l t u (col K r σ x p q) (col K r σ x p (!q)) =
    ∑ a, ∑ b, Word.burst H δ l t u (leg K r (σ x a) q p) (leg K r (σ x b) (!q) p) := by
  simp only [col,Word.burst,Word.pulse_sum,Finset.sum_mul,Finset.mul_sum]
  exact sum_comm

end HHM.Test
