module

public import Mirror.Parameters
public import Mirror.Residue
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite support of each spatial smearing is independent of the size of the torus. Its weight on any fixed finite set vanishes with degree. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Mirror Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open Filter Topology
namespace HHM.Ground
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r g γ ξ β : ℝ}

open Walk
variable {l N : ℕ}

def grow (s : Finset (Point 2)) := s ∪
  (univ.biUnion fun i : Fin 2 =>
    s.image (fun z => unit i + z) ∪ s.image (fun z => z - unit i))

def patch : ℕ → Finset (Point 2)
  | 0 => {0}
  | k+1 => grow (patch k)

theorem patch_mono : Monotone patch :=
  monotone_nat_of_le_succ fun _ => subset_union_left

theorem walk_ends (x y : Board d) (l : ℕ) (h : (P d ^ l) x y ≠ 0) :
    ∃ z ∈ patch l, y = x + red d z := by
  induction l generalizing x with
  | zero =>
    have he : x = y := by by_contra hn; simp [hn] at h
    exact ⟨0,by simp [patch],by simp [he]⟩
  | succ l ih =>
    by_contra hn
    have hp (i : Fin 2) : (P d ^ l) (step i x) y = 0 := by
      by_contra he
      obtain ⟨z,hz,rfl⟩ := ih _ he
      refine hn ⟨unit i + z,mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,
        mem_union_left _ (mem_image_of_mem _ hz)⟩),?_⟩
      rw [map_add,← add_assoc,to_step]
    have hm (i : Fin 2) : (P d ^ l) (previous i x) y = 0 := by
      by_contra he
      obtain ⟨z,hz,rfl⟩ := ih _ he
      refine hn ⟨z - unit i,mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,
        mem_union_right _ (mem_image_of_mem _ hz)⟩),?_⟩
      rw [map_sub,← to_prev]; abel
    simp [walk_step,hp,hm] at h

theorem near (x y : Board d) (h : residue d N x y ≠ 0) :
    ∃ z ∈ patch (2*N+1), y = x + red d z := by
  by_contra hn
  apply h
  simp only [residue,cloud,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine sum_eq_zero fun l hl => mul_eq_zero_of_right _ ?_
  by_contra he
  obtain ⟨z,hz,hy⟩ := walk_ends x y (l+1) he
  exact hn ⟨z,patch_mono (mem_range.mp hl) hz,hy⟩

theorem avoid {X : Type} [Fintype X] [DecidableEq X] (S : Finset X)
    {p f : X → ℝ} (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    {ε : ℝ} (he : ∀ x, p x ≤ ε) (hc : S.card*ε ≤ 0.0002)
    (hf : ∀ x, f x ≤ 1) (hl : ∀ x, p x ≠ 0 → x ∉ S → f x ≤ 0.0033) :
    ∑ x, p x * f x ≤ 0.0035 := by
  have hh : (∑ x ∈ S, ε) = S.card*ε := by rw [sum_const,nsmul_eq_mul]
  have hj (x : X) :
      p x * f x ≤ p x * 0.0033 + (if x ∈ S then ε else 0) := by
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx]
      exact (mul_le_of_le_one_right (hp x) (hf x)).trans
        ((he x).trans (le_add_of_nonneg_left (mul_nonneg (hp x) (by norm_num))))
    rw [ite_eq_right hx,add_zero]
    by_cases hz : p x = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_left (hl x hz hx) (hp x)
  refine (sum_le_sum (fun x _ => hj x)).trans ?_
  rw [sum_add_distrib,← Finset.sum_mul,h1,← sum_filter,filter_mem_eq_inter,univ_inter,hh]
  linarith

theorem degree_for (b : ℕ) :
    ∃ (N : ℕ) (ε : ℝ), 0 ≤ ε ∧ b*ε ≤ 0.0002 ∧ 1 ≤ (3*(N:ℝ)+1)*ε^2 := by
  let ε : ℝ := 0.0002 / ((b:ℝ)+1)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε^2)
  refine ⟨N,ε,he.le,?_,?_⟩
  · unfold ε
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
  have hh := (div_lt_iff₀ (by positivity)).mp hN
  linarith only [hh,mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (sq_nonneg ε),sq_nonneg ε]

end HHM.Ground
