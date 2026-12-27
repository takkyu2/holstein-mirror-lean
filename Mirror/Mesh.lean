module

public import Mirror.Arcs
public import Mirror.Network
import Mathlib.Tactic.Positivity

/-! Degrees and interaction norms for the concrete Euclidean lattice.
The bounds do not involve the period. -/
@[expose] public section
noncomputable section
open Finset Plaquette.Crystal
namespace HHM

structure Shape (n d m : ℕ) (γ ξ : ℝ) : Prop where
  dim : n ≤ 3
  box : 0 < d
  pos : 0 < m
  cap : m ≤ 32
  inner : γ ≤ 6
  small : |ξ| ≤ 1

namespace Arc
variable {n d m : ℕ} {γ ξ : ℝ}

def contact (z : Site n d m) (e : Arc n d m) : Bool × Option (Fin n) × Fin m :=
  if z = src e then (false,dir e,(dst e).2) else (true,dir e,(src e).2)

theorem degree (hn : n ≤ 3) (hm : m ≤ 32) (z : Site n d m) :
    (univ.filter (fun e => z = src e ∨ z = dst e)).card ≤ 256 := by
  have hc : (univ : Finset (Bool × Option (Fin n) × Fin m)).card ≤ 256 := by
    simp only [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_option,Fintype.card_fin]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.add_le_add_right hn 1) hm)
  refine le_trans (Finset.card_le_card_of_injOn (contact z) (fun _ _ => mem_univ _) ?_) hc
  intro e he f hf ht
  have ha := (mem_filter.mp he).2
  have hb := (mem_filter.mp hf).2
  unfold contact at ht
  split at ht <;> split at ht <;> simp only [Prod.mk.injEq,Bool.false_eq_true,
      Bool.true_eq_false,false_and,true_and] at ht
  · next he hf => exact by_start (he.symm.trans hf) ht.1 ht.2
  next he hf => exact by_end ((ha.resolve_left he).symm.trans (hb.resolve_left hf)) ht.1 ht.2

def strength (γ ξ : ℝ) : Arc n d m → ℝ
  | .inl (x,p) => inside 1 γ x p.val.1 p.val.2
  | .inr (i,x,a,b) => link 1 ξ i x a b

theorem sign_abs (r : ℕ) (x : Grid n d) : |symbol r x| = 1 := by
  rw [← Real.sqrt_sq_eq_abs,sq,symbol_sq,Real.sqrt_one]

theorem price (h : Shape n d m γ ξ) (e : Arc n d m) : |strength γ ξ e| ≤ 4 := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast h.pos
  have hp : (0:ℝ) < m := zero_lt_one.trans_le hm
  rcases e with ⟨x,p⟩|⟨i,x,a,b⟩
  · rw [strength,inside,ite_eq_right p.2.ne,mul_one,abs_mul,paint,sign_abs,one_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num,(div_le_iff₀ hp).mpr (by linarith [h.inner])⟩
  rw [strength,link,mul_one,abs_div,abs_mul,direction,sign_abs,one_mul,
    abs_of_nonneg (Real.sqrt_nonneg _),div_le_iff₀ (Real.sqrt_pos.2 hp)]
  have hh : 1 ≤ Real.sqrt m := by simpa using Real.sqrt_le_sqrt hm
  have hu : |channel ξ a b| ≤ 2 := by
    unfold channel
    split
    · exact (abs_add_le _ _).trans (by linarith [h.small,abs_one (α:=ℝ)])
    norm_num
  linarith

def net (h : Shape n d m γ ξ) : Net (Site n d m) (Arc n d m) where
  left := src
  right := dst
  weight := strength γ ξ
  price := price h
  diff := diff
  simple := fun ⦃_ _⦄ => simple h.box
  degree := degree h.dim h.cap

end Arc
end HHM
