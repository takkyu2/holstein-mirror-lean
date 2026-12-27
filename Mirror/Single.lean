module

public import Mirror.Marked
public import Mirror.Network
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Mark only sites with exactly one electron. The marks are diagonal in the displaced basis. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open scoped Kronecker
namespace HHM.Strand
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}

def flags (v : States I K) : Finset (Spin I) :=
  v.1.filter (fun z => (z.1,!z.2) ∉ v.1)

def polarity (x : Spin I) : ℝ := if x.2 then -1 else 1

def singleSpin (v : States I K) := total polarity (flags v)

def pick (q : Bool) : Fin 4 := if q then 2 else 1

def mark (K : ℕ) (x : Spin I) : Sq (States I K) :=
  pin flags x

def mask (K : ℕ) (s : Finset (Spin I)) : Sq (States I K) :=
  diagonal fun v => if s ⊆ flags v then 1 else 0

def Fresh (s : Finset (Spin I)) (i : I) := ∀ b, (i,b) ∉ s

omit [Fintype I] in
theorem flag_mem (v : States I K) (i : I) (b : Bool) :
    (i,b) ∈ flags v ↔ (i,b) ∈ v.1 ∧ (i,!b) ∉ v.1 := by simp [flags]

omit [Fintype I] in
theorem flags_exclude {v : States I K} {i : I} {b c : Bool}
    (h : (i,b) ∈ flags v) (h' : (i,c) ∈ flags v) : b = c := by
  have hp := (flag_mem ..).1 h
  have hq := (flag_mem ..).1 h'
  cases b <;> cases c <;> simp_all

theorem mark_tile (K : ℕ) (i : I) (b : Bool) :
    mark K (i,b) = tile i (pick b) (pick b) 1 := by
  have h : number (i,b) - number (i,b)*number (i,!b) = e i (pick b) (pick b) := by
    cases b <;> norm_num [pick,n_up,n_dn,Matrix.add_mul,Matrix.mul_add,e_mul]
  rw [tile_eq,← h,loc_one]
  ext ⟨v,t⟩ ⟨w,u⟩
  simp only [mark,pin,flag_mem,diagonal_apply,Prod.mk.injEq,kronecker_apply,
    Matrix.sub_apply,number,diagonal_mul,Matrix.one_apply]
  by_cases h : v = w <;> by_cases h' : t = u <;> simp [h,h']
  split_ifs <;> simp_all

theorem mask_proj (K : ℕ) (s : Finset (Spin I)) : Projection (mask K s) := by
  refine ⟨diagonal_transpose _,?_⟩
  rw [mask,diagonal_mul_diagonal]
  congr 1; funext i; split <;> simp

theorem mask_mem {s : Finset (Spin I)} {x : Spin I} (h : x ∈ s) :
    mark K x * mask K s = mask K s := by
  apply pin_left
  intro i j he
  by_contra hn
  have hm : ¬s ⊆ flags i := fun a => hn (a h)
  simp [mask,diagonal_apply,hm] at he

theorem mask_insert (K : ℕ) (s : Finset (Spin I)) (x : Spin I) :
    mask K (insert x s) = mark K x * mask K s := by
  rw [mask,mark,pin,mask,diagonal_mul_diagonal]
  congr 1; funext i; simp [insert_subset_iff]; split_ifs <;> simp_all

theorem mask_empty (K : ℕ) : mask K (∅ : Finset (Spin I)) = 1 := by
  simp [mask]

theorem mask_dead {s : Finset (Spin I)} {x : Spin I} (h : x ∉ s)
    (hn : ¬Fresh s x.1) : mask K (insert x s) = 0 := by
  obtain ⟨i,b⟩ := x
  unfold Fresh at hn
  push Not at hn
  obtain ⟨c,hc⟩ := hn
  ext v u
  have ht : ¬insert (i,b) s ⊆ flags v :=
    fun ha => h (by
      rw [flags_exclude (ha (mem_insert_self ..)) (ha (mem_insert_of_mem hc))]
      exact hc)
  simp [mask,diagonal_apply,ht]

theorem mark_pass {A : Sq (States I K)} {i : I} (h : Skip i A) (b : Bool) :
    Commute A (mark K (i,b)) := by rw [mark_tile]; exact h ..

theorem mask_pass {A : Sq (States I K)} {s : Finset (Spin I)}
    (h : ∀ x ∈ s, Commute A (mark K x)) : Commute A (mask K s) := by
  induction s using Finset.induction_on with
  | empty => rw [mask_empty]; exact Commute.one_right _
  | @insert x s _ ih =>
    rw [mask_insert]
    exact (h x (by simp)).mul_right (ih fun y hy => h y (mem_insert_of_mem hy))

omit [Fintype I] [DecidableEq I] in
theorem single_abs (s : Finset (Spin I)) : |total polarity s| ≤ s.card := by
  refine (abs_sum_le_sum_abs _ s).trans ?_
  simp [polarity,apply_ite abs]

end HHM.Strand
