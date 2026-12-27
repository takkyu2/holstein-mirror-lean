module

public import Mirror.Strand
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A transition has already been resolved if its remaining unmarked sites are spectators. These sites can be exposed without expanding a second hopping term. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator

namespace HHM.Strand
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {T B : Type} [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]

def pin (f : B → Finset T) (x : T) : Sq B := diagonal fun v => if x ∈ f v then 1 else 0

omit [Fintype T] in
theorem pin_proj (f : B → Finset T) (x : T) : Projection (pin f x) := by
  refine ⟨diagonal_transpose _,?_⟩
  rw [pin,diagonal_mul_diagonal]
  congr 1; funext i; split <;> simp

omit [Fintype T] in
theorem pin_left {f : B → Finset T} {x : T} {M : Sq B}
    (h : ∀ i j, M i j ≠ 0 → x ∈ f i) : pin f x * M = M := by
  ext i j
  by_cases e : M i j = 0
  · simp [pin,e]
  simp [pin,h i j e]

omit [Fintype T] in
theorem pin_right {f : B → Finset T} {x : T} {M : Sq B}
    (h : ∀ i j, M i j ≠ 0 → x ∈ f j) : M * pin f x = M := by
  ext i j
  by_cases e : M i j = 0
  · simp [pin,e]
  simp [pin,h i j e]

def flipPiece (a : Piece T B) : Piece T B := ⟨a.opᵀ,a.right,a.left,a.cost,a.fuel⟩

variable {book : Piece T B → Prop} {f : B → Finset T} {w : T → ℝ} {a : Piece T B}

omit [Fintype T] [DecidableEq T] in
theorem Test.tr {n : ℕ} {M : Sq B} {c : ℝ} (h : Test book n M c)
    (hf : ∀ b, book b → book (flipPiece b)) : Test book n Mᵀ c := by
  intro A D u hu hh
  rw [← norm_tr,transpose_mul,transpose_mul,transpose_transpose,← Matrix.mul_assoc]
  apply h _ _ _ hu
  intro b hb hl
  have he := hh (flipPiece b) (hf _ hb) hl
  rw [← norm_tr,transpose_mul,transpose_mul] at he
  simpa only [flipPiece,transpose_transpose,Matrix.mul_assoc] using he

omit [Fintype T] [DecidableEq T] in
theorem zero_test {n : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    Test book n 0 c := by
  intro A D u hu _
  simpa using mul_nonneg hu hc

omit [Fintype T] [DecidableEq T] in
theorem Test.hit {n : ℕ} (ha : book a) (hn : a.fuel < n) :
    Test book n a.op a.cost := fun _ _ _ _ hh => hh a ha hn

def reserve (l r : Finset T) := 2 * Fintype.card T - (l.card+r.card)

structure Passive (f : B → Finset T) (w : T → ℝ) (a : Piece T B) : Prop where
  balance : total w a.left = total w a.right
  bound : ‖a.op‖ ≤ a.cost
  rank : a.fuel = reserve a.left a.right
  marked : ∀ i j, a.op i j ≠ 0 → a.left ⊆ f i ∧ a.right ⊆ f j ∧
    ∀ x, (x ∈ f i ∧ x ∉ a.left) ↔ (x ∈ f j ∧ x ∉ a.right)

namespace Passive
variable (ha : Passive f w a)
include ha

omit [DecidableEq T] in
theorem tr : Passive f w (flipPiece a) where
  balance := ha.balance.symm
  bound := (norm_tr _).le.trans ha.bound
  rank := by simp only [flipPiece,ha.rank,reserve,add_comm]
  marked := by
    intro i j h
    obtain ⟨hl,hr,he⟩ := ha.marked j i h
    exact ⟨hr,hl,fun x => (he x).symm⟩

theorem left (x : T) (hx : x ∈ a.left) : pin f x * a.op = a.op :=
  pin_left fun i j h => (ha.marked i j h).1 hx

theorem right (x : T) (hx : x ∈ a.right) : a.op * pin f x = a.op :=
  pin_right fun i j h => (ha.marked i j h).2.1 hx

theorem refineL (hb : ∀ b, Passive f w b → book b) (x : T) (hx : x ∉ a.left) :
    Test book a.fuel (pin f x * a.op) a.cost := by
  by_cases h : pin f x * a.op = 0
  · rw [h]; exact zero_test ((norm_nonneg _).trans ha.bound)
  have he (i j : B) (hij : (pin f x * a.op) i j ≠ 0) : a.op i j ≠ 0 ∧ x ∈ f i := by
    rw [pin,diagonal_mul] at hij
    split at hij
    · exact ⟨by simpa using hij,by assumption⟩
    simp at hij
  have hr : x ∉ a.right := by
    obtain ⟨i,j,hij⟩ : ∃ i j, (pin f x * a.op) i j ≠ 0 := by
      by_contra! hn
      exact h (Matrix.ext hn)
    obtain ⟨hne,hx'⟩ := he i j hij
    exact ((ha.marked i j hne).2.2 x |>.mp ⟨hx',hx⟩).2
  let b : Piece T B := ⟨pin f x * a.op, insert x a.left, insert x a.right, a.cost,
    reserve (insert x a.left) (insert x a.right)⟩
  have hnew : Passive f w b := by
    refine ⟨?_,(product_le (short (pin_proj f x)) ha.bound).trans_eq (one_mul _),rfl,?_⟩
    · simp only [b,total,sum_insert hx,sum_insert hr]
      exact congrArg (w x + ·) ha.balance
    intro i j hij
    obtain ⟨hne,hx'⟩ := he i j hij
    obtain ⟨hl,hr',ht⟩ := ha.marked i j hne
    refine ⟨insert_subset hx' hl,insert_subset ((ht x).mp ⟨hx',hx⟩).1 hr',?_⟩
    intro y
    by_cases hy : y = x
    · simp [hy,b]
    simpa [b,hy] using ht y
  apply Test.hit (hb _ hnew)
  have h₁ := card_le_univ (insert x a.left)
  have h₂ := card_le_univ (insert x a.right)
  simp only [b,ha.rank,reserve,card_insert_of_notMem hx,card_insert_of_notMem hr] at *
  omega

theorem refineR (hb : ∀ b, Passive f w b → book b)
    (hf : ∀ b, book b → book (flipPiece b)) (x : T) (hx : x ∉ a.right) :
    Test book a.fuel (a.op * pin f x) a.cost := by
  have ht := (ha.tr.refineL hb x hx).tr hf
  simpa only [flipPiece,transpose_mul,transpose_transpose,(pin_proj f x).symm.eq] using ht

end Passive
end HHM.Strand
