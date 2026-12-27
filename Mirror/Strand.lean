module

public import Plaquette.Laws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An abstract estimate for products with partial single-occupation marks.
Only a mismatch of marks across a time slice is expanded. The order measure
is the number of sites still available for such refinements. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator

namespace HHM.Strand

structure Piece (T B : Type) where
  op : Sq B
  left : Finset T
  right : Finset T
  cost : ℝ
  fuel : ℕ

variable {T B : Type} [Fintype B] [DecidableEq B]

def total (w : T → ℝ) (s : Finset T) := ∑ t ∈ s, w t

def Test (book : Piece T B → Prop) (k : ℕ) (M : Sq B) (c : ℝ) :=
  ∀ A D : Sq B, ∀ u : ℝ, 0 ≤ u →
    (∀ b, book b → b.fuel < k → ‖A * b.op * D‖ ≤ u * b.cost) →
    ‖A * M * D‖ ≤ u * c

structure Rules (P : T → Sq B) (w : T → ℝ) (q : ℝ)
    (book : Piece T B → Prop) : Prop where
  pos : ∀ a, book a → 0 ≤ a.cost
  balance : ∀ a, book a → total w a.left = total w a.right
  bound : ∀ a, book a → total w a.left = q → ‖a.op‖ ≤ a.cost
  hasL : ∀ a, book a → ∀ x ∈ a.left, P x * a.op = a.op
  hasR : ∀ a, book a → ∀ x ∈ a.right, a.op * P x = a.op
  addL : ∀ a, book a → ∀ x ∉ a.left, Test book a.fuel (P x * a.op) a.cost
  addR : ∀ a, book a → ∀ x ∉ a.right, Test book a.fuel (a.op * P x) a.cost

variable {P : T → Sq B} {w : T → ℝ} {q : ℝ} {book : Piece T B → Prop}

def value (l : List (Piece T B)) := (l.map Piece.op).prod
def price (l : List (Piece T B)) := (l.map Piece.cost).prod
def fuel (l : List (Piece T B)) := (l.map Piece.fuel).sum
def legal (book : Piece T B → Prop) (l : List (Piece T B)) := ∀ a ∈ l, book a

theorem price_nonneg (r : Rules P w q book) {l : List (Piece T B)} (hl : legal book l) :
    0 ≤ price l := by
  apply List.prod_nonneg
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact r.pos a (hl a ha)

omit [Fintype B] [DecidableEq B] in
theorem split_chain (w : T → ℝ) (q : ℝ) (s : Finset T) (hs : total w s = q)
    (l : List (Piece T B)) (hl : ∀ a ∈ l, total w a.left = total w a.right) :
    (∀ a ∈ l, total w a.left = q) ∨
    (∃ a b, l = a :: b ∧ s ≠ a.left) ∨
    (∃ a b c d, l = a ++ b :: c :: d ∧ b.right ≠ c.left) := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    by_cases h : s = a.left
    · subst s
      obtain hh | ⟨b,c,rfl,hb⟩ | ⟨b,c,d,e,hb,hd⟩ :=
        ih a.right ((hl a (by simp)).symm.trans hs)
          (fun b hb => hl b (List.mem_cons_of_mem _ hb))
      · left; simpa using And.intro hs hh
      · exact Or.inr (Or.inr ⟨[],a,b,c,rfl,hb⟩)
      · exact Or.inr (Or.inr ⟨a::b,c,d,e,by rw [hb]; rfl,hd⟩)
    exact Or.inr (Or.inl ⟨a,l,rfl,h⟩)

theorem mismatch {s t : Finset T} (h : s ≠ t) :
    (∃ x ∈ s, x ∉ t) ∨ ∃ x ∈ t, x ∉ s := by
  by_contra! hn
  exact h (Finset.ext fun x => ⟨hn.1 x,hn.2 x⟩)

theorem product_bound [Nonempty B] (r : Rules P w q book) (s : Finset T) (hs : total w s = q)
    (A : Sq B) (ha : ‖A‖ ≤ 1) (hp : ∀ x ∈ s, A * P x = A)
    (hz : ∀ x ∉ s, A * P x = 0) (l : List (Piece T B)) (hl : legal book l) :
    ‖A * value l‖ ≤ price l := by
  induction h : fuel l using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    have repl (u v : List (Piece T B)) (a : Piece T B) (e : l = u ++ a :: v)
        (M : Sq B) (hm : Test book a.fuel M a.cost)
        (eq : A * value l = A * value u * M * value v) : ‖A * value l‖ ≤ price l := by
      subst l
      simp only [legal,List.forall_mem_append,List.forall_mem_cons] at hl
      rw [eq,show price (u ++ a :: v) = price u * price v * a.cost by
        simp only [price,List.map_append,List.map_cons,List.prod_append,List.prod_cons]; ring]
      apply hm _ _ _ (mul_nonneg (price_nonneg r hl.1) (price_nonneg r hl.2.2))
      intro b hb hlt
      have h' : fuel (u ++ b :: v) < n := by
        rw [← h]
        simp only [fuel,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
        omega
      have hh := ih _ h' (u ++ b :: v) (by
        simp only [legal,List.forall_mem_append,List.forall_mem_cons]
        exact ⟨hl.1,hb,hl.2.2⟩) rfl
      simp only [value,price,List.map_append,List.map_cons,List.prod_append,List.prod_cons,
        Matrix.mul_assoc] at hh ⊢
      exact hh.trans_eq (by ring)
    rcases split_chain w q s hs l (fun b hb => r.balance b (hl b hb)) with
        all | ⟨a,b,hab,hne⟩ | ⟨a,b,c,d,hab,hne⟩
    · have hh : ‖value l‖ ≤ price l := by
        clear ih repl h
        induction l with
        | nil => simp [value,price]
        | cons a l ih =>
          simpa only [value,price,List.map_cons,List.prod_cons] using
            product_le (r.bound a (hl a (by simp)) (all a (by simp)))
              (ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
                (fun b hb => all b (List.mem_cons_of_mem _ hb)))
      exact (product_le ha hh).trans_eq (one_mul _)
    · have hA := hl a (by simp [hab])
      rcases mismatch hne with ⟨x,hx,hn⟩ | ⟨x,hx,hn⟩
      · refine repl [] b a hab _ (r.addL a hA x hn) ?_
        simp only [hab,value,List.map_cons,List.prod_cons,List.map_nil,List.prod_nil,
          Matrix.mul_one,← Matrix.mul_assoc,hp x hx]
      have he : A * a.op = 0 := by
        rw [← r.hasL a hA x hx,← Matrix.mul_assoc,hz x hn,zero_mul]
      rw [hab,value,List.map_cons,List.prod_cons,← Matrix.mul_assoc,he,zero_mul,norm_zero]
      exact price_nonneg r (hab ▸ hl)
    have hB := hl b (by simp [hab])
    have hC := hl c (by simp [hab])
    rcases mismatch hne with ⟨x,hx,hn⟩ | ⟨x,hx,hn⟩
    · refine repl (a ++ [b]) d c (by rw [hab]; simp) _ (r.addL c hC x hn) ?_
      simp only [hab,value,List.map_append,List.map_cons,List.prod_append,List.prod_cons,
        List.map_nil,List.prod_nil,mul_one,Matrix.mul_assoc]
      rw [← Matrix.mul_assoc b.op (P x), r.hasR b hB x hx]
    refine repl a (c::d) b hab _ (r.addR b hB x hn) ?_
    simp only [hab,value,List.map_append,List.map_cons,List.prod_append,List.prod_cons,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P x),r.hasL c hC x hx]

end HHM.Strand
