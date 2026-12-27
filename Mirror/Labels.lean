module

public import Mirror.Contact
public import Plaquette.BlockBudget
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A product bound on an arbitrary, possibly coinciding, set of labels. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Surface
open scoped Kronecker
namespace HHM.Wind
set_option synthInstance.maxSize 8192

open Plaquette.Mirror Plaquette.Lattice.Time
open scoped Matrix.Norms.Operator
variable {I J T : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] {l : List T} {β δ : ℝ}
    {F : J → Test.Tag T → Sq I} {a : J → Test.Tag T → ℝ}

theorem budget (H : Sq I) (o : J → ℕ) (hb : l.length*δ ≤ β) (hd : 0 ≤ δ)
    (hf : ∀ i u, Estimate H 0 (a i u) (F i u)) (v : List (Test.Tag T)) :
    Envelope H (v.map (Test.width l β δ)).sum (fun i => (v.map (a i)).sum)
      (jets (Test.evolve H l β δ) o F v) := by
  induction v with
  | nil => simpa only [jets,List.map_nil,List.sum_nil] using (origin_bound (ι := J) H)
  | cons u v ih =>
    have hp (i : J) : 0 ≤ (v.map (a i)).sum := by
      refine List.sum_nonneg fun t ht => ?_
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
      exact (hf i j).nonneg
    have ht := ih.block hp o (fun i => hf i u) (Test.legal _ hb hd u)
    simp only [List.map_cons,List.sum_cons,jets,Test.evolve]
    simpa only [add_comm (a _ u)] using! ht

theorem labelled [DecidableEq T] {H : Sq I} (hH : H.IsSymm) (o : J → ℕ)
    (hl : l.Nodup) (ha : ∀ v, v ∈ l) (hb : l.length*δ ≤ β) (hd : 0 ≤ δ)
    (b : ℝ) (hc : ∀ i, ∃ x : T, ∀ v, Word.Leads (F i v) (if v = some x then b else 0)) :
    |(jets (Test.evolve H l β δ) o F (Test.ribbon l) univ).trace| ≤
      b ^ Fintype.card J * partition H β := by
  choose f hf using hc
  have ht := (budget H o hb hd (fun i v => (hf i v).mark H) (Test.ribbon l) univ).trace hH
  have h₁ (i : J) := Word.single_fee _ (Test.ticks l hl) (some (f i)) (by simp [Test.ribbon,ha]) b
  simpa only [Word.time_total,h₁,prod_const,card_univ] using ht

end HHM.Wind
