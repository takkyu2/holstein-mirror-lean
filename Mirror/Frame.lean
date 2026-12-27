module

public import Mirror.Stripe
import Mathlib.Tactic.FinCases

/-! Exact four-label traces for distinct windows in either time order. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Mirror Plaquette.Surface
open Plaquette.Local Plaquette.Lattice.Time
open scoped Matrix.Norms.Operator
namespace HHM.Test
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
variable {I X : Type} [Fintype I] [DecidableEq I] {m N P K : ℕ}

def strips (P : ℕ) (l : List (Fin N)) := (l.map (stripe P)).flatten

theorem steps : ribbon (train N P) = none :: strips P (List.ofFn (id : Fin N → Fin N)) := by
  simp only [ribbon,train,List.map_flatten,List.map_ofFn,Function.comp_def,strips,id_eq,stripe]

theorem step_length (l : List (Fin N)) : (strips P l).length = l.length * P := by
  simp [strips,List.length_flatten,Function.comp_def,stripe,row]

variable (H : Sq (States I K)) (β δ r : ℝ) (σ : X → Fin m → I) (x y : X) (i j : Fin N)

theorem away (a : Ink P) (k : Fin N) (hk : i ≠ k) (s : Bool) (t : Tag (Tick N P))
    (ht : t ∈ stripe P k) : code σ K r (stamp x i a) s t = 0 := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  rw [row_at] at hu
  cases s <;> simp [code,stamp,slot] <;> rintro rfl <;> exact (hk hu.symm).elim

theorem without (a : Ink P) (l : List (Fin N)) (hl : i ∉ l)
    (w : List (Tag (Tick N P))) (hw : ∀ t ∈ w, t = none ∨ t ∈ strips P l) :
    ∀ t ∈ w, ∀ s, code σ K r (stamp x i a) s t = 0 := by
  intro t ht s
  rcases hw _ ht with rfl|h
  · simp [code]
  obtain ⟨v,hv,ht⟩ := List.mem_flatten.mp h
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
  exact away r σ x i a k (fun he => hl (he ▸ hk)) s t ht

def crossed {α : Type} (s : Bool) (A B : α) := if s then B else A

theorem outside (a b : Ink P) (s : Bool) (l : List (Fin N)) (hl : i ∉ l ∧ j ∉ l)
    (w : List (Tag (Tick N P))) (hw : ∀ t ∈ w, t = none ∨ t ∈ strips P l) :
    let A := code σ K r (stamp x i a)
    let B := code σ K r (stamp y j b)
    ∀ t ∈ w, ∀ k, four (crossed s A B) (crossed s B A) k t = 0 := by
  intro A B t ht k
  have h₁ : ∀ k, A k t = 0 := without r σ x i a l hl.1 w hw t ht
  have h₂ : ∀ k, B k t = 0 := without r σ y j b l hl.2 w hw t ht
  cases s <;> fin_cases k <;> simp [crossed,four,h₁,h₂]

def around {J : Type} [Fintype J] [DecidableEq J] (H : Sq J) (β t : ℝ) (A B : Sq J) :=
  (heat H (β-t-span) * A * heat H (t-span) * B).trace / partition H β

theorem place_rows (h : i < j) (hd : P * δ = span) (a b : Ink P) (s : Bool) :
    entry H (train N P) β δ r σ (crossed s (stamp x i a) (stamp y j b))
      (crossed s (stamp y j b) (stamp x i a)) =
    around H β (Lag.delay span i j) (parcel H β δ r σ x i a) (parcel H β δ r σ y j b) := by
  obtain ⟨l,v,u,he,hl,hv,hu,al,av,au⟩ := Word.slices i j h
  have hr : ribbon (train N P) = (none :: strips P l) ++
      (stripe P i ++ (strips P v ++ (stripe P j ++ strips P u))) := by
    rw [steps,he]
    simp only [strips,List.map_append,List.flatten_append,List.map_cons,List.flatten_cons,
      List.cons_append]
  let F := evolve H (train N P) β δ
  let A := code σ K r (stamp x i a)
  let B := code σ K r (stamp y j b)
  have ec (c e : Mark X (Tick N P)) :
      code σ K r (crossed s c e) = crossed s (code σ K r c) (code σ K r e) := by
    cases s <;> rfl
  have ea : (if s then crossed s B A else crossed s A B) = A := by cases s <;> rfl
  have eb : (if !s then crossed s B A else crossed s A B) = B := by cases s <;> rfl
  have hf (w : List (Fin N)) : bareProduct F (strips P w) = heat H (w.length*span) := by
    rw [free,← hd,← mul_assoc,← Nat.cast_mul,← step_length]
    have hm (t : Tag (Tick N P)) (ht : t ∈ strips P w) :
        width (train N P) β δ t = δ := by
      obtain ⟨c,hc,ht⟩ := List.mem_flatten.mp ht
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hc
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
      rfl
    rw [List.map_congr_left hm]; simp
  have hg : bareProduct F (none :: strips P l) =
      heat H (β-N*span+l.length*span) := by
    rw [bareProduct,hf,heat_add]; congr 1
    simp only [F,evolve,width,train_length,Nat.cast_mul,mul_assoc,hd,heat]
  have ht := times h span_pos.le
  simp only [ages] at ht
  have ha : Lag.delay span i j = ((j.val-i.val:ℕ):ℝ)*span := by
    simp [Lag.delay,gapBins,Nat.sub_eq_zero_of_le h.le]
  rw [entry,ec,ec,quartet,hr,
    jets_before _ _ _ _ _ (outside r σ x y i j a b s l al _ (fun _ ht => List.mem_cons.mp ht)),
    Word.two_rows _ _ _ _ _ _ _
      (outside r σ x y i j a b s v av _ (fun _ ht => .inr ht))
      (outside r σ x y i j a b s u au _ (fun _ ht => .inr ht)) s
      (by rw [ea]; exact away r σ x i a j h.ne) (by rw [eb]; exact away r σ y j b i h.ne'),
    ea,eb,hg,hf,hf,Word.merge_ends,ha,hl,hv,hu]
  rw [show ((N-j.val-1:ℕ):ℝ)*span + (β-N*span+i.val*span) =
      β-((j.val-i.val:ℕ):ℝ)*span-span by linarith only [ht.2.2.2.1,ht.2.2.2.2],
    show ((j.val-i.val-1:ℕ):ℝ)*span = ((j.val-i.val:ℕ):ℝ)*span-span by
      linarith only [ht.2.2.2.2]]
  rfl

end HHM.Test
