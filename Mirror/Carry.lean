module

public import Mirror.Tags

/-! Transport all four labels of a thermal response. Under reflection
charge reverses, so the two mixed terms have negative sign. -/
@[expose] public section
noncomputable section
open Finset Matrix Plaquette Plaquette.Tensor Plaquette.Mirror Plaquette.Crystal
open Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open scoped Kronecker
namespace HHM
namespace Test
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
variable {n d m : ℕ} {I J T : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype T] [DecidableEq T]

def joinSide (P : Sq I) (b : Bool) (X : Sq I) : Sq (I × I) :=
  if b then P ⊗ₖ X else (X * P) ⊗ₖ 1

theorem side_sum {X : Type} [Fintype X] (P : Sq I) (b : Bool) (F : X → Sq I) :
    joinSide P b (∑ i, F i) = ∑ i, joinSide P b (F i) := by
  ext ⟨x,y⟩ ⟨z,w⟩
  cases b <;> simp only [joinSide,ite_true,Bool.false_eq_true,ite_false,Finset.sum_mul,
    kronecker_apply,Matrix.sum_apply,Finset.mul_sum]

theorem side_zero (P : Sq I) (b : Bool) : joinSide P b 0 = 0 := by
  cases b <;> simp [joinSide]

def factor (b p : Bool) (r : ℝ) := if b then r else polarity p

theorem factor_sq {r : ℝ} (hr : r*r = 1) (b p : Bool) :
    factor b p r * factor b p r = 1 := by
  cases b <;> cases p <;> simp [factor,polarity,hr]

theorem send_leg (e : I ⊕ I ≃ J) (u : Signs I) (K : ℕ) (r : ℝ) (x : I) (s p b : Bool) :
    leg K r (if b then R e x else L e x) s (xor b p) =
      factor b p (u.val x) • (assemble e u K).push (joinSide (grade I K) b (leg K r x s p)) := by
  cases b <;> cases p
  · change createW K r (L e x) s = (1:ℝ) • _
    rw [one_smul,← bringL e u]
    rfl
  · change (createW K r (L e x) s)ᵀ = (-1:ℝ) •
      (assemble e u K).push (((createW K r x s)ᵀ * grade I K) ⊗ₖ 1)
    have hp := odd_destroy K r x s
    rw [Grade,neg_one_smul] at hp
    rw [← bringL e u,← Signed.push_transpose,← kroneckerMap_transpose,transpose_one,
      transpose_mul,grade_T,hp,neg_kronecker,map_neg,neg_one_smul]
  · change (createW K r (R e x) s)ᵀ =
      u.val x • (assemble e u K).push (grade I K ⊗ₖ createW K r x s)
    rw [← bringR e u,← Signed.push_transpose,← kroneckerMap_transpose,grade_T,
      transpose_smul,transpose_transpose,kronecker_smul,map_smul]
  · change createW K r (R e x) s =
      u.val x • (assemble e u K).push (grade I K ⊗ₖ (createW K r x s)ᵀ)
    rw [← bringR e u,kronecker_smul,map_smul]

def site (x : Grid n d) (a : Fin m) := (x,a)
def seat {i : Fin n} (x : Half i d) (a : Fin m) := (x.1,x.2,a)

variable (i : Fin n) (o : Cycle d) (m K : ℕ) (ω r t γ ξ : ℝ)

omit [Fintype T] in
theorem track (b : Bool) (j : Mark (Half i d) T) :
    ∃ c : ℝ, c*c = 1 ∧ ∀ s u,
    code site K r (swing (cells i o) b j) s u =
      c • (Axis.foldBox i o m K).push (onSide (grade _ _) b (code (seat (m := m)) K r j) s u) := by
  rcases j with ⟨⟨k,y⟩,p,v,w⟩
  refine ⟨_,factor_sq (face_square i k y) b p,?_⟩
  intro s u
  change (if u = some (if s then w else v) then
      ∑ a, leg K r (cells i o b (k,y),a) s (xor b p) else 0) =
    _ • (Axis.foldBox i o m K).push (joinSide _ b
      (if u = some (if s then w else v) then ∑ a, leg K r (k,y,a) s p else 0))
  by_cases ht : u = some (if s then w else v)
  · rw [ite_eq_left ht,ite_eq_left ht,side_sum,map_sum,Finset.smul_sum]
    refine sum_congr rfl fun a _ => ?_
    have h := send_leg (layout i (Fin m) o) (Axis.signs i d m) K r (k,y,a) s p b
    cases b <;> exact h
  rw [ite_eq_right ht,ite_eq_right ht,side_zero,map_zero,smul_zero]

variable (l : List T) (β δ : ℝ) (w : T → T → ℝ)

abbrev board := Axis.sheet i o m K ω r t γ ξ (width l β δ)

omit [DecidableEq T] [Fintype T] in
theorem identical (he : Even d) (ht : 0 ≤ t) (hx : 0 ≤ ξ) (hb : l.length*δ ≤ β) (hd : 0 ≤ δ)
    (u : Tag T) :
    evolve (ham n d m K ω r t γ ξ) l β δ u =
      (Axis.foldBox i o m K).push ((board i o m K ω r t γ ξ l β δ).rate u) :=
  (Axis.reflection _ _ _ _ _ _ _ _ _ he ht hx _ (legal _ hb hd) _).symm

omit [Fintype T] in
theorem route (he : Even d) (ht : 0 ≤ t) (hx : 0 ≤ ξ) (hb : l.length*δ ≤ β) (hd : 0 ≤ δ)
    (j k : Mark (Half i d) T) (b c : Bool) :
    quartet (evolve (ham n d m K ω r t γ ξ) l β δ) (ribbon l)
      (code site K r (swing (cells i o) b j)) (code site K r (swing (cells i o) c k)) =
    quartet (board i o m K ω r t γ ξ l β δ).rate (ribbon l)
      (onSide (grade _ _) b (code (seat (m := m)) K r j)) (onSide (grade _ _) c (code (seat (m := m)) K r k)) := by
  obtain ⟨u,hu,hi⟩ := track i o m K r b j
  obtain ⟨v,hv,hj⟩ := track i o m K r c k
  exact (route_four _ (Axis.foldBox i o m K).traceR
    (identical _ _ _ _ _ _ _ _ _ _ _ _ he ht hx hb hd) (ribbon l)
    (fun _ => u) (fun _ => v) hi hj).trans (by rw [hu,hv,one_mul,one_mul])

theorem physical_eq (he : Even d) (ht : 0 ≤ t) (hx : 0 ≤ ξ) (hb : l.length*δ ≤ β) (hd : 0 ≤ δ)
    (f : Grid n d → ℝ) :
    raw (ham n d m K ω r t γ ξ) l β δ r site w f =
      (board i o m K ω r t γ ξ l β δ).responseForm (ribbon l) (code (seat (m := m)) K r)
        (weight w (f ∘ cells i o false)) (weight w (f ∘ cells i o true)) (grade _ _) := by
  unfold raw
  rw [split_charge (divides_index (divide_cells i o)) (weight w (f ∘ cells i o false))
    (weight w (f ∘ cells i o true)) _ (fun b j =>
      (weight_swing w f (cells i o) b j).trans (by cases b <;> rfl))]
  unfold Surface.Slice.responseForm
  refine congrArg (fun A =>
    quadSum A (weight w (f ∘ cells i o false)) (weight w (f ∘ cells i o true))) ?_
  funext j k b c
  exact route _ _ _ _ _ _ _ _ _ _ _ _ he ht hx hb hd j k b c


theorem turn (he : Even d) (ht : 0 ≤ t) (hx : 0 ≤ ξ) (hb : l.length*δ ≤ β) (hd : 0 ≤ δ)
    (f g : Grid n d → ℝ) (h₁ : f ∘ cells i o false = g ∘ cells i o true)
    (h₂ : f ∘ cells i o true = g ∘ cells i o false) :
    observe (ham n d m K ω r t γ ξ) l β δ r site w f =
    observe (ham n d m K ω r t γ ξ) l β δ r site w g := by
  have hs := physical_eq i o m K ω r t γ ξ l β δ w he ht hx hb hd
  rw [observe,observe,hs,hs,h₁,h₂,
    reflect_response (board i o m K ω r t γ ξ l β δ) _ _ _ _ _ (Axis.reflection_grade ..) (code_odd (seat (m := m)) K r)]

end Test
end HHM
