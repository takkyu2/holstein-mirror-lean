module

public import Mirror.Infrared
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Carry a pair at one fixed orbital through the actual two-seam reflection. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Mirror Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open Filter Topology
namespace HHM.Label
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000
open HHM.Test

variable {n d m : ℕ} {T : Type} [Fintype T] [DecidableEq T]

def point (a : Fin m) (x : Grid n d) (_ : Fin 1) := (x,a)
def chair {i : Fin n} (a : Fin m) (x : Half i d) (_ : Fin 1) := (x.1,x.2,a)

variable (i : Fin n) (o : Cycle d) (m K : ℕ) (a : Fin m) (ω r t γ ξ : ℝ)

omit [Fintype T] in
theorem track (b : Bool) (j : Mark (Half i d) T) :
    ∃ c : ℝ, c*c = 1 ∧ ∀ s u,
    code (point a) K r (swing (cells i o) b j) s u =
      c • (Axis.foldBox i o m K).push (onSide (grade _ _) b (code (chair a) K r j) s u) := by
  rcases j with ⟨⟨k,y⟩,p,v,w⟩
  refine ⟨_,factor_sq (face_square i k y) b p,?_⟩
  intro s u
  change (if u = some (if s then w else v) then
      ∑ _ : Fin 1, leg K r (cells i o b (k,y),a) s (xor b p) else 0) =
    _ • (Axis.foldBox i o m K).push (joinSide _ b
      (if u = some (if s then w else v) then ∑ _ : Fin 1, leg K r (k,y,a) s p else 0))
  simp only [Fin.sum_univ_one]
  by_cases ht : u = some (if s then w else v)
  · rw [ite_eq_left ht,ite_eq_left ht]
    have h := send_leg (layout i (Fin m) o) (Axis.signs i d m) K r (k,y,a) s p b
    cases b <;> exact h
  rw [ite_eq_right ht,ite_eq_right ht,side_zero,map_zero,smul_zero]

variable (l : List T) (β δ : ℝ) (w : T → T → ℝ)

omit [Fintype T] in
theorem route (he : Even d) (ht : 0 ≤ t) (hx : 0 ≤ ξ) (hb : l.length*δ ≤ β) (hd : 0 ≤ δ)
    (j k : Mark (Half i d) T) (b c : Bool) :
    quartet (evolve (ham n d m K ω r t γ ξ) l β δ) (ribbon l)
      (code (point a) K r (swing (cells i o) b j)) (code (point a) K r (swing (cells i o) c k)) =
    quartet (board i o m K ω r t γ ξ l β δ).rate (ribbon l)
      (onSide (grade _ _) b (code (chair a) K r j)) (onSide (grade _ _) c (code (chair a) K r k)) := by
  obtain ⟨u,hu,hi⟩ := track i o m K a r b j
  obtain ⟨v,hv,hj⟩ := track i o m K a r c k
  exact (route_four _ (Axis.foldBox i o m K).traceR
    (identical _ _ _ _ _ _ _ _ _ _ _ _ he ht hx hb hd) (ribbon l)
    (fun _ => u) (fun _ => v) hi hj).trans (by rw [hu,hv,one_mul,one_mul])

theorem physical_eq (he : Even d) (ht : 0 ≤ t) (hx : 0 ≤ ξ) (hb : l.length*δ ≤ β) (hd : 0 ≤ δ)
    (f : Grid n d → ℝ) :
    raw (ham n d m K ω r t γ ξ) l β δ r (point a) w f =
      (board i o m K ω r t γ ξ l β δ).responseForm (ribbon l) (code (chair a) K r)
        (weight w (f ∘ cells i o false)) (weight w (f ∘ cells i o true)) (grade _ _) := by
  unfold raw
  rw [split_charge (divides_index (divide_cells i o)) (weight w (f ∘ cells i o false))
    (weight w (f ∘ cells i o true)) _ (fun b j =>
      (weight_swing w f (cells i o) b j).trans (by cases b <;> rfl))]
  unfold Surface.Slice.responseForm
  refine congrArg (fun A =>
    quadSum A (weight w (f ∘ cells i o false)) (weight w (f ∘ cells i o true))) ?_
  funext j k b c
  exact route _ _ _ _ _ _ _ _ _ _ _ _ _ he ht hx hb hd j k b c

end HHM.Label
