module

public import Mirror.SlabFrame
public import Mirror.Operate
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Identify across-face and same-side products with polarized
physical responses already at finite history resolution. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Surface Plaquette.Surface.Phase
open scoped Kronecker
namespace HHM.Wind
set_option synthInstance.maxSize 8192

open Test Plaquette.Crystal.Layer
open Flow (length length_pos)
variable {n d : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (a : Fin n) (b : Cycle d) (m K : ℕ) (ω r t γ ξ : ℝ)
    (l : List T) (β δ : ℝ) (w : T → T → ℝ) (j : ℕ)

omit [Fintype T] [DecidableEq T] in
theorem w_zero {X : Type} : weight w (0 : X → ℝ) = 0 := by funext i; simp [weight]

variable {a b m K ω r t γ ξ l β δ w j}
variable {f v p q : Profile n d} {R S : Sq (Arena a d m l j)}
theorem Active.sub (h : Active a b m K ω r t γ ξ l β δ w j f R) (k : Active a b m K ω r t γ ξ l β δ w j v S) :
    Active a b m K ω r t γ ξ l β δ w j (f-v) (R-S) := by
  have he : (f-v) ∘ cells a b false = f ∘ cells a b false - v ∘ cells a b false := rfl
  unfold Active at *
  dsimp only at *
  rw [he,Test.w_sub]
  exact sub_rep h k

theorem across_sub (h : Opposed a b f p) (k : Opposed a b v q) :
    Opposed a b (f-v) (p-q) := by
  change f ∘ _ - v ∘ _ = p ∘ _ - q ∘ _ ∧ f ∘ _ - v ∘ _ = 0 ∧ p ∘ _ - q ∘ _ = 0
  rw [h.1,k.1,h.2.1,h.2.2,k.2.1,k.2.2,sub_zero]
  exact ⟨rfl,rfl,rfl⟩

theorem Active.across (h : Active a b m K ω r t γ ξ l β δ w j f R) (k : Opposed a b f v) :
    cov (frame a b m K ω r t γ ξ l β δ w j) f v = size (R *ᵥ base a b m K ω r t γ ξ l β δ j) := by
  have ha : (f+v) ∘ cells a b false = f ∘ cells a b false + v ∘ cells a b false := rfl
  have hb : (f-v) ∘ cells a b false = f ∘ cells a b false - v ∘ cells a b false := rfl
  have hc : (f+v) ∘ cells a b true = f ∘ cells a b true + v ∘ cells a b true := rfl
  have hd : (f-v) ∘ cells a b true = f ∘ cells a b true - v ∘ cells a b true := rfl
  rw [cov,frame,frame,ha,hb,hc,hd,k.2.1,k.2.2,← k.1,add_zero,sub_zero,zero_add,
    Test.w_sub,w_zero,zero_sub]
  exact across_value h

theorem Active.along (h : Active a b m K ω r t γ ξ l β δ w j f R) (k : Active a b m K ω r t γ ξ l β δ w j v S)
    (hf : f ∘ cells a b true = 0) (hv : v ∘ cells a b true = 0) (hc : Commute R S) :
    cov (frame a b m K ω r t γ ξ l β δ w j) f v = base a b m K ω r t γ ξ l β δ j ⬝ᵥ ((R*S) *ᵥ base a b m K ω r t γ ξ l β δ j) := by
  have ha (c) : (f+v) ∘ cells a b c = f ∘ cells a b c + v ∘ cells a b c := rfl
  have hb (c) : (f-v) ∘ cells a b c = f ∘ cells a b c - v ∘ cells a b c := rfl
  simp only [cov,frame,ha,hb,hf,hv,add_zero,sub_zero,Test.w_add,Test.w_sub,
    w_zero]
  exact along_value h k hc

end HHM.Wind
