module

public import Mirror.Wall
public import Mirror.Transverse
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A transverse profile cannot increase the partition function
beyond the average of the corresponding uniform fields. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator ComplexConjugate
namespace HHM.Transverse
set_option synthInstance.maxSize 8192

open Plaquette.Crystal
variable {n d : ℕ} (a : Fin n) (b : Cycle d) (m K : ℕ) (ω r t γ ξ β : ℝ)
    (k : Trans a) (f : Grid n d → ℝ)
set_option maxHeartbeats 600000
open Axis (foldBox)

def axialZ (i : Fin n) (u : Grid n d → ℝ) :=
  Wind.traceZ (peierls m K ω r t γ ξ (Wind.alongAxis i u)) β

theorem pairing (he : Even d) (ht : 0 ≤ t) (hx : 0 ≤ ξ) :
    axialZ m K ω r t γ ξ β k.val f =
      value (wall a b m K ω r t γ ξ k (f ∘ cells a b false))
        (wall a b m K ω r t γ ξ k (f ∘ cells a b true)) (center a m K r t ξ d) β := by
  rw [value,← (foldBox a b m K).traceC,Signed.pushC_exp,Signed.scale,
    identify a b m K ω r t γ ξ k f he ht hx]
  rfl

theorem step_bound (he : Even d) (ht : 0 ≤ t) (hx : 0 ≤ ξ) (hb : 0 ≤ β) :
    2*axialZ m K ω r t γ ξ β k.val f ≤
      axialZ m K ω r t γ ξ β k.val (duplicate a b f false) +
      axialZ m K ω r t γ ξ β k.val (duplicate a b f true) := by
  simp only [pairing a b m K ω r t γ ξ β k _ he ht hx,duplicate,graft_left,graft_right]
  exact reflect _ _ _ (real_cross _) hb

theorem totals (g : ℝ → ℝ) :
    2*(∑ x, g (f x)) = (∑ x, g (duplicate a b f false x)) + ∑ x, g (duplicate a b f true x) := by
  rw [divide_cells a b (fun x => g (f x)),divide_cells a b (fun x => g (duplicate a b f false x)),
    divide_cells a b (fun x => g (duplicate a b f true x))]
  simp only [copy_value,sum_add_distrib]
  ring

theorem compare (i : Fin n) (hf : Flat i f)
    (he : Even d) (ht : 0 ≤ t) (hx : 0 ≤ ξ) (hb : 0 ≤ β) :
    (Fintype.card (Grid n d):ℝ)*axialZ m K ω r t γ ξ β i f ≤
      ∑ x, axialZ (d:=d) m K ω r t γ ξ β i (fun _ => f x) := by
  let Z := axialZ (d:=d) m K ω r t γ ξ β i
  let G := fun u : Grid n d → ℝ => (Fintype.card (Grid n d):ℝ)*Z u - ∑ x, Z (fun _ => u x)
  apply sub_nonpos.mp
  refine maximum i G (fun v => by simp [G]) ?_ f hf
  intro g a b _ hne
  have hz := step_bound a b m K ω r t γ ξ β ⟨i,hne⟩ g he ht hx hb
  change 2*Z g ≤ Z _ + Z _ at hz
  have hh := totals a b g (fun v => Z (fun _ => v))
  unfold G
  linarith only [hh,mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Grid n d)))]

end HHM.Transverse
