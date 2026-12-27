module

public import Mirror.ContinuityEq
public import Mirror.Screened
public import Mirror.Monotone
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The exact finite Ward identity in real coordinates and with the pair phase convention. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open Plaquette.Crystal HHM.Ground
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

variable {ι : Type} {f : Filter ι} {D : ι → ℕ} {b : ι → ℝ}
    {F : Filter Box} {q : Params n m} {C : Data n m} {R : Record n}

def overlapAt (f g : Grid n d → ℝ) (z : Grid n d) := ∑ y, f (z+y) * g y
def squareSum {X : Type} [Fintype X] (f : X → ℝ) := ∑ x, f x ^ 2

theorem correlate (f g r : Grid n d → ℝ) :
    (∑ x, ∑ y, f x * g y * r (x-y)) = ∑ z, overlapAt f g z * r z := by
  simp only [overlapAt,Finset.sum_mul]
  rw [sum_comm,sum_comm (f:=fun z y => f (z+y)*g y*r z)]
  exact sum_congr rfl fun y _ => by
    simpa only [show ∀ z : Grid n d, Equiv.addRight y z = z+y from fun _ => rfl,add_sub_cancel_right] using
      (Equiv.sum_comp (Equiv.addRight y) (fun x => f x*g y*r (x-y))).symm

variable (q : Params n m) (u : Box) (g : Grid n u.d → ℝ) {η : ℝ}

theorem strain_trace :
    q.μ u (strain m u.k g q.r q.t q.ξ) =
      ∑ i, squareSum (grad g i) * force q i u := by
  simp only [strain,map_sum,map_smul,smul_eq_mul,squareSum,Finset.sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  exact congrArg ((grad g i x)^2 * ·) (stress_shift m u.k q.ω q.r q.t q.γ q.ξ u.β i x)

theorem current_trace (he : 0 < η) :
    abel (q.H u) u.β η (fluxSum m u.k g q.r q.t q.ξ) (fluxSum m u.k g q.r q.t q.ξ) =
      ∑ i, ∑ j, ∑ z, overlapAt (grad g i) (grad g j) z * localR q i j u z η := by
  let A (i : Fin n) := mix (flow q i u) (grad g i)
  have hx : fluxSum m u.k g q.r q.t q.ξ = mix A (fun _ => 1) := by
    simp only [mix,one_smul]; rfl
  rw [hx,abel_mix (q.symm u) u.β he]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [one_mul,one_mul,← correlate _ _ (fun z => localR q i j u z η)]
  unfold A
  rw [abel_mix (q.symm u) u.β he]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    congrArg (grad g i x * grad g j y * ·) (abel_shift m u.k q.ω q.r q.t q.γ q.ξ u.β i j x y η)

def work (η : ℝ) := screened (q.H u) u.β η (density m u.k g) (density m u.k g)

theorem ward_eq (he : 0 < η) :
    work q u g η = (∑ i, squareSum (grad g i) * force q i u) -
      ∑ i, ∑ j, ∑ z, overlapAt (grad g i) (grad g j) z * localR q i j u z η := by
  rw [work,energy_split (q.symm u) u.β he,cost,density_sym,← strain_trace,← current_trace _ _ _ he]
  unfold Params.μ Params.H
  rw [stress_eq,continuity_eq]

end HHM.RT
