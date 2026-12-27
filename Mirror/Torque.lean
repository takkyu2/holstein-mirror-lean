module

public import Mirror.Respond
public import Mirror.Control
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact algebra for the two-source double commutator. The sign of
the product of the skew real Y components is fixed by charge conservation. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

def bit (s : Finset I) (x : I) : ℝ := if x ∈ s then 1 else 0

theorem lie_east (s : Finset I) (x : I) (A : Sq (States I K))
    (ho : ∀ y, y ≠ x → Commute (axisX y K) A) :
    lie (G.pole s) A = bit s x • lie (G.east x) A := by
  rw [pole,lie_first,bit]
  split
  · next hx =>
    rw [one_smul]
    exact sum_eq_single_of_mem x hx (fun y _ hy => lie_eq_zero ((ho y hy).smul_left _))
  · next hx =>
    rw [zero_smul]
    exact sum_eq_zero (fun y hy => lie_eq_zero ((ho y (fun he => hx (he ▸ hy))).smul_left _))

theorem pole_X (s : Finset I) (x : I) : lie (G.pole s) (axisX x K) = 0 := by
  rw [G.lie_east s x _ (fun y hy => (off_X (Ne.symm hy)).X),
    east,lie_eq_zero ((Commute.refl _).smul_left _),smul_zero]

theorem pole_Y (s : Finset I) (x : I) :
    lie (G.pole s) (axisY x K) = (-bit s x) • axisZ x K := by
  rw [G.lie_east s x _ (fun y hy => (off_X (Ne.symm hy)).Y),east,lie_scale,lie,XY,YX]
  module

theorem pole_Z (s : Finset I) (x : I) :
    lie (G.pole s) (axisZ x K) = (-bit s x) • axisY x K := by
  rw [G.lie_east s x _ (fun y hy => (off_X (Ne.symm hy)).Z),east,lie_scale,lie,XZ,ZX]
  module

theorem torque (s : Finset I) (x y : I) (c δ : ℝ) :
    lie (spin K x y (c*δ) c) (G.pole s) =
    (c*δ*bit s x + c*bit s y) • (axisY x K * axisZ y K) +
    (c*δ*bit s y + c*bit s x) • (axisZ x K * axisY y K) := by
  rw [lie_flip,spin,Atom.zz,plane]
  simp only [lie_sub,lie_smul,lie_mul,lie_eq_zero (Commute.one_right (G.pole s)),
    G.pole_X,G.pole_Y,G.pole_Z,zero_mul,mul_zero,Matrix.smul_mul,Matrix.mul_smul]
  module

def bilinear (μ : Sq (States I K) →ₗ[ℝ] ℝ) (δ : ℝ) (s t : Finset I) (x y : I) :=
  (bit s x*bit t x + bit s y*bit t y)*(xx μ x y - δ*zz μ x y) +
  (bit s x*bit t y + bit s y*bit t x)*(δ*xx μ x y - zz μ x y)

theorem link_cost {μ : Sq (States I K) →ₗ[ℝ] ℝ} (h : Control μ) (s t : Finset I)
    (c δ : ℝ) (x y : I) :
    μ (lie (G.pole t) (lie (spin K x y (c*δ) c) (G.pole s))) = c * bilinear μ δ s t x y := by
  have hy : μ (axisY x K * axisY y K) = -xx μ x y := by rw [h.same,neg_neg]
  rw [G.torque]
  simp only [lie_add,lie_smul,lie_mul,G.pole_Y,G.pole_Z,Matrix.smul_mul,Matrix.mul_smul,
    map_smul,map_add,smul_eq_mul,hy]
  rw [bilinear,zz]
  ring

theorem analytic {μ : Sq (States I K) →ₗ[ℝ] ℝ} (h : Control μ) (s t : Finset I)
    (c δ : ℝ) (e : E) :
    μ (G.response c δ s t e) = c *
      (G.weight e ^ 2 * bilinear μ δ s t (G.left e) (G.right e)) := by
  rw [response,ideal,lie_scale,lie_smul,map_smul,smul_eq_mul,G.link_cost h]
  ring

end HHM.System
