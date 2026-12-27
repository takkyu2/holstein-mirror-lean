module

public import Mirror.CrossCost
public import Mirror.WalkGram
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Sum exactly over translated pairs of smearing kernels before making the local approximation. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal
namespace HHM.Cells
open HHM.System
set_option synthInstance.maxSize 8192
variable {n d m K : ℕ} {γ ξ ω r c δ g β : ℝ}

open Walk
variable {N : ℕ}
variable {μ : Sq (States (Site 2 d m) K) →ₗ[ℝ] ℝ}

theorem charges (R : Sq (Board d)) (i j : Site 2 d m) (δ : ℝ) :
    (∑ x, ∑ y, R x y * bilinear μ δ (sites m x) (sites m y) i j) =
      (R i.1 i.1 + R j.1 j.1) * (xx μ i j - δ * zz μ i j) +
      (R i.1 j.1 + R j.1 i.1) * (δ * xx μ i j - zz μ i j) := by
  have he (x y : Board d) : R x y * bilinear μ δ (sites m x) (sites m y) i j =
      ((R x y * bit (sites m x) i * bit (sites m y) i +
        R x y * bit (sites m x) j * bit (sites m y) j) * (xx μ i j - δ * zz μ i j) +
       (R x y * bit (sites m x) i * bit (sites m y) j +
        R x y * bit (sites m x) j * bit (sites m y) i) * (δ * xx μ i j - zz μ i j)) := by
    unfold bilinear; ring
  simp only [he,bit_at,sum_add_distrib,← Finset.sum_mul,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,ite_true]

theorem fee_arc (e : Arc 2 d m) (δ : ℝ) (N : ℕ) :
    let i := Arc.src e
    let j := Arc.dst e
    (∑ x, ∑ y, Walk.gram d N x y * bilinear μ δ (sites m x) (sites m y) i j) =
      Walk.self d N * fees (withinD μ δ) (betweenD μ δ) i j +
      Walk.near d N * fees 0 (crossD μ δ) i j := by
  intro i j
  rw [charges,gram_diag,gram_diag,gram_comm j.1 i.1]
  rcases e with ⟨x,p⟩|⟨a,x,b,b'⟩
  · simp only [i,j,Arc.src,Arc.dst,fees,ite_true,withinD,gram_diag,Pi.zero_apply]; ring
  · simp only [i,j,Arc.src,Arc.dst,fees,ite_eq_right (step_ne a x).symm,betweenD,crossD,
      gram_edge]; ring

def price (μ : Sq (States (Site 2 d m) K) →ₗ[ℝ] ℝ) (γ ξ δ : ℝ) (N : ℕ) :=
  Walk.self d N * pointCost μ γ ξ δ + Walk.near d N * crossCost μ γ ξ δ

theorem response_sum (sh : Shape 2 d m γ ξ) (r g β c δ : ℝ) (hw : 1 ≤ ω) (N : ℕ)
    (h : Control ((crystal sh K r hw).avg g β)) :
    let G := crystal sh K r hw
    let μ := G.avg g β
    (∑ x, ∑ y, Walk.gram d N x y * ∑ e, μ (G.response c δ (sites m x) (sites m y) e)) =
      c * price μ γ ξ δ N := by
  intro G μ
  simp only [price,pointCost,crossCost,weighted,Finset.mul_sum,← sum_add_distrib]
  conv_lhs => arg 2; ext y; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have ht (x y : Board d) :
      Walk.gram d N x y * μ (G.response c δ (sites m x) (sites m y) e) =
      (c*Arc.strength γ ξ e^2) * (Walk.gram d N x y *
        bilinear μ δ (sites m x) (sites m y) (Arc.src e) (Arc.dst e)) := by
    rw [HHM.System.analytic G h]
    change _ * (c * (Arc.strength γ ξ e^2 * bilinear μ δ _ _ (Arc.src e) (Arc.dst e))) = _
    ring
  simp only [ht,← Finset.mul_sum]
  rw [fee_arc]
  ring

theorem price_cap (sh : Shape 2 d m γ ξ) (row : Row 2 m γ δ) (h : Control μ)
    (hx : 0 ≤ ξ) (hx' : ξ ≤ 10^(-16:ℤ)) (hl : 1 ≤ δ) (hd : 2*N+2 ≤ d) :
    price μ γ ξ δ N ≤ 4.4*high (xx μ) + 2*err*size 2 d m := by
  have hh := slow_weights hd
  have hp := H7 h sh row.params.1 hx hx' hl row.params.2.2.1
  have hq := off_diag h sh row.params.1 hx hx' hl row.params.2.2.1
  rw [Nat.cast_ofNat] at hp hq
  exact plane_calc row hl (X_pos h) (Z_pos h) (size_pos _ _ sh.pos).le hp hq ⟨hh.1,hh.2.1⟩ hh.2.2

end HHM.Cells
