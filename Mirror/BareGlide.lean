module

public import Mirror.Bare
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A one-cell glide sends the real part of the bare electronic pair to its negative at the translated site. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM
open Atom Plaquette.Mirror Plaquette.Crystal
open scoped Kronecker
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y z : I}

theorem parity_bare (K : ℕ) (r : ℝ) :
    reversed (bareShift K r) = (bareShift K r)ᵀ := by
  ext i j
  simp only [reversed,bareShift,Matrix.of_apply,transpose_apply,undress,phSign,← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [shift_flip,shift_flip,pow_add,pow_add]
  have hi : ((-1:ℝ)^j.val)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; simp
  calc
    _ = (((-1:ℝ)^j.val)^2)* (((-1:ℝ)^i.val * (-1:ℝ)^n) *
        shift r i n * shift r j n) := by ring
    _ = _ := by rw [hi,one_mul]

variable {J : Type} [Fintype J] [DecidableEq J]

theorem invert_pair (e : I ≃ J) (u : Signs I) (K : ℕ) (r : ℝ) (x : I) :
    (invert e u K).push (pair K r x) = -(pair K r (e x))ᵀ := by
  rw [pair,pair,invert_tensor,relocate_ph,parity_bare,← kroneckerMap_transpose,
    transpose_transpose,localPh_T,← Surface.neg_kronecker,
    transpose_mul,map_mul,relocate_down,relocate_down,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  simp only [spinSign,u.sq,one_smul]
  exact congrArg (· ⊗ₖ localPh (e x) (bareShift K r)ᵀ) (reverse_creation (e x,true) (e x,false))

theorem invert_bare (e : I ≃ J) (u : Signs I) (K : ℕ) (r : ℝ) (x : I) :
    (invert e u K).push (bare K r x) = -bare K r (e x) := by
  rw [bare,bare,map_smul,map_add,Signed.push_transpose,invert_pair,transpose_neg,
    transpose_transpose]
  module

set_option synthInstance.maxSize 8192
variable {n d m : ℕ}
def realCorr (n d m K : ℕ) (ω r g γ ξ β : ℝ) (a b : Fin m) (x y : Grid n d) : ℝ :=
  thermalAvg (ham n d m K ω r g γ ξ) β (bare K r (x,a) * bare K r (y,b))

theorem shift_corr (n d m K : ℕ) (ω r g γ ξ β : ℝ) (a b : Fin m)
    (i : Fin n) (x y : Grid n d) :
    realCorr n d m K ω r g γ ξ β a b (step i x) (step i y) =
    realCorr n d m K ω r g γ ξ β a b x y := by
  have ht := thermalIso (glide i d m K) (ham n d m K ω r g γ ξ) β
    (bare K r (x,a) * bare K r (y,b))
  rwa [glide_ham,map_mul,glide,invert_bare,invert_bare,neg_mul_neg,moved_at,moved_at] at ht

end HHM
