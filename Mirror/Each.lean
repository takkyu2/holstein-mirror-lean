module

public import Mirror.Interchange
public import Mirror.LocalSinglet
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform control of each orbital correlation against the arithmetic mean in different cells. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal
namespace HHM.Cells
open HHM.System
set_option synthInstance.maxSize 8192
variable {n d m K : ℕ} {γ ξ ω r c δ g β : ℝ}

open Atom
variable {μ : Sq (States (Site n d m) K) →ₗ[ℝ] ℝ}
    {x y : Grid n d}

theorem raw_eq (μ : Sq (States (Site n d m) K) →ₗ[ℝ] ℝ) (x y : Grid n d) :
    4*(m:ℝ)^2*μ (raw m K x * raw m K y) = block (xx μ) x y := by
  by_cases he : m = 0
  · subst m; simp [block]
  rw [raw,raw,Test.probe,Test.probe,Matrix.smul_mul,Matrix.mul_smul,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,Finset.sum_mul]
  simp only [Finset.mul_sum,map_sum,block,xx,Test.site]
  field_simp
  norm_num

def Aligned (μ : Sq (States (Site n d m) K) →ₗ[ℝ] ℝ) :=
  ∀ x y : Grid n d, x ≠ y → ∀ a b u : Fin m,
    |xx μ (x,a) (y,b) - xx μ (x,u) (y,b)| ≤ 0.0001

theorem Window.aligned (w : Window K ω r g β c δ) (sh : Shape n d m γ ξ)
    (row : Row n m γ δ) (hx : 0 ≤ ξ) (hx' : ξ ≤ 10^(-16:ℤ))
    (hl : 10^17 ≤ β*(c*g^2)) : Aligned ((crystal sh K r w.hw).avg g β) := by
  intro x y h a b u
  by_cases hn : a = u
  · subst u; norm_num
  exact weak_difference (w.valid sh) (by simp [hn]) (w.singlet sh row hx hx' hl x a u hn)
    (by simp [h]) (by simp [h])

theorem Aligned.each (ha : Aligned μ) (h : Control μ) (hne : x ≠ y) (a b : Fin m) :
    |μ (raw m K x * raw m K y) - xx μ (x,a) (y,b)/4| ≤ 0.00005 := by
  have hm : 0 < m := a.pos
  have he (u v : Fin m) : |xx μ (x,u) (y,v) - xx μ (x,a) (y,b)| ≤ 0.0002 := by
    have ht := ha y x hne.symm v a b
    rw [h.xx_sym (y,v),h.xx_sym (y,b)] at ht
    exact (abs_sub_le _ _ _).trans ((add_le_add (ha x y hne u v a) ht).trans (by norm_num))
  have hh := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun u _ =>
    (abs_sum_le_sum_abs _ univ).trans (sum_le_sum (fun v _ => he u v)))
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*(m:ℝ)^2)
  rw [← abs_of_nonneg (by positivity : 0 ≤ 4*(m:ℝ)^2),← abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 4*(m:ℝ)^2),mul_sub,raw_eq,block]
  convert hh using 1 <;> ring_nf

end HHM.Cells
