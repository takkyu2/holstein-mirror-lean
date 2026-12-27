module

public import Mirror.CellField
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The averaged double commutator, at the scale of squared hopping.
We retain cell and oscillator cutoffs as independent indices. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal
namespace HHM.Cells
open HHM.System
set_option synthInstance.maxSize 8192
variable {n d m K : ℕ} {γ ξ ω r c δ g β : ℝ}

structure Window (K : ℕ) (ω r g β c δ : ℝ) : Prop where
  hw : 1 ≤ ω
  hr : Resolved K ω r c δ
  hg : 0 < g
  hi : g ≤ 10^(-50:ℤ)
  low : 100 ≤ β*(c*g^2)

namespace Window
variable (w : Window K ω r g β c δ)
include w
theorem pos : 0 < β := by
  have hh : 0 < β*(c*g^2) := by linarith only [w.low]
  exact pos_of_mul_pos_left hh (mul_nonneg (by linarith only [w.hr.lo]) (sq_nonneg _))

theorem hc : 1 ≤ β*g^2 := by
  have hh := mul_le_mul_of_nonneg_left w.hr.hi (mul_nonneg w.pos.le (sq_nonneg g))
  linarith only [hh,w.low]

theorem hb : 1024 ≤ β := by
  have ht := w.hi
  norm_num at ht
  have he : g^2 ≤ 1/1024 := by linarith only [pow_le_pow_left₀ w.hg.le ht 2]
  linarith only [mul_le_mul_of_nonneg_left he w.pos.le,w.hc]

theorem valid (sh : Shape n d m γ ξ) : Control ((crystal sh K r w.hw).avg g β) :=
  (crystal sh K r w.hw).control w.hw w.hb w.hg.le w.hi w.hc

theorem energy (sh : Shape n d m γ ξ) :
    weighted γ ξ (score ((crystal sh K r w.hw).avg g β) δ) ≤ 0.0101 * Fintype.card (Site n d m) :=
  (crystal sh K r w.hw).score_total w.hr w.hw w.hb w.hg.le w.hi w.hc w.low

theorem one_debit (sh : Shape n d m γ ξ) (x : Grid n d) :
    let G := crystal sh K r w.hw
    let μ := G.avg g β
    μ (double (G.ham g) (G.probe (sites m x) g)) ≤
      g^2*(∑ e, μ (G.response c δ (sites m x) (sites m x) e)) + 10^(-20:ℤ)*g^2 := by
  intro G μ
  have hs : (sites m x).card ≤ 64 := by rw [sites_card]; exact sh.cap.trans (by decide)
  have he := (abs_le.mp (G.respond w.hr w.hw w.hb w.hg.le w.hi w.hc hs hs)).2
  exact (sub_le_iff_le_add'.mp he)

theorem sum_debit (sh : Shape n d m γ ξ) :
    let G := crystal sh K r w.hw
    let μ := G.avg g β
    (∑ x, μ (double (G.ham g) (G.probe (sites m x) g))) ≤
      g^2 * (c * pointCost μ γ ξ δ) + vol n d * (10^(-20:ℤ)*g^2) := by
  intro G μ
  have he := sum_le_sum (s:=univ) (fun x _ => w.one_debit sh x)
  rw [sum_add_distrib,← Finset.mul_sum,cost_eq (w.valid sh),sum_const,card_univ,nsmul_eq_mul] at he
  exact he

end Window

theorem scale_debit (G : Model n d m K) (g β : ℝ) (hm : 0 < m) :
    size n d m * debit (G.avg g β) (G.ham g) (adjusted G g) =
    ∑ x, G.avg g β (double (G.ham g) (G.probe (sites m x) g)) := by
  simp only [debit,HHM.avg,size,vol,double,adjusted,lie_scale,lie_smul,map_smul,
    smul_eq_mul,← Finset.mul_sum]
  field_simp

end HHM.Cells
