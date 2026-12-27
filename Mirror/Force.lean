module

public import Mirror.Curvature
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Passing from a finite-angle defect to the curvature of the full
free energy. Every constant here is independent of the volume. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
open scoped Kronecker
namespace HHM.Full
set_option synthInstance.maxSize 8192

open Wind
variable {Z U : ℝ → ℝ} {u b β : ℝ}
def FlatPeak (Z : ℝ → ℝ) := ∀ x, Z x ≤ Z 0

theorem still (h : FlatPeak Z) : deriv Z 0 = 0 :=
  IsLocalMax.deriv_eq_zero (Eventually.of_forall h)

theorem free_value (h : Twice Z (curvature Z)) (hp : ∀ x, 0 < Z x)
    (hm : FlatPeak Z) (β : ℝ) :
    curvature (free β Z) = -curvature Z / Z 0 / β :=
  (free_twice h hp (still hm) β).second.deriv

theorem force (h : Twice Z (curvature Z)) (hp : ∀ x, 0 < Z x) (e : Witness Z u)
    (hb : 0 < β) (hc : 0 < b) (hu : 0 < u) (hs : u^2 = 1/(β*b)) :
    10^(-34:ℤ)*b ≤ curvature (free β Z) := by
  have hm : FlatPeak Z := fun x => sub_nonneg.mp (e.peak x)
  rw [free_value h hp hm,le_div_iff₀ hb,le_div_iff₀ (hp 0)]
  let f := fun x => Z 0 - Z x
  have he : deriv f = -deriv Z := funext (fun _ => deriv_const_sub _)
  have hz : deriv f 0 = 0 := by rw [he,Pi.neg_apply,still hm,neg_zero]
  have hh : HasDerivAt (deriv f) (-curvature Z) 0 := by rw [he]; exact h.second.neg
  have ht := e.loss.trans
    (Mirror.dyadic ((differentiable_const _).sub h.first) (sub_self _)
      hz hh e.double (by unfold angle; positivity : 0 < angle u))
  rw [angle,mul_pow,mul_pow,hs] at ht
  have hw := mul_le_mul_of_nonneg_right ht (mul_pos hb hc).le
  have hb' := mul_pos hb hc
  rw [mul_assoc (-curvature Z),mul_assoc ((4:ℝ)^2),mul_assoc ((10000:ℝ)^2),
    one_div,inv_mul_cancel₀ hb'.ne'] at hw
  norm_num at hw ⊢
  linarith only [hw,mul_pos (hp 0) hb']

variable {I : Type} [Fintype I] [Nonempty I]

theorem read_off (h : Twice Z (curvature Z)) (hp : ∀ x, 0 < Z x) (hm : FlatPeak Z)
    (k : Twice U (curvature U)) (hk : ∀ x, 0 < U x) (he : U 0 = Z 0)
    (c : I → ℝ) (hh : ∀ s, (Fintype.card I:ℝ)*U s ≤ ∑ i, Z (c i*s))
    (hb : 0 < β) :
    (∑ i, c i ^ 2) * curvature (free β Z) ≤
      (Fintype.card I:ℝ) * curvature (free β U) := by
  have hc : 0 < (Fintype.card I:ℝ) := by positivity
  have hn : FlatPeak U := by
    intro s
    refine le_of_mul_le_mul_left ((hh s).trans ?_) hc
    rw [he]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun i _ => hm (c i*s))
  have hu := ((Twice.sum (fun i => h.compose (c i))).sub (k.scale (Fintype.card I:ℝ))).positive
    (by simp [he]) (fun s => sub_nonneg.mpr (hh s))
  rw [← Finset.sum_mul] at hu
  rw [free_value h hp hm,free_value k hk hn,he,← mul_div_assoc,← mul_div_assoc,
    ← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right hb,
    div_le_div_iff_of_pos_right (hp 0)]
  linarith only [hu]

end HHM.Full
