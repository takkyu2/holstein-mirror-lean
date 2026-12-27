module

public import Mirror.SlipRT
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A leg estimate for an entire time bin, first on a finite mesh, then in its matrix limit. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped ComplexConjugate
open HHM.Word Plaquette.Local
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {H : Sq I} {A B : CM I} {s : ℝ}

variable {X Y M Z : Sq I} {l k r u v w c d a b : ℝ}

variable [Nonempty I]

def Controlled (H Z M : Sq I) (c a : ℝ) (X : Sq I) : Prop :=
  ∀ u : ℝ, |u| ≤ span → ‖slip H Z M u u c X‖ ≤ a

theorem Controlled.one (h : Controlled H Z M c a X)
    (he : u-w = v) (hu : u ≤ span) (hv : -span ≤ v) (hb : 0 ≤ b ∧ b ≤ w) :
    Estimate H w a (slip H Z M u v c (spreadOne H X w b)) := by
  have hh := h (v+b) (abs_le.mpr ⟨by linarith only [hv,hb.1],by linarith only [he,hu,hb.2]⟩)
  rw [spreadOne,slip_right H Z M _ _ _ (show v+b-b = v by ring),
    slip_left H Z M _ _ _ (show u-(w-b) = v+b by linarith only [he])]
  have ht := ((Estimate.free H (sub_nonneg.mpr hb.2)).times (Estimate.insert H hh)).times
    (Estimate.free H hb.1)
  rwa [add_zero,sub_add_cancel,one_mul,mul_one] at ht

theorem Controlled.pulse_mesh (h : Controlled H Z M c a X) (hw : 0 ≤ w)
    (he : u-w = v) (hu : u ≤ span) (hv : -span ≤ v) {n : ℕ} (hn : 0 < n) :
    Estimate H w a (slip H Z M u v c (pulseN H w X n)) := by
  rw [expand_one H _ _ hn,map_sum]
  simp only [map_smul]
  have ht := Estimate.many (d:=univ) fun j _ =>
    (h.one he hu hv (offset_mem hw (j : Fin n))).smul (dt n)
  rwa [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,abs_of_nonneg
    (show 0 ≤ dt n by unfold dt; positivity),← mul_assoc,dt,
    mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),one_mul] at ht

theorem Controlled.bin (h : Controlled H Z M c a X) (hw : 0 ≤ w)
    (he : u-w = v) (hu : u ≤ span) (hv : -span ≤ v) :
    Estimate H w a (slip H Z M u v c (pulse H w X)) := by
  refine Estimate.closed ((eventually_gt_atTop (0:ℕ)).mono fun n hn =>
    h.pulse_mesh hw he hu hv hn) tendsto_const_nhds ?_
  exact ((slip H Z M u v c).continuous_of_finiteDimensional.tendsto _).comp (pulse_limit ..)

end HHM.RT
