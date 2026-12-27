module

public import Mirror.SlipPulse
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Padded bins and the exact placement of the dividing time in a two-leg burst. -/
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

def insulated (H : Sq I) (w l r : ℝ) (X : Sq I) :=
  heat H l * pulse H w X * heat H r

theorem protect (H : Sq I) (hl : 0 ≤ l) (hw : 0 ≤ w) (hr : 0 ≤ r) (hx : ‖X‖ ≤ a) :
    Estimate H (l+w+r) a (insulated H w l r X) := by
  have ht := ((Estimate.free H hl).times (pulse_cost H hw hx)).times (Estimate.free H hr)
  rwa [one_mul,mul_one] at ht

theorem Controlled.protectedBin (h : Controlled H Z M c a X)
    (hl : 0 ≤ l) (hw : 0 ≤ w) (hr : 0 ≤ r) (he : u-(l+w+r) = v)
    (hu : u ≤ span) (hv : -span ≤ v) :
    Estimate H (l+w+r) a (slip H Z M u v c (insulated H w l r X)) := by
  rw [insulated,slip_right H Z M _ _ _ (show v+r-r = v by ring),
    slip_left H Z M _ _ _ (show u-l = u-l by rfl)]
  have hh := h.bin hw (show u-l-w=v+r by linarith only [he])
    (by linarith only [hu,hl]) (by linarith only [hr,hv])
  have ht := ((Estimate.free H hl).times hh).times (Estimate.free H hr)
  rwa [one_mul,mul_one] at ht

omit [Nonempty I] in
theorem divide_burst (H X Y : Sq I) (w l k r : ℝ) :
    wrap H (span/2) (burst H w l k r X Y) =
      insulated H w (span/2+l) k X * insulated H w 0 (r+span/2) Y := by
  simp only [wrap,burst,insulated,heat_add,heat_zero,one_mul,Matrix.mul_assoc]


theorem slip_burst (hl : 0 ≤ l) (hw : 0 ≤ w) (hk : 0 ≤ k) (hr : 0 ≤ r)
    (he : l+w+k+w+r = span) (hx : ‖X‖ ≤ d) (hy : ‖Y‖ ≤ d)
    (fx : Controlled H Z M c a X) (fy : Controlled H Z M c a Y)
    (gy : Controlled H M M 0 b Y) :
    Estimate H (2*span) (2*a*d+|c| *(d*b))
      (slip H Z M span (-span) (c+c) (wrap H (span/2) (burst H w l k r X Y))) := by
  let L := span/2+l
  let R := r+span/2
  let D := span-(L+w+k)
  have hL : 0 ≤ L := by unfold L; linarith only [hl,span_pos]
  have hR : 0 ≤ R := by unfold R; linarith only [hr,span_pos]
  have ht : L+w+k+(0+w+R) = 2*span := by unfold L R; linarith only [he]
  have hd : D-(0+w+R) = -span := by unfold D; linarith only [ht]
  have hu : D ≤ span := by unfold D; linarith only [hL,hw,hk]
  have hv : -span ≤ D := by linarith only [hd,hw,hR]
  rw [divide_burst,slip_mul _ _ _ _ _ _ D]
  have h1 := fx.protectedBin hL hw hk (show span-(L+w+k)=D from rfl) le_rfl hv
  have h2 := fy.protectedBin le_rfl hw hR hd hu le_rfl
  have h3 := gy.protectedBin le_rfl hw hR hd hu le_rfl
  have h4 := protect H hL hw hk hx
  have h5 := protect H (le_refl (0:ℝ)) hw hR hy
  have hh := ((h1.times h5).plus (h4.times h2)).plus ((h4.times h3).smul c)
  rw [ht,show a*d+d*a=2*a*d by ring] at hh
  exact hh

end HHM.RT
