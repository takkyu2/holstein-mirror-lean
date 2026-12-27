module

public import Mirror.First
import Mathlib.Tactic.Positivity

/-! A one-label pulse has insertion cost at most its operator norm.
Comparison of heat words is performed before taking the per-bin limit. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Mirror Plaquette.Surface
open Plaquette.Lattice Plaquette.Lattice.Time
open Filter Topology
open scoped Matrix.Norms.L2Operator
namespace HHM.Word
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (H : Sq I)
    {w a d : ℝ} {A B : Sq I} {n : ℕ}

def offset (w : ℝ) (j : Fin n) := ((j.val:ℝ)+1) * (dt n*w)

theorem offset_mem (hw : 0 ≤ w) (j : Fin n) : 0 ≤ offset w j ∧ offset w j ≤ w := by
  have hn : 0 < n := Nat.zero_le _ |>.trans_lt j.isLt
  refine ⟨by unfold offset dt; positivity,?_⟩
  have hh : (j.val:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
  rw [offset,← mul_assoc,dt,← div_eq_mul_inv]
  exact mul_le_of_le_one_left hw ((div_le_one (by positivity)).mpr hh)

def spreadOne (H A : Sq I) (w b : ℝ) := heat H (w-b) * A * heat H b

theorem expand_one (w : ℝ) (A : Sq I) (hn : 0 < n) :
    pulseN H w A n = ∑ j : Fin n, dt n • spreadOne H A w (offset w j) := by
  rw [pulseN,scan_one,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  have h : ((n:ℝ)-1-j.val)*(dt n*w) = w-offset w j := by
    unfold offset dt
    field_simp; ring
  rw [h]; rfl

theorem one_splice (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ d) {b : ℝ} (h : 0 ≤ b ∧ b ≤ w) :
    Splice H d w a (spreadOne H A w b) (spreadOne (H-B) A w b) := by
  have he := ((Splice.flow H (sub_nonneg.mpr h.2) hb).times (Splice.mark H d ha)).times
    (Splice.flow H h.1 hb)
  rwa [add_zero,sub_add_cancel,one_mul,mul_one] at he

theorem pulseN_splice (hw : 0 ≤ w) (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ d) (hn : 0 < n) :
    Splice H d w a (pulseN H w A n) (pulseN (H-B) w A n) := by
  rw [expand_one H _ _ hn,expand_one _ _ _ hn]
  have h := Splice.many (u:=univ) (fun j _ =>
    (one_splice H ha hb (offset_mem hw (j : Fin n))).scale (dt n))
  rwa [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,abs_of_nonneg
    (show 0 ≤ dt n by unfold dt; positivity),← mul_assoc,dt,
      mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),one_mul] at h

theorem pulse_splice (hw : 0 ≤ w) (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ d) :
    Splice H d w a (pulse H w A) (pulse (H-B) w A) := by
  have ht : ∀ᶠ n in atTop, Splice H d w a (pulseN H w A n) (pulseN (H-B) w A n) :=
    (eventually_gt_atTop (0:ℕ)).mono fun _ hn => pulseN_splice H hw ha hb hn
  exact ⟨Estimate.closed (ht.mono fun _ h => h.exactCost) tendsto_const_nhds (pulse_limit ..),
    Estimate.closed (ht.mono fun _ h => h.error) tendsto_const_nhds
      ((pulse_limit H w A).sub (pulse_limit (H-B) w A))⟩

theorem pulse_cost (hw : 0 ≤ w) (ha : ‖A‖ ≤ a) : Estimate H w a (pulse H w A) :=
  (pulse_splice H hw ha (le_refl ‖(0:Sq I)‖)).exactCost

theorem pulse_sum {X : Type} [Fintype X] (A : X → Sq I) (w : ℝ) :
    pulse H w (∑ x, A x) = ∑ x, pulse H w (A x) := by
  refine tendsto_nhds_unique (pulse_limit _ _ _)
    ((tendsto_finsetSum _ fun x _ => pulse_limit H w (A x)).congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [expand_one _ _ _ hn,spreadOne,Finset.mul_sum,Finset.sum_mul,Finset.smul_sum]
  exact sum_comm

end HHM.Word
