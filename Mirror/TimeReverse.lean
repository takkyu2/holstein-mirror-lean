module

public import Mirror.Wrap
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Transpose of a single pulse. A finite left-endpoint sum and its reflected right-endpoint sum differ only by the two endpoints. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Mirror Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open Filter Topology
namespace HHM.Word
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {H : Sq I} (h : H.IsSymm)
include h

theorem pulseN_tr (w : ℝ) (A : Sq I) {n : ℕ} (hn : 0 < n) :
    (pulseN H w A n)ᵀ - pulseN H w Aᵀ n =
      dt n • (spreadOne H Aᵀ w 0 - spreadOne H Aᵀ w w) := by
  let F (i : ℕ) := spreadOne H Aᵀ w (i * (dt n*w))
  have he (j : Fin n) : (spreadOne H A w (offset w j.rev))ᵀ = F j.val := by
    have hh : w-offset w j.rev = j.val * (dt n*w) := by
      rw [offset,Fin.val_rev,Nat.cast_sub (by omega)]
      push_cast
      unfold dt
      field_simp
      ring
    simp only [F,spreadOne,transpose_mul,heat_tr,h.eq,← hh,sub_sub_cancel,Matrix.mul_assoc]
  have hu (j : Fin n) : spreadOne H Aᵀ w (offset w j) = F (j.val+1) := by
    simp [F,offset]
  rw [expand_one H _ _ hn,expand_one H _ _ hn,transpose_sum,← Equiv.sum_comp Fin.revPerm]
  simp only [Fin.revPerm_apply,transpose_smul,he,hu,← sum_sub_distrib,← smul_sub,← Finset.smul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => F i-F (i+1)),sum_range_sub']
  simp only [F,Nat.cast_zero,zero_mul,← mul_assoc,dt,mul_inv_cancel₀ (by positivity : (n:ℝ)≠0),
    one_mul]

theorem pulse_tr (w : ℝ) (A : Sq I) :
    (pulse H w A)ᵀ = pulse H w Aᵀ := by
  have hp : Tendsto dt atTop (𝓝 0) := dt_pos.mono_right nhdsWithin_le_nhds
  have ht : Tendsto (fun n => (pulseN H w A n)ᵀ) atTop (𝓝 ((pulse H w A)ᵀ)) :=
    (show Continuous (fun M : Sq I => Mᵀ) from continuous_id.matrix_transpose).continuousAt.tendsto.comp (pulse_limit H w A)
  have he := hp.smul (tendsto_const_nhds
    (x:=spreadOne H Aᵀ w 0-spreadOne H Aᵀ w w))
  rw [zero_smul] at he
  apply sub_eq_zero.mp
  exact tendsto_nhds_unique (ht.sub (pulse_limit ..)) (he.congr'
    ((eventually_gt_atTop 0).mono fun _ hn => (pulseN_tr h w A hn).symm))

theorem burst_tr (δ l t r : ℝ) (A B : Sq I) :
    (burst H δ l t r A B)ᵀ = burst H δ r t l Bᵀ Aᵀ := by
  simp only [burst,transpose_mul,heat_tr,h.eq,pulse_tr h,Matrix.mul_assoc]

omit [Nonempty I] in
theorem wrap_tr (s : ℝ) (A : Sq I) : (wrap H s A)ᵀ = wrap H s Aᵀ := by
  simp only [wrap,transpose_mul,heat_tr,h.eq,Matrix.mul_assoc]

end HHM.Word
