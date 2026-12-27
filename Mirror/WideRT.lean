module

public import Mirror.TubeSlope
public import Mirror.DensityLower
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform estimates for a long rectangular profile whose transverse width is at least the cube of its longitudinal scale. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open Plaquette.Crystal HHM.Ground
namespace HHM.RT.Rod
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d R W : ℕ}

structure Wide (d R W : ℕ) : Prop where
  pos : 1 ≤ R
  line : 4*R ≤ 2*(d+1)
  thick : R^3 ≤ W
  fits : W ≤ 2*(d+1)

namespace Wide
variable {i j : Fin n} (h : Wide d R W)
include h

theorem height : (1:ℝ) ≤ R := by exact_mod_cast h.pos
theorem width : (1:ℝ) ≤ W := by
  exact_mod_cast (one_le_pow₀ h.pos (n:=3)).trans h.thick

theorem stretch : (R:ℝ)^3 ≤ W := by exact_mod_cast h.thick

theorem cross (hi : i ≠ j) :
    (R:ℝ) * (∑ x, |grad (trial j d R W) i x|) ≤ 4*breadth n W := by
  have hh := cross_change hi h.fits (bipolar R)
  rw [slab_l1 h.fits,bipolar_sum h.line] at hh
  apply le_of_mul_le_mul_right _ (by linarith only [h.width] : 0 < (W:ℝ))
  unfold trial
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) R),
    mul_le_mul_of_nonneg_left h.stretch (show 0 ≤ breadth n W by unfold breadth; positivity)]

theorem cross' (hi : i ≠ j) :
    (∑ x, |grad (trial j d R W) i x|) ≤ 4*breadth n W :=
  le_trans (le_mul_of_one_le_left (sum_nonneg fun _ _ => abs_nonneg _) h.height) (h.cross hi)

theorem total (j : Fin n) :
    variation (trial j d R W) ≤ n*(4*R*breadth n W) := by
  have hh (i : Fin n) : (∑ x, |grad (trial j d R W) i x|) ≤ 4*R*breadth n W := by
    by_cases he : i = j
    · subst i; exact (longitudinal j h.line h.fits).1.le
    exact (h.cross' he).trans (mul_le_mul_of_nonneg_right
      (by linarith only [h.height]) (by unfold breadth; positivity))
  refine (sum_le_sum (s:=univ) fun i _ => hh i).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem total_sq (j : Fin n) :
    (R:ℝ)^3 * breadth n W ≤ squareSum (trial j d R W) := by
  rw [trial,slab_l2 h.fits]
  exact mul_le_mul_of_nonneg_right (bipolar_squares h.line) (by unfold breadth; positivity)

theorem total_abs (j : Fin n) :
    (∑ x, |trial j d R W x|) = 2*(R:ℝ)^2 * breadth n W := by
  rw [trial,slab_l1 h.fits,bipolar_sum h.line]

theorem in_support (j : Fin n) {x : Grid n d} (hx : trial j d R W x ≠ 0) :
    ∃ z ∈ block n (4*R+W), red d z = x := by
  rw [trial,slab,cross_mask,ne_eq] at hx
  split at hx
  · next h' =>
    have hh := bipolar_support h.line hx
    refine ⟨fun i => ((x i).val:ℤ),?_,?_⟩
    · rw [in_block,rad,Finset.sup_le_iff]
      intro i _
      simp only [Int.natAbs_natCast]
      by_cases he : i = j
      · subst i; omega
      have : (x i).val < W := h' i he
      omega
    funext i
    exact (Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)
  exact (hx rfl).elim

theorem trial_step (j : Fin n) (x : Grid n d) :
    |trial j d R W x| ≤ trial j d R W x ^ 2 := by
  rw [trial,slab,cross_mask]
  split
  · exact bipolar_step h.line _
  norm_num

end Wide

theorem trial_size (j : Fin n) (x : Grid n d) (R W : ℕ) :
    |trial j d R W x| ≤ R := by
  rw [trial,slab,cross_mask]
  split
  · exact bipolar_size ..
  rw [abs_zero]; positivity

end HHM.RT.Rod
