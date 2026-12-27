module

public import Mirror.BlurLoss
public import Mirror.Readout
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Skew transverse averages over distinct sites have energy cost inversely proportional to their number. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Mirror Plaquette.Lattice.Time HHM.Atom
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I E R : Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype R]
    {K : ℕ} (G : HHM.System I E K) {t : ℝ}

def gather (K : ℕ) (p : R → I) := avg fun i => axisY (p i) K

theorem gather_norm [Nonempty R] (K : ℕ) (p : R → I) : ‖gather K p‖ ≤ 1 :=
  Cells.avg_norm fun _ => Y_norm ..

theorem gather_skew (K : ℕ) (p : R → I) : (gather K p)ᵀ = -gather K p := by
  simp only [gather,avg,transpose_smul,transpose_sum,Y_tr,sum_neg_distrib,smul_neg]

theorem speed_Y (ht : |t| ≤ 10^(-50:ℤ)) (x : I) :
    ‖lie (G.ham t) (axisY x K)‖ ≤ 1 := by
  have hi : ‖G.incident t x‖ ≤ |t| * 4096 := G.toNet.slit_norm K G.r t x
  have he : G.ham t = G.rest t x + siteHam K G.ω x + G.incident t x := by
    rw [← G.cut_eq,HHM.System.cut,sub_add_cancel]
  have hc : Commute (siteHam K G.ω x) (axisY x K) := by
    rw [← ZX]; exact (HHM.System.site_Z ..).mul_right (HHM.System.site_X ..)
  rw [he,lie_both,lie_both,lie_eq_zero (G.cut_skip t x).Y,lie_eq_zero hc,zero_add,zero_add]
  refine (lie_norm _ _).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2)) (Y_norm ..)
    (norm_nonneg _) (by positivity)).trans ?_)
  norm_num at ht ⊢; linarith only [ht]

theorem far_Y (t : ℝ) {x y : I} (h : x ∉ G.grow {y}) :
    lie (axisY x K) (lie (G.ham t) (axisY y K)) = 0 := by
  have he : G.On {y} (axisY y K) := fun _ hh => off_Y (mt mem_singleton.mpr hh)
  exact lie_eq_zero ((he.ham t) x h).Y.symm

theorem gather_cost [Nonempty R] (ht : |t| ≤ 10^(-50:ℤ)) (β : ℝ)
    {p : R → I} (hp : Function.Injective p) :
    cost (G.ham t) β (gather K p) (gather K p) ≤ 1026 / (Fintype.card R:ℝ) := by
  classical
  let B := fun i => axisY (p i) K
  rw [cost,gather_skew,lie_neg,map_neg]
  change -(G.avg t β (double (G.ham t) (avg B))) ≤ _
  rw [double_avg]
  have hh : -(1026 / (Fintype.card R:ℝ)) ≤
      avg fun j => avg fun i => G.avg t β (lie (B i) (lie (G.ham t) (B j))) := by
    refine (avg_const (X:=R) _).symm.le.trans (avg_mono fun j => ?_)
    let s := univ.filter (fun i => p i ∈ G.grow {p j})
    have hs : s.card ≤ 513 := by
      have hsub : s.image p ⊆ G.grow {p j} := by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hi).2
      rw [← card_image_of_injective s hp]
      exact (card_le_card hsub).trans ((G.growing_card _).trans (by simp))
    let v := fun i => G.avg t β (lie (B i) (lie (G.ham t) (B j)))
    have hc (i : R) : -2 ≤ v i := by
      refine le_trans ?_ (abs_le.mp ((G.law t β).bound _)).1
      rw [neg_le_neg_iff]
      refine (lie_norm _ _).trans ?_
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (Y_norm ..) (by norm_num : (0:ℝ) ≤ 2))
        (speed_Y G ht _) (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have hx : (∑ i, v i) = ∑ i ∈ s, v i := by
      symm
      apply sum_subset (subset_univ _)
      intro i _ hi
      have hn : p i ∉ G.grow {p j} := fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
      unfold v B
      rw [far_Y G _ hn,map_zero]
    change _ ≤ avg v
    rw [avg,smul_eq_mul,div_eq_inv_mul,← mul_neg,hx]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans ?_ (sum_le_sum fun i _ => hc i)
    rw [sum_const,nsmul_eq_mul]
    linarith only [show (s.card:ℝ) ≤ 513 by exact_mod_cast hs]
  exact neg_le.mp hh

end HHM.RT
