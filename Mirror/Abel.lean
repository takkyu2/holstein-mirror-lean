module

public import Mirror.Kubo
public import Mirror.SineLaplace
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A real-time integral on the positive axis. Its spectral expression has the same frequency weight for every orientation of the two observables. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped ComplexConjugate
open MeasureTheory
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {H : Sq I} {A B : CM I} {s : ℝ}

def abel (H : Sq I) (β η : ℝ) (X Y : Sq I) :=
  ∫ s in Set.Ioi (0:ℝ), Real.exp (-η*s) * line H β s X Y

variable {η : ℝ}

theorem abel_modes (h : H.IsSymm) (β : ℝ) (hη : 0 < η) (X Y : Sq I) :
    abel H β η X Y = spectral h β (response η) X Y := by
  let c := fun i j => weight β (level h i) (level h j) * fourier h X i j * fourier h Y i j
  let f := fun (i j : I) (s : ℝ) => Real.exp (-η*s) *
      Real.sin (s*(level h j-level h i)) * c i j
  have hi (i j : I) : IntegrableOn (f i j) (Set.Ioi 0) :=
    (sine_laplace hη _).1.integrable.mul_const _
  have he (s : ℝ) : Real.exp (-η*s) * line H β s X Y =
      (∑ i, ∑ j, f i j s) / partition H β := by
    rw [line_modes h,spectral,← mul_div_assoc,Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => by unfold f c; ring
  simp only [abel,he,integral_div,spectral]
  congr 1
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (hi i j).integrable)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (hi i j).integrable)]
  refine sum_congr rfl fun j _ => ?_
  unfold f
  rw [integral_mul_const,(sine_laplace hη _).2]
  unfold c; ring

theorem abel_symm (h : H.IsSymm) (β : ℝ) (hη : 0 < η) (X Y : Sq I) :
    abel H β η X Y = abel H β η Y X := by
  rw [abel_modes h _ hη,abel_modes h _ hη,spectral,spectral]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_right_comm ..

theorem abel_integrable [Nonempty I] (h : H.IsSymm) (β : ℝ) (hη : 0 < η) (X Y : Sq I) :
    IntegrableOn (fun s => Real.exp (-η*s) * line H β s X Y) (Set.Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hη) 0).integrable.mul_const
    (2*‖X‖*‖Y‖)).mono' (by
      have ht := line_cont H β X Y
      exact (Continuous.mul (by fun_prop) ht).aestronglyMeasurable) ?_
  filter_upwards with s
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (line_le h β s X Y) (Real.exp_pos _).le

end HHM.RT
