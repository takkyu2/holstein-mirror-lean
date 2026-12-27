module

public import Mirror.CompareRT
public import Mirror.AbelForm
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The screened energy form is positive and gives the exact stress minus paramagnetic decomposition for a density. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped ComplexConjugate
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {H : Sq I} {A B : CM I} {s : ℝ}

def screened (H : Sq I) (β η : ℝ) (X Y : Sq I) := η^2 * abel H β η X Y
def damp (η d : ℝ) := η^2 * response η d

variable {η β : ℝ}

theorem screened_modes (h : H.IsSymm) (β : ℝ) (he : 0 < η) (X Y : Sq I) :
    screened H β η X Y = spectral h β (damp η) X Y := by
  simp only [screened,abel_modes h β he,spectral,damp,← mul_div_assoc,Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem screened_pos [Nonempty I] (h : H.IsSymm) (hb : 0 ≤ β) (he : 0 < η) (X : Sq I) :
    0 ≤ screened H β η X X := mul_nonneg (sq_nonneg _) (abel_pos h hb he X)

theorem damp_eq (he : 0 < η) (d : ℝ) :
    damp η d = d - d^2*response η d := by
  rw [damp,response]
  have hn : 0 < d^2+η^2 := by positivity
  field_simp; ring

theorem energy_split (h : H.IsSymm) (β : ℝ) (he : 0 < η) (X Y : Sq I) :
    screened H β η X Y = cost H β X Y - abel H β η (lie X H) (lie Y H) := by
  rw [screened_modes h β he,cost_modes h,abel_modes h β he,lie_flip X,lie_flip Y,
    spectral,spectral,spectral,← sub_div,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  have hn (Z : Sq I) : fourier h (-Z) = -fourier h Z := by
    simp only [fourier,act,neg_mul,mul_neg]
  exact sum_congr rfl fun j _ => by
    rw [hn,hn,Matrix.neg_apply,Matrix.neg_apply,energy_comm,energy_comm,damp_eq he,id]
    ring

end HHM.RT
