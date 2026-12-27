module

public import Mirror.CirclePair
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The positive Matsubara coefficient is the same Abel form with the second insertion transposed. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped Kronecker
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] {u : Signed (I × I) J} {P Q : X → X → Sq J} {H : Sq J}

variable {β ν : ℝ}

theorem clock_limit (h : H.IsSymm) (hb : 0 < β) (hv : 0 < ν) (hh : Harmonic β ν)
    (A B : Sq J) :
    Tendsto (clockSum H β ν A B) atTop (𝓝 (abel H β ν A Bᵀ)) := by
  rw [abel_modes h β hv,spectral,fourier_transpose]
  have he := tendsto_finsetSum univ (fun i (_ : i ∈ (univ : Finset J)) =>
    tendsto_finsetSum univ fun j (_ : j ∈ (univ : Finset J)) =>
      ((circle_limit hb hv hh (level h i) (level h j)).mul_const (fourier h A i j)).mul_const
        ((fourier h B)ᵀ i j))
  refine (he.div_const (partition H β)).congr' (Eventually.of_forall fun n => ?_)
  simp only [clockSum,pair_modes h,transpose_apply,← mul_div_assoc,← Finset.sum_div,
    Finset.mul_sum,Finset.sum_mul]
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

theorem cross_pos [Nonempty J] (h : H.IsSymm) (hp : Reflects u H)
    (hb : 0 < β) (hv : 0 < ν) (hh : Harmonic β ν) (A : Sq I) :
    0 ≤ abel H β ν (twin u A 1) (twin u 1 A)ᵀ :=
  ge_of_tendsto (clock_limit h hb hv hh _ _) (Eventually.of_forall (clock_pos h hp hb hh A))

end HHM.RT
