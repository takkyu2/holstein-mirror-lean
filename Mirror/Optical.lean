module

public import Mirror.RodSpatial
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The screened density per longitudinal gradient energy converges to the optical kernel. This step takes no zero-frequency limit. -/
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

variable {F : Filter Box} {m : ℕ} {q : Params n m} {C : Data n m} {D : Record n} {η : ℝ}

theorem kernel_run (h : Dynamics q F C D) (he : 0 < η) (i j : Fin n) :
    Tendsto (fun s => work q s.2 (test j s) η / scale n s.1 (width s.1))
      (sequence F) (𝓝 (D.kernel i j 0 η)) := by
  simp only [Record.kernel,cosine,zero_mul,Real.cos_zero,one_mul]
  refine ((tension_limit h j).sub (sum_limit h he j)).congr' (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [ward_eq _ _ _ he,sub_div]
  simp only [blockResponse,normalized,test,Finset.sum_div,div_mul_eq_mul_div]

theorem optical (h : Dynamics q F C D) (he : 0 < η) (i j : Fin n) :
    10^(-8:ℤ) * (m*q.J) ≤ D.kernel i j 0 η := by
  have := exists_run h.toLimit
  exact ge_of_tendsto (kernel_run h he i j) (lower_run h.toLimit he j)

end HHM.RT.Rod
