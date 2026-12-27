module

public import Mirror.Spatial
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Fourier continuity at every strictly positive rate. Only bounded weights on the torus and convergence at each displacement are needed. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open Plaquette.Crystal HHM.Ground
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

variable {ι : Type} {f : Filter ι} {D : ι → ℕ} {b : ι → ℝ}
    {F : Filter Box} {q : Params n m} {C : Data n m} {R : Record n}

def cosine (i : Fin n) (p : ℝ) (z : Point n) := Real.cos (p * z i)

def Record.kernel (R : Record n) (i j : Fin n) (p η : ℝ) :=
  R.T j - ∑' z, cosine i p z * R.response j j z η

def boxKernel (q : Params n m) (j : Fin n) (u : Box) (w : Grid n u.d → ℝ) (η : ℝ) :=
  force q j u - ∑ x, w x * localR q j j u x η

theorem kernel_zero (R : Record n) (i j : Fin n) (η : ℝ) :
    R.kernel i j 0 η = R.T j - ∑' z, R.response j j z η := by
  simp [Record.kernel,cosine]

theorem cosine_le (i : Fin n) (p : ℝ) (z : Point n) : |cosine i p z| ≤ 1 :=
  Real.abs_cos_le_one _

theorem cosine_tendsto {p : ℝ} {v : ι → ℝ} (hv : Tendsto v f (𝓝 p)) (i : Fin n) (z : Point n) :
    Tendsto (fun u => cosine i (v u) z) f (𝓝 (cosine i p z)) :=
  (Real.continuous_cos.tendsto _).comp (hv.mul_const (z i : ℝ))

namespace Dynamics
variable (h : Dynamics q F C R) (i j : Fin n) {η p : ℝ}
include h

theorem kernel_limit {v : Box → ℝ} (he : 0 < η) (hv : Tendsto v F (𝓝 η))
    (w : ∀ u : Box, Grid n u.d → ℝ)
    (hw : ∀ z, Tendsto (fun u => w u (red u.d z)) F (𝓝 (cosine i p z)))
    (hu : ∀ᶠ u in F, ∀ x, |w u x| ≤ 1) :
    Tendsto (fun u => boxKernel q j u (w u) (v u)) F (𝓝 (R.kernel i j p η)) :=
  (h.stress j).sub (h.spatial j j he hv w _ hw zero_le_one hu)

theorem optical_limit {v : Box → ℝ} (he : 0 < η) (hv : Tendsto v F (𝓝 η)) :
    Tendsto (fun u => boxKernel q j u (fun _ => 1) (v u)) F (𝓝 (R.kernel i j 0 η)) := by
  apply h.kernel_limit i j he hv
  · intro z; simp [cosine]; exact tendsto_const_nhds
  exact Eventually.of_forall fun _ _ => (by simp)

theorem continuous_kernel (he : 0 < η) :
    Continuous (fun p => R.kernel i j p η) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact tendsto_const_nhds.sub <| tendsto_tsum_of_dominated_convergence
    (f:=fun v z => cosine i v z * R.response j j z η) (h.summable j j he).norm
    (fun z => (cosine_tendsto tendsto_id i z).mul_const _) <| Eventually.of_forall fun v z => by
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (cosine_le ..)

end Dynamics
end HHM.RT
