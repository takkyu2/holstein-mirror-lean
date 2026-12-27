module

public import Mirror.ShiftRT
public import Mirror.AbelForm
public import Mirror.Circles
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Normalized real sine and cosine modes and their spectral monotonicity. -/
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

def cellsCount (n d : ℕ) : ℝ := Fintype.card (Grid n d)
theorem volume_pos (n d : ℕ) : 0 < cellsCount n d := by unfold cellsCount; positivity

theorem convolution (w : Grid n d → ℝ) :
    (∑ x : Grid n d, ∑ y, w (x-y)) = cellsCount n d * ∑ z, w z := by
  rw [sum_comm]
  have he (y : Grid n d) : ∑ x, w (x-y) = ∑ x, w x := Equiv.sum_comp (Equiv.subRight y) w
  simp only [he,sum_const,card_univ,nsmul_eq_mul,cellsCount]

variable (q : Params n m) (j : Fin n) (u : Box)

def flow := current m u.k q.r q.t q.ξ j (d:=u.d)
def profile (η : ℝ) (f : Grid n u.d → ℝ) :=
  abel (q.H u) u.β η (mix (flow q j u) f) (mix (flow q j u) f)

variable {η ν : ℝ}

theorem profile_sum (he : 0 < η) (f : Grid n u.d → ℝ) :
    profile q j u η f =
      ∑ x, ∑ y, f x * f y * localR q j j u (x-y) η := by
  rw [profile,abel_mix (q.symm u) u.β he]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    congrArg (f x * f y * ·) (abel_shift m u.k q.ω q.r q.t q.γ q.ξ u.β j j x y η)

theorem uniform_sum (he : 0 < η) (a : ℝ) :
    profile q j u η (fun _ => a) = a^2 * (cellsCount n u.d * ∑ z, localR q j j u z η) := by
  rw [profile_sum q j u he,← convolution (fun z => localR q j j u z η),sq]
  simp only [Finset.mul_sum]

theorem modes_sum (he : 0 < η) (i : Fin n) (p : ℝ) :
    profile q j u η (cosWave i p) + profile q j u η (sinWave i p) =
      cellsCount n u.d * ∑ z, cosWave i p z * localR q j j u z η := by
  rw [profile_sum q j u he,profile_sum q j u he,
    ← convolution (fun z => cosWave i p z * localR q j j u z η)]
  simp only [wave_sub,add_mul,sum_add_distrib]

theorem box_mono (hb : 0 ≤ u.β) (he : 0 < η) (hn : η ≤ ν) (i : Fin n) (p : ℝ) :
    boxKernel q j u (cosWave i p) η ≤ boxKernel q j u (cosWave i p) ν := by
  have hu (f : Grid n u.d → ℝ) : profile q j u ν f ≤ profile q j u η f :=
    abel_anti (q.symm u) hb he hn _
  have h := add_le_add (hu (cosWave i p)) (hu (sinWave i p))
  rw [modes_sum q j u (he.trans_le hn),modes_sum q j u he] at h
  exact sub_le_sub_left (le_of_mul_le_mul_left h (volume_pos ..)) _

namespace Dynamics
variable {q} (h : Dynamics q F C R) (i : Fin n) (p : ℝ)
include h

theorem rounded {v : Box → ℝ} (he : 0 < η) (hv : Tendsto v F (𝓝 η)) :
    Tendsto (fun u => boxKernel q j u (cosWave i p) (v u)) F (𝓝 (R.kernel i j p η)) := by
  apply h.kernel_limit i j he hv
  · intro z; simp_rw [cos_red]
    exact cosine_tendsto (round_limit (period_limit.comp h.large) p) i z
  exact Eventually.of_forall fun _ _ => Real.abs_cos_le_one _

theorem mono (he : 0 < η) (hn : η ≤ ν) : R.kernel i j p η ≤ R.kernel i j p ν := by
  have := h.proper
  exact le_of_tendsto_of_tendsto (h.rounded j i p he tendsto_const_nhds)
    (h.rounded j i p (he.trans_le hn) tendsto_const_nhds)
    ((h.cold.eventually (eventually_ge_atTop 0)).mono fun u hb => box_mono q j u hb he hn i p)

end Dynamics
end HHM.RT
