module

public import Mirror.DampedNet
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Pass Fourier sums or current autocorrelations through an arbitrary joint limit. -/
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

def extend (f : Grid n d → ℝ) (z : Point n) :=
  if rep (red d z) = z then f (red d z) else 0

theorem extend_sum (f : Grid n d → ℝ) : ∑' z, extend f z = ∑ x, f x := by
  rw [tsum_eq_sum (s:=univ.image rep) (f:=extend f),sum_image rep_inj.injOn]
  · exact sum_congr rfl fun x _ => by rw [extend,reduce_rep,ite_eq_left rfl]
  intro z hz
  exact ite_eq_right fun he => hz (mem_image.mpr ⟨_,mem_univ _,he⟩)

theorem allowance {η : ℝ} (he : 0 < η) : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ 2*a < η :=
  ⟨min 1 (η/4),lt_min zero_lt_one (by positivity),min_le_left _ _,
    by linarith only [he,min_le_right (1:ℝ) (η/4)]⟩

namespace Dynamics
variable (h : Dynamics q F C R) (j k : Fin n) {η M : ℝ}
include h

theorem spatial {v : Box → ℝ} (he : 0 < η) (hv : Tendsto v F (𝓝 η))
    (w : ∀ u : Box, Grid n u.d → ℝ) (g : Point n → ℝ)
    (hw : ∀ z, Tendsto (fun u => w u (red u.d z)) F (𝓝 (g z)))
    (hm : 0 ≤ M) (hu : ∀ᶠ u in F, ∀ x, |w u x| ≤ M) :
    Tendsto (fun u => ∑ x, w u x * localR q j k u x (v u)) F
      (𝓝 (∑' z, g z * R.response j k z η)) := by
  obtain ⟨a,ha,h1,he'⟩ := allowance he
  simp_rw [← extend_sum]
  apply tendsto_tsum_of_dominated_convergence
    (((exp_shell (half_pos ha) n).mul_left (8/a)).mul_left M)
  · intro z
    apply ((hw z).mul (h.abel_limit j k z he hv)).congr'
    filter_upwards [h.large.eventually (rep_red z)] with u hr
    rw [extend,ite_eq_left hr]
  filter_upwards [hu,h.fits,hv.eventually (lt_mem_nhds he')] with u hw' hf hy
  intro z
  simp only [extend,Real.norm_eq_abs]
  split
  · next hr =>
    rw [abs_mul]
    apply mul_le_mul (hw' _) _ (abs_nonneg _) hm
    simpa only [sub_zero,hr] using! abel_decay j k (red u.d z) 0 hf.shape q.hw (rate_ht q)
      u.k q.r u.β ha h1 hy.le
  rw [abs_zero]
  unfold tailWeight; positivity

theorem summable (he : 0 < η) : Summable fun z => R.response j k z η := by
  obtain ⟨a,ha,h1,he'⟩ := allowance he
  exact Summable.of_norm_bounded ((exp_shell (half_pos ha) n).mul_left (8/a)) fun z =>
    by rw [Real.norm_eq_abs]; exact h.decay j k z ha h1 he'.le

end Dynamics
end HHM.RT
