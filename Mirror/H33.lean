module

public import Mirror.LongWave
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The real-time transverse current response kernel. Its time integral and spatial sum are absolutely convergent and may be interchanged. -/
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

open MeasureTheory

def Record.spaceTime (R : Record n) (i j : Fin n) (p η : ℝ) (z : Point n) (s : ℝ) :=
  Real.exp (-η*s) * (cosine i p z * R.L j j z s)

namespace Dynamics
variable (h : Dynamics q F C R) (i j : Fin n) (p : ℝ) {η : ℝ}
include h

theorem absolute_space (s : ℝ) :
    Summable fun z => cosine i p z * R.L j j z s := by
  refine Summable.of_norm_bounded
    (((geo_shell n (by norm_num : (0:ℝ) < 1/2) (by norm_num)).mul_left 8).mul_right
      (Real.exp |s|)) ?_
  intro z
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cosine_le ..)).trans (h.time_decay j j z s)

theorem absolute (he : 0 < η) :
    (∀ z, IntegrableOn (R.spaceTime i j p η z) (Set.Ioi 0)) ∧
    Summable (fun z => ∫ s in Set.Ioi (0:ℝ), ‖R.spaceTime i j p η z s‖) := by
  obtain ⟨a,ha,h1,he'⟩ := allowance he
  let g (z : Point n) (s : ℝ) := (8*tailWeight (a/2) z)*Real.exp (-a*s)
  have hh (z : Point n) : IntegrableOn (g z) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).integrable.const_mul _
  have hb (z : Point n) : ∀ᵐ s ∂volume.restrict (Set.Ioi 0),
      ‖R.spaceTime i j p η z s‖ ≤ g z s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Record.spaceTime,Real.norm_eq_abs,mul_left_comm,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cosine_le ..)).trans
      (h.integrand j j z ha h1 he'.le s (le_of_lt hs))
  have hi (z : Point n) : IntegrableOn (R.spaceTime i j p η z) (Set.Ioi 0) := by
    apply (hh z).integrable.mono' _ (hb z)
    exact (Continuous.mul (by fun_prop)
      (continuous_const.mul ((h.limits j j z).cont (rate_pos q)))).aestronglyMeasurable
  refine ⟨hi,Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    ((exp_shell (half_pos ha) n).mul_left (8/a))⟩
  intro z
  refine (integral_mono_ae (hi z).integrable.norm (hh z) (hb z)).trans ?_
  unfold g
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos ha),mul_zero,Real.exp_zero,
    neg_div_neg_eq]
  exact le_of_eq (by ring)

theorem H33 (he : 0 < η) :
    R.kernel i j p η = R.T j - ∫ s in Set.Ioi (0:ℝ),
      Real.exp (-η*s) * ∑' z, cosine i p z * R.L j j z s := by
  obtain ⟨ha,hb⟩ := h.absolute i j p he
  have hi := integral_tsum_of_summable_integral_norm
    (F:=R.spaceTime i j p η) (fun z => (ha z).integrable) hb
  simp only [Record.spaceTime,tsum_mul_left] at hi
  rw [Record.kernel,← hi]
  congr 1
  apply tsum_congr
  intro z
  simp only [Record.response,damping,mul_left_comm (Real.exp _),integral_const_mul]

end Dynamics
end HHM.RT
