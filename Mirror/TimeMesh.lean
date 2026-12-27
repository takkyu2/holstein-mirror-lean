module

public import Mirror.RoundTrace
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A geometric sum on the time mesh. The denominator is divided by the mesh before passing to the limit. -/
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

variable {β : ℝ}

theorem pitch_limit (β : ℝ) : Tendsto (pitch β) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

def deltaExp (z : ℂ) (d : ℝ) := (Complex.exp (z*d)-1)/d

theorem delta_limit (hb : 0 < β) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun n => deltaExp z (pitch β n)) atTop (𝓝 z) := by
  have ht : Tendsto (fun n => z*(pitch β n : ℂ)) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using ((Complex.continuous_ofReal.tendsto _).comp (pitch_limit β)).const_mul z
    exact Eventually.of_forall fun n => mul_ne_zero hz (Complex.ofReal_ne_zero.mpr (pitch_pos hb n).ne')
  have he := ((Complex.hasDerivAt_exp 0).tendsto_slope_zero.comp ht).const_mul z
  rw [Complex.exp_zero,mul_one] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,zero_add,smul_eq_mul,deltaExp]
  have hh := Complex.ofReal_ne_zero.mpr (pitch_pos hb n).ne'
  field_simp

theorem series_circle (hb : 0 < β) (z : ℂ) (n : ℕ) :
    (↑(pitch β n) * ∑ i : Fin (n+1), Complex.exp (z*↑(i.val*pitch β n))) *
      deltaExp z (pitch β n) = Complex.exp (z*β)-1 := by
  have hx := Complex.ofReal_ne_zero.mpr (pitch_pos hb n).ne'
  have ha (k : ℕ) : Complex.exp (z*↑((k:ℝ)*pitch β n)) =
      Complex.exp (z*↑(pitch β n))^k := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hc : Complex.exp (z*↑(pitch β n))^(n+1) = Complex.exp (z*β) := by
    rw [← ha,pitch_eq]
  simp only [ha]
  rw [Fin.sum_univ_eq_sum_range (fun i => Complex.exp (z*↑(pitch β n))^i),
    deltaExp,← mul_div_assoc,mul_assoc,geom_sum_mul,hc,mul_div_cancel_left₀ _ hx]

theorem mesh_limit (hb : 0 < β) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun n => ↑(pitch β n) * ∑ i : Fin (n+1), Complex.exp (z*↑(i.val*pitch β n)))
      atTop (𝓝 ((Complex.exp (z*β)-1)/z)) := by
  have hh := delta_limit hb hz
  refine (tendsto_const_nhds.div hh hz).congr' ?_
  filter_upwards [hh.eventually (isOpen_ne.mem_nhds hz)] with n hn
  exact (div_eq_iff hn).mpr (series_circle hb z n).symm

end HHM.RT
