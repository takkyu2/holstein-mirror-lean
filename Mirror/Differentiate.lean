module

public import Mirror.Scaled
public import Mirror.TrigWave
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Strong differentiation of the two components at any input on which the finite generators converge. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
namespace HHM.Full.Tower
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {M : ℕ → Type} {Ω : Type} {T : Tower M Ω}
  [DecidableEq Ω] [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
    {A B H : ∀ k, Sq (M k)} {k l n : ℕ} {R : ℝ}

open HHM.RT
variable {X Y : End Ω}

theorem Realizes.at_constant (c : ℝ) (h : T.Realizes (fun _ => c • 1) X) (u : HS Ω) :
    X u = c • u := by
  refine tendsto_nhds_unique (h.fixed u) ?_
  simpa only [actHS,Matrix.smul_mul,one_mul,put_scale] using (T.truncate u).const_smul c

theorem view_at_zero {f : ℝ → ℝ} {F : ℝ → End Ω} (h : T.Domain H)
    (hv : ∀ t, T.Realizes (fun k => func (h.1 k) (fun x => f (t*x))) (F t)) (u : HS Ω) :
    F 0 u = f 0 • u := by
  have hh := hv 0
  simp only [zero_mul,func_const] at hh
  exact hh.at_constant _ u

variable [∀ k, Nonempty (M k)]

theorem Domain.derivative {f g : ℝ → ℝ} {F : ℝ → End Ω} (h : T.Domain H)
    (hv : ∀ t, T.Realizes (fun k => func (h.1 k) (fun x => f (t*x))) (F t))
    (hg : ∀ x, f x - f 0 = g x * x) (hgc : Continuous g) (hgb : ∀ x, |g x| ≤ 1)
    {u v : HS Ω} (hu : Tendsto (fun k => actHS (T.loc k) (H k) u) atTop (𝓝 v)) :
    HasDerivAt (fun t => F t u) (g 0 • v) 0 := by
  obtain ⟨G,hG⟩ := h.view hgc hgb
  have he (s : ℝ) : F s u - F 0 u = s • G s v := by
    have hw := (hG s) (B:=fun k => H k * clip (T.loc k) u) hu
    have hl := ((hv s).sub (hv 0)).fixed u
    simp only [actHS,func_slope _ hg,Matrix.smul_mul,Matrix.mul_assoc,put_scale,
      _root_.sub_apply] at hl
    exact tendsto_nhds_unique hl (hw.const_smul _)
  rw [hasDerivAt_iff_tendsto_slope_zero,← view_at_zero h hG]
  refine ((view_zero h hgc hgb hG v).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s ≠ 0 at hs
  rw [zero_add,he,inv_smul_smul₀ hs]

structure Oscillation (T : Tower M Ω) (H : ∀ k, Sq (M k)) (C S : ℝ → End Ω) : Prop where
  domain : T.Domain H
  cos : ∀ s, T.Realizes (fun k => cosOp (domain.1 k) s) (C s)
  sin : ∀ s, T.Realizes (fun k => sinOp (domain.1 k) s) (S s)

theorem Domain.oscillation (h : T.Domain H) : ∃ C S, T.Oscillation H C S := by
  obtain ⟨C,hC⟩ := h.view Real.continuous_cos Real.abs_cos_le_one
  obtain ⟨S,hS⟩ := h.view Real.continuous_sin Real.abs_sin_le_one
  exact ⟨C,S,h,hC,hS⟩

variable {C S : ℝ → End Ω} (h : T.Oscillation H C S)
include h

theorem Oscillation.der {u v : HS Ω}
    (hu : Tendsto (fun k => actHS (T.loc k) (H k) u) atTop (𝓝 v)) :
    HasDerivAt (fun t => C t u) 0 0 ∧ HasDerivAt (fun t => S t u) v 0 := by
  have hc : Continuous slopeCos := by unfold slopeCos; fun_prop
  have he : ∀ x, Real.sin x - Real.sin 0 = Real.sinc x * x := by simp [sin_slope]
  constructor
  · simpa only [slopeCos_zero,zero_smul] using h.domain.derivative (f:=Real.cos)
      h.cos (fun x => by rw [Real.cos_zero,cos_slope]) hc slopeCos_bound hu
  simpa only [Real.sinc_zero,one_smul] using h.domain.derivative
    h.sin he Real.continuous_sinc Real.abs_sinc_le_one hu

end HHM.Full.Tower
