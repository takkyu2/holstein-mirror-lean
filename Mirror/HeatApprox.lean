module

public import Mirror.SpectralFit
public import Mirror.MomentsCut
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Every polynomial in the unit-time heat kernel acts strongly. First-moment control extends this result to arbitrary continuous scalar contractions. -/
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
    {A B H : ∀ k, Sq (M k)} {k l n : ℕ} {C : ℝ}

open HHM.RT
variable (h : T.Domain H)

theorem poly_act (u : HS Ω) (p : Polynomial ℝ) :
    ∃ v, Tendsto (fun k => actHS (T.loc k)
      (func (h.1 k) (fun x => p.eval (Real.exp (-x)))) u) atTop (𝓝 v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨v,hv⟩ := hp
    obtain ⟨w,hw⟩ := hq
    refine ⟨v+w,?_⟩
    simpa only [Polynomial.eval_add,func_add,actHS,Matrix.add_mul,put_add] using hv.add hw
  | monomial n a =>
    have hh : CauchySeq (fun k => actHS (T.loc k) (heat (H k) n) u) := by
      cases n with
      | zero =>
        simp only [Nat.cast_zero,heat_zero,actHS,one_mul]
        exact (T.truncate u).cauchySeq
      | succ n => exact right_heat h (by positivity) u
    obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hh
    refine ⟨a • v,?_⟩
    simpa only [Polynomial.eval_monomial,func_heat,actHS,Matrix.smul_mul,put_scale]
      using hv.const_smul a

theorem cauchy_error {V : Type} [MetricSpace V] (f : ℕ → V)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ g : ℕ → V,
      CauchySeq g ∧ ∀ᶠ n in atTop, dist (f n) (g n) ≤ ε) : CauchySeq f := by
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  obtain ⟨g,hg,hf⟩ := hc (ε/3) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hf
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp hg (ε/3) (by positivity)
  refine ⟨max M N,fun i hi j hj => ?_⟩
  have hq := dist_triangle4 (f i) (g i) (g j) (f j)
  rw [dist_comm (g j) (f j)] at hq
  linarith only [hq,hN i (le_trans (le_max_right ..) hi),hN j (le_trans (le_max_right ..) hj),
    hM i (le_trans (le_max_left ..) hi) j (le_trans (le_max_left ..) hj)]

theorem fixed_func {f : ℝ → ℝ} (hf : Continuous f) (hc : ∀ x, |f x| ≤ 1)
    (D : Sq (M n)) :
    CauchySeq fun k => actHS (T.loc k) (func (h.1 k) f) (put (T.loc n) D) := by
  apply cauchy_error
  intro ε he
  obtain ⟨B,hb,hh⟩ := edge h
  let c := (Dᵀ * (H n * D)).trace + (B+1)*(Dᵀ * D).trace
  obtain ⟨δ,hd,h1,h2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ^2 * c ≤ ε^2 := by
    have hd : Tendsto (fun δ : ℝ => δ^2*c) (𝓝[>] 0) (𝓝 (0^2*c)) :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).mul_const _
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] at hd
    have h0 : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
    have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, x ≤ 1 :=
      (eventually_le_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
    exact (h0.and (h1.and (hd.eventually (ge_mem_nhds (sq_pos_of_pos he))))).exists
  obtain ⟨p,hp⟩ := clamp B hb hf hc hd h1
  obtain ⟨_,hu⟩ := poly_act h (put (T.loc n) D) p
  refine ⟨_,hu.cauchySeq,?_⟩
  filter_upwards [eventually_ge_atTop n] with k hk
  apply le_of_sq_le_sq _ he.le
  have hr := cost_err (h.1 k) (T.loc k) (clip (T.loc k) (put (T.loc n) D))
    f (fun x => p.eval (Real.exp (-x))) δ (B+1) (fun i => hp _ (hh _ i))
  rw [mass_stable hk D h.2.1,size_stable T hk D] at hr
  exact hr.trans h2

end HHM.Full.Tower
