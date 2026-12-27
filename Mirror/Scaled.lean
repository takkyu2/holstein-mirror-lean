module

public import Mirror.StrongMap
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform control of the strong spectral calculus near zero by a first-moment tail, followed by density. -/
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

theorem scalar_cut {f : ℝ → ℝ} (hf : Continuous f) (hc : ∀ x, |f x| ≤ 1)
    {B ε : ℝ} (hb : 0 ≤ B) (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x, -B ≤ x →
      (f (t*x) - f (0*x))^2 ≤ ε^2 * (x+(B+1)) := by
  obtain ⟨δ,hd,hu⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x:=0)) ε he
  have hl : Tendsto (fun t : ℝ => |t| * (B+4/ε^2)) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x:=𝓝 (0:ℝ))).abs.mul_const (B+4/ε^2)
  filter_upwards [hl.eventually (gt_mem_nhds hd)] with t ht
  intro x hx
  rw [zero_mul]
  by_cases hk : x ≤ 4/ε^2
  · have hm : |x| ≤ B+4/ε^2 :=
      abs_le.mpr ⟨by linarith only [hx,show 0 ≤ 4/ε^2 by positivity],by linarith⟩
    have hw : dist (t*x) 0 < δ := by
      rw [Real.dist_eq,sub_zero,abs_mul]
      exact (mul_le_mul_of_nonneg_left hm (abs_nonneg _)).trans_lt ht
    have hh := hu hw
    rw [Real.dist_eq] at hh
    exact (sq_le_sq.mpr (by rw [abs_of_pos he]; exact hh.le : |f (t*x) - f 0| ≤ |ε|)).trans
      (le_mul_of_one_le_right (sq_nonneg _) (by linarith))
  have hl' : 4 < ε^2 * x := (div_lt_iff₀' (by positivity : 0 < ε^2)).mp (lt_of_not_ge hk)
  have hw : |f (t*x) - f 0| ≤ 2 :=
    (abs_sub ..).trans (by linarith only [hc (t*x),hc 0])
  have hs : (f (t*x) - f 0)^2 ≤ 2^2 := sq_le_sq.mpr (by simpa using hw)
  nlinarith only [hs,hl',mul_nonneg (sq_nonneg ε) (by linarith : 0 ≤ B+1)]

variable {F : ℝ → End Ω} {f : ℝ → ℝ} (h : T.Domain H)
    (hf : Continuous f) (hc : ∀ x, |f x| ≤ 1)
    (hv : ∀ t, T.Realizes (fun k => func (h.1 k) (fun x => f (t*x))) (F t))

include h hf hc hv in
theorem core_zero (D : Sq (M n)) :
    Tendsto (fun t => F t (put (T.loc n) D)) (𝓝 0) (𝓝 (F 0 (put (T.loc n) D))) := by
  obtain ⟨B,hb,hh⟩ := edge h
  let c := (Dᵀ * (H n * D)).trace + (B+1)*(Dᵀ * D).trace
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hd : Tendsto (fun δ : ℝ => δ^2*c) (𝓝[>] 0) (𝓝 (0^2*c)) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).mul_const _
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] at hd
  have h0 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hm⟩ := (h0.and (hd.eventually (gt_mem_nhds (sq_pos_of_pos he)))).exists
  filter_upwards [scalar_cut hf hc hb hδ] with t ht
  apply lt_of_pow_lt_pow_left₀ 2 he.le
  refine lt_of_le_of_lt (le_of_tendsto ((((hv t).fixed _).dist ((hv 0).fixed _)).pow 2) ?_) hm
  filter_upwards [eventually_ge_atTop n] with k hk
  have hr := cost_err (h.1 k) (T.loc k) (clip (T.loc k) (put (T.loc n) D))
    (fun x => f (t*x)) (fun x => f (0*x)) δ (B+1) (fun i => ht _ (hh _ i))
  rw [mass_stable hk D h.2.1,size_stable T hk D] at hr
  exact hr

variable [∀ k, Nonempty (M k)]

include h hc hv in
theorem view_dist (t : ℝ) (u v : HS Ω) : dist (F t u) (F t v) ≤ dist u v := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  simpa using (hv t).bound (fun _ => func_norm _ (fun _ => hc _)) (u-v)

include h hf hc hv in
theorem view_zero (u : HS Ω) : Tendsto (fun t => F t u) (𝓝 0) (𝓝 (F 0 u)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (T.truncate u) (ε/3) (by positivity)).exists
  let D := clip (T.loc n) u
  let v := put (T.loc n) D
  change dist v u < ε/3 at hn
  filter_upwards [Metric.tendsto_nhds.mp (core_zero h hf hc hv D) (ε/3) (by positivity)]
    with t ht
  change dist (F t v) (F 0 v) < ε/3 at ht
  have hd := dist_triangle4 (F t u) (F t v) (F 0 v) (F 0 u)
  rw [dist_comm (F t u) (F t v)] at hd
  linarith only [hd,ht,hn,view_dist h hc hv t v u,view_dist h hc hv 0 v u]

end HHM.Full.Tower
