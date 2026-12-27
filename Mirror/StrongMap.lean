module

public import Mirror.TimeFull
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Moving finite sections specify a unique bounded linear operator on the full kernel space. Products and adjoints pass to the limit. -/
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
abbrev End (Ω : Type) := HS Ω →L[ℝ] HS Ω
variable {X Y : End Ω}

def Realizes (T : Tower M Ω) (A : ∀ k, Sq (M k)) (X : End Ω) : Prop :=
  ∀ ⦃B : ∀ k, Sq (M k)⦄ ⦃u : HS Ω⦄, Tendsto (T.vector B) atTop (𝓝 u) →
    Tendsto (T.vector fun k => A k * B k) atTop (𝓝 (X u))

omit [∀ k, DecidableEq (M k)] in
theorem Realizes.fixed (h : T.Realizes A X) (u : HS Ω) :
    Tendsto (fun k => actHS (T.loc k) (A k) u) atTop (𝓝 (X u)) :=
  h (B:=fun k => clip (T.loc k) u) (T.truncate u)

omit [∀ k, DecidableEq (M k)] in
theorem Realizes.unique (h : T.Realizes A X) (g : T.Realizes A Y) : X = Y :=
  ContinuousLinearMap.ext fun u => tendsto_nhds_unique (h.fixed u) (g.fixed u)

theorem Realizes.bound (h : T.Realizes A X) (hc : ∀ k, ‖A k‖ ≤ R) (u : HS Ω) :
    ‖X u‖ ≤ R*‖u‖ :=
  le_of_tendsto' (h.fixed u).norm fun k =>
    (act_norm ..).trans (mul_le_mul_of_nonneg_right (hc k) (norm_nonneg _))

omit [∀ k, DecidableEq (M k)] in
theorem Realizes.adj (h : T.Realizes A X) (g : T.Realizes (fun k => (A k)ᵀ) Y)
    (u v : HS Ω) : inner ℝ (X u) v = inner ℝ u (Y v) := by
  refine tendsto_nhds_unique_of_eventuallyEq
    ((h.fixed u).inner (𝕜:=ℝ) (tendsto_const_nhds (x:=v)))
    (tendsto_const_nhds.inner (g.fixed v)) (Eventually.of_forall fun k => ?_)
  dsimp only [actHS]
  rw [real_inner_comm _ u,against,against,transpose_mul,transpose_mul,
    transpose_transpose,← trace_transpose ((clip (T.loc k) v)ᵀ * A k * _)]
  simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc]

omit [∀ k, DecidableEq (M k)] in
theorem Realizes.mul (h : T.Realizes A X) (g : T.Realizes B Y) :
    T.Realizes (fun k => A k * B k) (X.comp Y) := by
  intro D u hu
  simpa only [Matrix.mul_assoc,ContinuousLinearMap.comp_apply] using h (g hu)

omit [∀ k, DecidableEq (M k)] in
theorem Realizes.add (h : T.Realizes A X) (g : T.Realizes B Y) :
    T.Realizes (fun k => A k + B k) (X+Y) := by
  intro D u hu
  unfold vector
  simpa only [vector,_root_.add_apply,Matrix.add_mul,put_add] using (h hu).add (g hu)

omit [∀ k, DecidableEq (M k)] in
theorem Realizes.sub (h : T.Realizes A X) (g : T.Realizes B Y) :
    T.Realizes (fun k => A k - B k) (X-Y) := by
  intro D u hu
  unfold vector
  simpa only [vector,_root_.sub_apply,Matrix.sub_mul,put_sub] using (h hu).sub (g hu)

theorem bounded_action (h : T.Acts A) (hc : ∀ k, ‖A k‖ ≤ R) :
    ∃ X, T.Realizes A X := by
  have hv (u : HS Ω) : Tendsto (fun k => actHS (T.loc k) (A k) u) atTop (𝓝 (T.times A u)) := by
    obtain ⟨w,hw⟩ := h (B:=fun k => clip (T.loc k) u) (T.truncate u)
    change Tendsto (fun k => actHS (T.loc k) (A k) u) atTop (𝓝 w) at hw
    rwa [times,hw.limUnder_eq]
  let L : HS Ω →ₗ[ℝ] HS Ω :=
    { toFun := T.times A
      map_add' := fun u v => by
        refine tendsto_nhds_unique_of_eventuallyEq (hv _) ((hv u).add (hv v))
          (Eventually.of_forall fun k => ?_)
        have he : clip (T.loc k) (u+v) = clip (T.loc k) u + clip (T.loc k) v := rfl
        dsimp only [actHS]
        rw [he,Matrix.mul_add,put_add]
      map_smul' := fun c u => by
        refine tendsto_nhds_unique_of_eventuallyEq (hv _) ((hv u).const_smul c)
          (Eventually.of_forall fun k => ?_)
        have he : clip (T.loc k) (c • u) = c • clip (T.loc k) u := rfl
        dsimp only [actHS]
        rw [he,Matrix.mul_smul,put_scale] }
  have hb (u) : ‖L u‖ ≤ R * ‖u‖ :=
    le_of_tendsto' (hv u).norm fun k =>
      (act_norm ..).trans (mul_le_mul_of_nonneg_right (hc k) (norm_nonneg _))
  exact ⟨L.mkContinuous R hb,fun _ _ hu => T.action_limit hc (hv _) hu⟩

theorem Observable.action (h : T.Observable A) : ∃ X, T.Realizes A X := by
  obtain ⟨_,hc⟩ := h.2
  exact bounded_action h.acts hc

variable [∀ k, Nonempty (M k)]

theorem Domain.view (h : T.Domain H) {f : ℝ → ℝ} (hf : Continuous f)
    (hc : ∀ x, |f x| ≤ 1) :
    ∃ F : ℝ → End Ω, ∀ t, T.Realizes (fun k => func (h.1 k) (fun x => f (t*x))) (F t) := by
  apply Classical.axiomOfChoice
  intro t
  exact bounded_action (h.func_acts (f:=fun x => f (t*x)) (by fun_prop) fun _ => hc _)
    (fun k => func_norm _ (fun _ => hc _))

end HHM.Full.Tower
