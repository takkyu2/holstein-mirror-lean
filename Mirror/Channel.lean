module

public import Mirror.Individual
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Orbital probes couple to the extra channel, with hopping intensity ξ t. This step requires strict positivity of ξ. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Mirror Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open Filter Topology
namespace HHM.Label
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000
open HHM.Test

variable {n d : ℕ} {T : Type} [Fintype T] [DecidableEq T]
variable (i : Fin n) (o : Cycle d) (m K : ℕ) (v₀ : Fin m) (ω r t γ ξ : ℝ)
    (l : List T) (β δ : ℝ) (w : T → T → ℝ)

def portAt (j : Pin i d T) (s : Bool) : Axis.Beam i d m := (j.1.1,j.1.2,s,j.2.1,some v₀)

def pin (j : Pin i d T) (s : Bool) : Signal (Axis.Beam i d m) (Tag T) :=
  fun u => if u = some (slot j s) then spur (intensity m t δ) (portAt i m v₀ j s) else 0

omit [Fintype T] in
theorem pin_inner (hl : l.Nodup) (ha : ∀ v, v ∈ l) (j k : Pin i d T) (a b : Bool) :
    metric (ribbon l) (pin i m v₀ t δ j a) (pin i m v₀ t δ k b) =
    if a = b ∧ locate a j = locate b k then intensity m t δ ^ 2 else 0 := by
  have hv : some (slot j a) ∈ ribbon l := by simp [ribbon,ha]
  unfold pin
  rw [metric_at (ticks l hl) hv]
  by_cases h : slot j a = slot k b
  · rw [ite_eq_left (congrArg some h),spur_dot]
    apply if_congr _ rfl rfl
    simp only [portAt,locate,Prod.mk.injEq,h]
    exact ⟨fun ⟨u,v,w,z,_⟩ => ⟨w,Prod.ext u v,z,trivial⟩,
      fun ⟨w,g,z,_⟩ => ⟨congrArg Prod.fst g,congrArg Prod.snd g,w,z,trivial⟩⟩
  rw [ite_eq_right (mt Option.some.inj h),dotProduct_zero,ite_eq_right]
  exact fun e => h (congrArg (fun x => x.2.2) e.2)

omit [Fintype T] in
theorem matrix_pins (hl : l.Nodup) (ha : ∀ v, v ∈ l) :
    MatrixSignals (ribbon l) (pin (d := d) i m v₀ (T := T) t δ)
      (locate false) (locate true) (intensity m t δ ^ 2) := by
  refine ⟨sq_nonneg _,?_,?_,?_,?_⟩
  · rintro ⟨x,p,s,u⟩ ⟨y,q,b,v⟩ h k
    simp only [locate,slot,Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq] at *
    exact ⟨h.1,h.2.1,h.2.2,k.2.2⟩
  all_goals intro j k; simp only [pin_inner i m v₀ t l δ hl ha,hit,Bool.false_eq_true,
    false_and,true_and,ite_false]

omit [Fintype T] in
theorem coupling (hm : 0 < m) (ht : 0 < t) (hx : 0 < ξ) (hd : 0 < δ) (j : Pin i d T) :
    Coupled (board i o m K ω r t γ ξ l β δ) (pin i m v₀ (ξ*t) δ j)
      (code (chair v₀) K r (lifted (rim d) j)) := by
  intro s u
  simp only [Test.code,lifted,Fin.sum_univ_one]
  change (∑ c, (if u = some (slot j s) then spur (intensity m (ξ*t) δ) (portAt i m v₀ j s)
      else 0) c • (board i o m K ω r t γ ξ l β δ).pass u c) =
    (if u = some (slot j s) then leg K r (chair v₀ (rim d j.1) 0) s j.2.1 else 0)
  by_cases he : u = some (slot j s)
  · subst u
    simp only [ite_true,spur_insert]
    simp only [board,Axis.sheet,width,Axis.launch,portAt,jet,smul_smul]
    have hh : 0 < branch m t := by unfold branch; positivity
    rw [intensity,show branch m (ξ*t) = ξ * branch m t from mul_div_assoc _ _ _,
      inv_mul_cancel₀ (by positivity : Real.sqrt δ * Real.sqrt (ξ * branch m t) ≠ 0),one_smul]
    rfl
  simp [he]

abbrev experiment (n d : ℕ) :=
  observe (ham n d m K ω r t γ ξ) l β δ r (point v₀) w

theorem fold_cost (he : Even d) (hm : 0 < m) (ht : 0 < t) (hx : 0 < ξ)
    (hb : l.length*δ ≤ β) (hd : 0 < δ) (hl : l.Nodup) (ha : ∀ j, j ∈ l)
    {f g h : Grid n d → ℝ} {v : Edge i d → ℝ}
    (hp : Panel (cells i o) (rim d) f g h v) :
    experiment m K v₀ ω r t γ ξ l β δ w n d f ≤
      (experiment m K v₀ ω r t γ ξ l β δ w n d g +
       experiment m K v₀ ω r t γ ξ l β δ w n d h)/2 +
        cost m (ξ*t) δ w * (∑ j, v j ^ 2) := by
  obtain ⟨k,hk,h₁,h₂⟩ := hp.face
  have hg := Axis.reflection_grade i o m K ω r t γ ξ (width l β δ)
  have hs := Surface.Slice.across_matrix
    (weight w (g ∘ cells i o false)) (weight w (h ∘ cells i o true))
    hg (code_odd (chair v₀) K r)
    (spread w hk) (coupling i o m K v₀ ω r t γ ξ l β δ hm ht hx hd)
    (matrix_pins i m v₀ (ξ*t) l δ hl ha)
  have hh := identical i o m K ω r t γ ξ l β δ he ht.le hx.le hb hd.le
  have hz := route_blank _ (Axis.foldBox i o m K).traceR hh (ribbon l)
  rw [free_trace] at hz
  rw [pin_cost,← hz] at hs
  unfold experiment observe
  apply Test.normalize (positive (hermitian ..) β)
  have eq := physical_eq i o m K v₀ ω r t γ ξ l β δ w he ht.le hx.le hb hd.le
  rw [eq,eq,eq,h₁,h₂,w_add,w_sub,← hp.sameL,← hp.sameR]
  exact hs

theorem infrared (n d : ℕ) (he : Even d) (hm : 0 < m) (ht : 0 < t) (hx : 0 < ξ)
    (hb : l.length*δ ≤ β) (hd : 0 < δ) (hl : l.Nodup) (ha : ∀ j, j ∈ l) :
    Dominated (experiment m K v₀ ω r t γ ξ l β δ w n d) (cost m (ξ*t) δ w) := by
  let F (f : Grid n d → ℝ) :=
    experiment m K v₀ ω r t γ ξ l β δ w n d (lap f) - cost m (ξ*t) δ w * dir f f
  have hc (v : ℝ) : F (fun _ => v) ≤ 0 := by
    have hz : lap (fun _ : Grid n d => v) = 0 := by funext x; simp [lap,dir,bondAt]
    simp [F,hz,experiment,observe_zero,dir,bondAt]
  have hf (f : Grid n d → ℝ) (a : Fin n) (b : Cycle d) :
      F f ≤ (F (duplicate a b f false) + F (duplicate a b f true))/2 := by
    have hh := fold_cost a b m K v₀ ω r t γ ξ l β δ w he hm ht hx hb hd hl ha (lap_copies a b f)
    unfold F
    rw [dir_average a b f]
    linarith only [hh]
  intro f
  exact sub_nonpos.mp (maximum_principle F hc hf f)

end HHM.Label
