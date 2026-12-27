module

public import Mirror.Pins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The microscopic infrared bound in Dirichlet form with the
Hilbert–Schmidt cost of the actual kernel. -/
@[expose] public section
noncomputable section
open Finset Matrix Plaquette Plaquette.Tensor Plaquette.Mirror Plaquette.Crystal
open Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
namespace HHM.Test
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 850000
variable {n d : ℕ} {T X : Type} [Fintype T] [DecidableEq T]
    (i : Fin n) (o : Cycle d) (m K : ℕ) (ω r t γ ξ : ℝ)
    (l : List T) (β δ : ℝ) (w : T → T → ℝ)

omit [Fintype T] [DecidableEq T] in
theorem w_add (f h : X → ℝ) : weight w (f+h) = weight w f + weight w h := by
  funext j; simp [weight,add_mul]

omit [Fintype T] [DecidableEq T] in
theorem w_sub (f h : X → ℝ) : weight w (f-h) = weight w f - weight w h := by
  funext j; simp [weight,sub_mul]

theorem normalize {a b c v Z : ℝ} (hz : 0 < Z) (h : a ≤ (b+c)/2 + v * Z) :
    a/Z ≤ (b/Z + c/Z)/2 + v := by
  rw [div_le_iff₀ hz,add_mul,← add_div,div_mul_eq_mul_div,div_mul_cancel₀ _ hz.ne']
  exact h

abbrev experiment (n d : ℕ) :=
  observe (ham n d m K ω r t γ ξ) l β δ r site w

theorem fold_cost (he : Even d) (hm : 0 < m) (ht : 0 < t) (hx : 0 ≤ ξ)
    (hb : l.length*δ ≤ β) (hd : 0 < δ) (hl : l.Nodup) (ha : ∀ j, j ∈ l)
    {f g h : Grid n d → ℝ} {v : Edge i d → ℝ}
    (hp : Panel (cells i o) (rim d) f g h v) :
    experiment m K ω r t γ ξ l β δ w n d f ≤
      (experiment m K ω r t γ ξ l β δ w n d g +
       experiment m K ω r t γ ξ l β δ w n d h)/2 +
        cost m t δ w * (∑ j, v j ^ 2) := by
  obtain ⟨k,hk,h₁,h₂⟩ := hp.face
  have hg := Axis.reflection_grade i o m K ω r t γ ξ (width l β δ)
  have hs := Surface.Slice.across_matrix
    (weight w (g ∘ cells i o false)) (weight w (h ∘ cells i o true))
    hg (code_odd (seat (m := m)) K r)
    (spread w hk) (coupling i o m K ω r t γ ξ l β δ hm ht hd)
    (matrix_pins i m t l δ hl ha)
  have hh := identical i o m K ω r t γ ξ l β δ he ht.le hx hb hd.le
  have hz := route_blank _ (Axis.foldBox i o m K).traceR hh (ribbon l)
  rw [free_trace] at hz
  rw [pin_cost,← hz] at hs
  unfold experiment observe
  apply normalize (positive (hermitian ..) β)
  have eq := physical_eq i o m K ω r t γ ξ l β δ w he ht.le hx hb hd.le
  rw [eq,eq,eq,h₁,h₂,w_add,w_sub,← hp.sameL,← hp.sameR]
  exact hs

theorem infrared (n d : ℕ) (he : Even d) (hm : 0 < m) (ht : 0 < t) (hx : 0 ≤ ξ)
    (hb : l.length*δ ≤ β) (hd : 0 < δ) (hl : l.Nodup) (ha : ∀ j, j ∈ l) :
    Dominated (experiment m K ω r t γ ξ l β δ w n d) (cost m t δ w) := by
  let F (f : Grid n d → ℝ) :=
    experiment m K ω r t γ ξ l β δ w n d (lap f) - cost m t δ w * dir f f
  have hc (v : ℝ) : F (fun _ => v) ≤ 0 := by
    have hz : lap (fun _ : Grid n d => v) = 0 := by funext x; simp [lap,dir,bondAt]
    simp [F,hz,experiment,observe_zero,dir,bondAt]
  have hf (f : Grid n d → ℝ) (a : Fin n) (b : Cycle d) :
      F f ≤ (F (duplicate a b f false) + F (duplicate a b f true))/2 := by
    have hh := fold_cost a b m K ω r t γ ξ l β δ w he hm ht hx hb hd hl ha (lap_copies a b f)
    unfold F
    rw [dir_average a b f]
    linarith only [hh]
  intro f
  exact sub_nonpos.mp (maximum_principle F hc hf f)

omit [DecidableEq T] in
theorem cost_eq (hm : 0 < m) (ht : 0 < t) (hd : 0 < δ) :
    cost m t δ w = (2 * m * (∑ a, ∑ b, w a b ^ 2)) / (δ^2 * t^2) := by
  have hb : 0 < branch m t := by unfold branch; positivity
  rw [cost,intensity,inv_pow,mul_pow,Real.sq_sqrt hd.le,Real.sq_sqrt hb.le,inv_pow,mul_pow,
    branch,div_pow,Real.sq_sqrt (by positivity)]
  have h : (0:ℝ) < m := by exact_mod_cast hm
  field_simp

end HHM.Test
