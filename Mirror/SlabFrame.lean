module

public import Mirror.Rays
public import Plaquette.Placed
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The limiting overlap, with no normalization hidden in the weights. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Surface Plaquette.Surface.Phase
open scoped Kronecker
namespace HHM.Wind
set_option synthInstance.maxSize 8192

open Test Plaquette.Crystal.Layer
open Flow (length length_pos)
variable {n d : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (a : Fin n) (b : Cycle d) (m K : ℕ) (ω r t γ ξ : ℝ)
    (l : List T) (β δ : ℝ) (w : T → T → ℝ) (j : ℕ)

open Filter Topology Plaquette.Lattice.Time
open scoped Matrix.Norms.Operator

def frame (f : Profile n d) :=
  let A := board a b m K ω r t γ ξ l β δ
  let D := code (seat (m:=m) (i:=a) (d:=d)) K r (T:=T)
  (A.fullGerm (ribbon l) D (weight w (f ∘ cells a b false)) j).gram
    (A.fullGerm (ribbon l) D (weight w (f ∘ cells a b true)) j)

theorem frame_limit (he : Even d) (ht : 0 ≤ t) (hx : 0 ≤ ξ)
    (hb : l.length*δ ≤ β) (hd : 0 ≤ δ) (f : Profile n d) :
    Tendsto (fun j => frame a b m K ω r t γ ξ l β δ w j f) atTop
      (𝓝 (Test.raw (ham n d m K ω r t γ ξ) l β δ r Test.site w f)) := by
  rw [physical_eq a b m K ω r t γ ξ l β δ w he ht hx hb hd]
  exact Surface.Slice.converge_gram _ _ _ _ _ _
    (Axis.reflection_grade ..) (code_odd (seat (m:=m)) K r)

theorem cov_limit (he : Even d) (ht : 0 ≤ t) (hx : 0 ≤ ξ)
    (hb : l.length*δ ≤ β) (hd : 0 ≤ δ) (f v : Profile n d) :
    Tendsto (fun j => cov (frame a b m K ω r t γ ξ l β δ w j) f v) atTop
      (𝓝 (cov (experiment m K ω r t γ ξ l β δ w n d) f v *
        partition (ham n d m K ω r t γ ξ) β)) := by
  have hl := frame_limit a b m K ω r t γ ξ l β δ w he ht hx hb hd
  simp only [cov,experiment,observe]
  rw [div_mul_eq_mul_div,sub_mul,div_mul_cancel₀ _ (positive (hermitian ..) _).ne',
    div_mul_cancel₀ _ (positive (hermitian ..) _).ne']
  exact ((hl _).sub (hl _)).div_const _

omit [Fintype T] [DecidableEq T] in
theorem base_limit (he : Even d) (ht : 0 ≤ t) (hx : 0 ≤ ξ)
    (hb : l.length*δ ≤ β) (hd : 0 ≤ δ) :
    Tendsto (fun j => Phase.size (base a b m K ω r t γ ξ l β δ j)) atTop
      (𝓝 (partition (ham n d m K ω r t γ ξ) β)) := by
  have hh := identical a b m K ω r t γ ξ l β δ he ht hx hb hd
  have hz := route_blank _ (Axis.foldBox a b m K).traceR hh (ribbon l)
  rw [free_trace] at hz
  rw [hz]
  exact (board a b m K ω r t γ ξ l β δ).vacuum_limit (ribbon l) _ (Axis.reflection_grade ..)

end HHM.Wind
