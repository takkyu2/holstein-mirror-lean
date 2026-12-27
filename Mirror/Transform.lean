module

public import Mirror.Defect
public import Plaquette.WindLimit
public import Plaquette.DyadicCost
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Continuum limit of the Fourier transform of the signed Hubbard–Holstein slice. -/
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

open Filter Topology Plaquette.Mirror NormedSpace
open scoped Matrix.Norms.Operator
set_option maxHeartbeats 500000

abbrev interior := Axis.interior a b m K ω r t γ ξ
def cross {d : ℕ} (q : Axis.Beam a d m → ℝ) :=
  ∑ c, wave (Axis.launch a d m K r t ξ c) (q c)

abbrev sheetRun := run (interior a b m K ω r t γ ξ)
  (cross a m K r t ξ (front (d:=d) a m)) β

variable {U : Type} (q : Axis.Beam a d m → ℝ) (τ : U → ℝ)

theorem gate_at (hs : ∀ u, 0 ≤ τ u) (u : U) {s : ℝ} (hr : 0 ≤ s) :
    atom ((Axis.sheet a b m K ω r t γ ξ τ).dilute s) q u =
      gate (interior a b m K ω r t γ ξ) (cross a m K r t ξ q) (s*τ u) := by
  have he (c : Axis.Beam a d m) :
      wave (((Axis.sheet a b m K ω r t γ ξ τ).dilute s).pass u c) (q c) =
        (s*τ u) • wave (Axis.launch a d m K r t ξ c) (q c) := by
    change wave (Real.sqrt s • Real.sqrt (τ u) • Axis.launch a d m K r t ξ c) _ = _
    rw [wave_scale,wave_scale,Real.mul_self_sqrt hr,Real.mul_self_sqrt (hs u),smul_smul]
  rw [atom,gate,cross]
  simp only [he,← Finset.smul_sum]
  change wave (1 + s • τ u • interior a b m K ω r t γ ξ) 0 + _ = _
  rw [smul_smul]

theorem transform (hs : ∀ u, 0 ≤ τ u) (v : List U) (x : ℝ) :
    Tendsto (fun j => word ((Axis.sheet a b m K ω r t γ ξ τ).dilute (dt j)) q
      (subdivide j v) x) atTop
      (𝓝 (run (interior a b m K ω r t γ ξ) (cross a m K r t ξ q) (v.map τ).sum x)) := by
  induction v with
  | nil => simp [word,subdivide,run]
  | cons u v ih =>
    rw [List.map_cons,List.sum_cons,run_add]
    refine ((gate_limit _ _ _ _).mul ih).congr' ?_
    filter_upwards with j
    simp only [word,subdivide,List.flatMap_cons,List.map_append,List.map_replicate,List.prod_append,
      List.prod_replicate,Pi.mul_apply,Pi.pow_apply,gate_at a b m K ω r t γ ξ q τ hs _
        (show 0 ≤ dt j by unfold dt; positivity)]

omit [Fintype T] [DecidableEq T] in
theorem fourier_limit (hb : l.length*δ ≤ β) (hd : 0 ≤ δ) (x : ℝ) :
    Tendsto (fourier a b m K ω r t γ ξ l β δ x) atTop
      (𝓝 (Mirror.read (sheetRun a b m K ω r t γ ξ β) x)) := by
  have hl := transform a b m K ω r t γ ξ (front a m) (width l β δ) (legal l hb hd) (ribbon l)
  rw [Word.time_total] at hl
  exact (Kernel.limit hl x).congr' (Eventually.of_forall fun n => (phase_vacuum _ _ _ n x).symm)

theorem kernel (hb : 0 ≤ β) : Kernel (sheetRun a b m K ω r t γ ξ β) :=
  kernel_exp _ (Waves.sum _ (fun _ _ => Waves.base _ _)) hb

end HHM.Wind
