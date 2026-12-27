module

public import Mirror.TimeFull
public import Mirror.Response
public import Mirror.FockTheory
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The rank limit of the local physical real-time response exists before the space and temperature limits. -/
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

open Full Full.Tower
variable {x y : Grid n d} {i j : Fin n}

theorem oriented (m : ℕ) (r t ξ : ℝ) (i : Fin n) (x : Grid n d) :
    (tower n d m).MatrixField (fun K => directed m K r t ξ i x) := by
  apply MatrixField.sum
  intro a _
  apply MatrixField.sum
  intro b _
  apply MatrixField.scale
  exact moveField r (fun h => step_ne i x (congrArg Prod.fst h.symm))

theorem flux_obs (sh : Shape n d m γ ξ) (ht : |t| ≤ 10^(-50:ℤ))
    (r : ℝ) (i : Fin n) (x : Grid n d) :
    (tower n d m).Observable (fun K => current m K r t ξ i x) := by
  refine ⟨?_,1,fun k => current_norm m k r t ξ i x sh ht⟩
  have hd := oriented m r t ξ i x
  simp only [current,sub_eq_add_neg,← neg_one_smul ℝ (directed _ _ _ _ _ _ _)]
  exact MatrixField.scale _ (hd.tr.plus (hd.scale _))

theorem stress_obs (sh : Shape n d m γ ξ) (ht : |t| ≤ 10^(-50:ℤ))
    (r : ℝ) (i : Fin n) (x : Grid n d) :
    (tower n d m).Observable (fun K => stress m K r t ξ i x) := by
  refine ⟨?_,1,fun k => stress_norm m k r t ξ i x sh ht⟩
  have hd := oriented m r t ξ i x
  simp only [stress,← sum_directions]
  exact MatrixField.scale _ (hd.plus hd.tr)

def fullLine (m : ℕ) (ω r t γ ξ β : ℝ) (i j : Fin n) (x y : Grid n d) (s : ℝ) :=
  limUnder atTop (fun K => traceLine m K ω r t γ ξ β i j x y s)

def fullStress (d m : ℕ) (ω r t γ ξ β : ℝ) (j : Fin n) :=
  limUnder atTop (fun K => state (ham n d m K ω r t γ ξ) β (stress m K r t ξ j 0))

theorem line_limit (sh : Shape n d m γ ξ) (hw : 0 < ω) (ht : |t| ≤ 10^(-50:ℤ))
    (hb : 0 < β) (r : ℝ) (i j : Fin n) (x y : Grid n d) (s : ℝ) :
    Tendsto (fun K => traceLine m K ω r t γ ξ β i j x y s) atTop
      (𝓝 (fullLine m ω r t γ ξ β i j x y s)) := by
  obtain ⟨v,hv⟩ := (domain sh hw r t).time hb
    (flux_obs sh ht r i x) (flux_obs sh ht r j y) s
  change Tendsto (fun k => traceLine m k ω r t γ ξ β i j x y s) atTop (𝓝 v) at hv
  rwa [fullLine,hv.limUnder_eq]

theorem stress_limit (sh : Shape n d m γ ξ) (hw : 0 < ω) (ht : |t| ≤ 10^(-50:ℤ))
    (hb : 0 < β) (r : ℝ) (j : Fin n) :
    Tendsto (fun K => state (ham n d m K ω r t γ ξ) β (stress m K r t ξ j 0))
      atTop (𝓝 (fullStress d m ω r t γ ξ β j)) := by
  obtain ⟨v,hv⟩ := (domain sh hw r t).thermal hb (stress_obs sh ht r j 0).acts
  unfold fullStress
  rw [hv.limUnder_eq]
  exact hv

end HHM.RT
