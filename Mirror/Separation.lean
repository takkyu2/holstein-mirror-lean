module

public import Mirror.Lieb
public import Mirror.Radii
public import Mirror.CellSources
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The interaction graph is measured in coarse cells. Every edge has length at most one, including all links through the periodic seams. -/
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

open Cells
variable {s u : Finset (Site n d m)} {x y : Grid n d}
    {A B : Sq (States (Site n d m) K)}

def Within (s : Finset (Site n d m)) (x : Grid n d) :=
  ∀ i ∈ s, dist0 (x-i.1) ≤ 1

theorem arc_length (e : Arc n d m) :
    dist0 ((Arc.src e).1-(Arc.dst e).1) ≤ 1 := by
  rcases e with ⟨x,p⟩ | ⟨i,x,a,b⟩
  · simp [Arc.src,Arc.dst,dist_zero]
  rw [dist_symm]
  exact dist_step i x

theorem at_bond (sh : Shape n d m γ ξ) (e : Arc n d m) :
    Within ((Arc.net sh).ends e) (Arc.src e).1 := by
  intro i hi
  rw [Net.at_end] at hi
  rcases hi with rfl|rfl
  · change dist0 ((Arc.src e).1-(Arc.src e).1) ≤ 1
    rw [sub_self,dist_zero]; decide
  exact arc_length e

theorem incident_step (sh : Shape n d m γ ξ) (e : Arc n d m)
    (h : e ∈ (Arc.net sh).touch s) (i : Site n d m) (hi : i ∈ (Arc.net sh).ends e) :
    ∃ j ∈ s, dist0 (j.1-i.1) ≤ 1 := by
  rw [Net.in_touch] at h
  rw [Net.at_end] at hi
  rcases h with hl | hr
  · refine ⟨_,hl,?_⟩
    rcases hi with rfl | rfl
    · simp [dist_zero]
    exact arc_length e
  refine ⟨_,hr,?_⟩
  rcases hi with rfl|rfl
  · rw [dist_symm]; exact arc_length e
  simp [dist_zero]

theorem separate (sh : Shape n d m γ ξ) (hw : 1 ≤ ω) (K : ℕ) (r : ℝ) (l : ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ u, l ≤ dist0 (i.1-j.1)) :
    Distant (crystal sh K r hw) u l s := by
  induction l generalizing s with
  | zero => trivial
  | succ l ih =>
    rw [Distant]
    constructor
    · apply disjoint_left.mpr
      intro i hi hj
      have hh := h i hi i hj
      rw [sub_self,dist_zero] at hh
      omega
    intro e he
    apply ih
    intro i hi j hj
    obtain ⟨a,ha,hb⟩ := incident_step sh e he i hi
    have hx := dist_tri a.1 i.1 j.1
    have := h a ha j hj
    omega

theorem propagation (sh : Shape n d m γ ξ) (hw : 1 ≤ ω) (ht : |t| ≤ 10^(-50:ℤ))
    (ha : (crystal sh K r hw).On s A) (hb : Located u B) (hc : s.card ≤ 64)
    (hx : Within s x) (hy : Within u y) (v : ℝ) :
    ‖comm (tau (ham n d m K ω r t γ ξ) v (liftR A)) (liftR B)‖ ≤
      8 * ‖A‖ * ‖B‖ * (1/2)^dist0 (x-y) * Real.exp |v| := by
  let l := dist0 (x-y) - 2
  have hd : ∀ i ∈ s, ∀ j ∈ u, l ≤ dist0 (i.1-j.1) := by
    intro i hi j hj
    have h1 := hx i hi
    have h2 := hy j hj
    rw [dist_symm] at h2
    have h3 := dist_tri x i.1 y
    have h4 := dist_tri i.1 j.1 y
    unfold l
    omega
  have hh := lieb _ ht hb l ha hc (separate sh hw K r l hd) v
  rw [crystal_ham] at hh
  refine hh.trans ?_
  have he := pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1:ℝ)/2 ≤ 1 by norm_num) (show dist0 (x-y) ≤ l+2 by unfold l; omega)
  rw [pow_add] at he
  linarith only [mul_le_mul_of_nonneg_right he
    (show 0 ≤ ‖A‖ * ‖B‖ * Real.exp |v| by positivity)]

end HHM.RT
