module

public import Mirror.Rays
public import Mirror.Labels
public import Mirror.Quartet
public import Plaquette.OctetLimit
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! All eight insertions, including coincident labels, with the oscillator
operators transported through the reflection isomorphism. -/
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

open Plaquette.Mirror Plaquette.Lattice.Time Octet Filter Topology
set_option maxHeartbeats 650000

omit [Fintype T] in
theorem haul (c : Bool) (i : Mark (Half a d) T) (s : Bool) :
    ∃ x : T, ∀ v, Word.Leads ((Axis.foldBox a b m K).push
      (onSide (grade _ _) c (code (seat (m:=m)) K r i) s v))
        (if v = some x then m else (0:ℝ)) := by
  obtain ⟨y,hy,he⟩ := track a b m K r c i
  refine ⟨slot (swing (cells a b) c i) s,fun v => ?_⟩
  have hh := code_fee K r (Test.site (m:=m)) (swing (cells a b) c i) s v
  have hp : |y| = 1 := by
    rw [← Real.sqrt_sq_eq_abs,sq,hy,Real.sqrt_one]
  unfold Word.Leads at *
  rw [he,norm_smul,Real.norm_eq_abs,hp,one_mul] at hh
  exact hh

open scoped Matrix.Norms.Operator

omit [Fintype T] in
theorem eight (hm : 0 < m) (he : Even d) (ht : 0 ≤ t) (hx : 0 ≤ ξ)
    (hl : l.Nodup) (ha : ∀ v, v ∈ l) (hb : l.length*δ ≤ β) (hd : 0 ≤ δ)
    (i k : Mark (Half a d) T) :
    ∀ᶠ j in atTop, size ((board a b m K ω r t γ ξ l β δ).doubleV (ribbon l)
      (code (seat (m:=m)) K r i) (code (seat (m:=m)) K r k) j) ≤
        2*(m:ℝ)^8 * partition (ham n d m K ω r t γ ξ) β := by
  let D := code (seat (i:=a) (d:=d) (m:=m)) K r (T:=T)
  let F := doubled (grade _ _) (four (D i) (D k))
  let G := fun p v => (Axis.foldBox a b m K).push (F p v)
  have hn := identical a b m K ω r t γ ξ l β δ he ht hx hb hd
  have hy := route_jets (Axis.foldBox a b m K).push (fun _ => 1) (F := F) (G := G)
    Octet.rank hn (fun _ _ => (one_smul _ _).symm) (ribbon l)
  have hc : ∀ p, ∃ x : T, ∀ v, Word.Leads (G p v) (if v = some x then m else (0:ℝ)) := by
    rintro ⟨c,p⟩
    unfold G F
    rw [labels]
    fin_cases p
    · exact haul a b m K r c i false
    · exact haul a b m K r c i true
    · exact haul a b m K r c k false
    · exact haul a b m K r c k true
  have hh := labelled (H := ham n d m K ω r t γ ξ) (hermitian ..) Octet.rank hl ha hb hd m hc
  rw [← hy,route_eq,prod_const_one,one_smul,(Axis.foldBox a b m K).traceR] at hh
  norm_num [Eight] at hh
  have hu := (le_abs_self _).trans hh
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hv := Octet.limit (a := board a b m K ω r t γ ξ l β δ) (Axis.reflection_grade ..)
    (code_odd (seat (m:=m)) K r i) (code_odd (seat (m:=m)) K r k) (ribbon l)
  have hz := positive (hermitian n d m K ω r t γ ξ) β
  exact (hv.eventually (gt_mem_nhds (hu.trans_lt (by linarith only [mul_pos (pow_pos hm' 8) hz])))).mono fun _ h => le_of_lt h

end HHM.Wind
