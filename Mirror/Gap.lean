module

public import Mirror.CoreGap
public import Mirror.FockTheory
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Zero-field spin and odd gaps in every prescribed crystal. There is no hypothesis on a unique ground state or on the number of electrons at the bottom. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open scoped Kronecker
namespace HHM.Strand
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}

open Plaquette.Crystal
variable {n d m : ℕ} {ω γ ξ r t : ℝ}

def loadAt (γ ξ t : ℝ) (i : Site n d m) :=
  ∑ e ∈ univ.filter (fun e : Arc n d m => i = Arc.src e ∨ i = Arc.dst e),
    |t*Arc.strength γ ξ e|

theorem G1 (sh : Shape n d m γ ξ) (hw : 0 < ω) (r : ℝ)
    (ht : |t| ≤ 10^(-50:ℤ)) :
    let H := Full.sections n d m ω r t γ ξ
    ∃ T y, IsGreatest (Set.range (loadAt (n:=n) (d:=d) (m:=m) γ ξ t)) T ∧
      0 ≤ T ∧ T ≤ 1024 * |t| ∧ 0.49 ≤ margin T ∧ Bands H y T ∧
      IsGLB (Energies H (Supported _ 0)) y ∧
      (∀ q, y + margin T * |q| ∈ lowerBounds (Energies H (Supported _ q))) ∧
      (y + margin T ∈ lowerBounds (Energies H (OddSpace _))) ∧
      (y + margin T * 2 ∈ lowerBounds (Energies H (SpinSpace _))) := by
  have : NeZero m := ⟨sh.pos.ne'⟩
  obtain ⟨T,hm,hn,hc⟩ := max_star (Arc.net sh) t
  have hs : 0.49 ≤ margin T := by unfold margin; norm_num at ht; linarith
  have hh : 0 < margin T := by linarith only [hs]
  let G : ∀ k, System (Site n d m) (Arc n d m) k := fun _ => ⟨Arc.net sh,ω,r,hw.le⟩
  have hb : ∀ k, Budget (G k) t T := fun _ i => hm.2 ⟨i,rfl⟩
  have he : (fun k => (G k).ham t) = Full.sections n d m ω r t γ ξ := by
    funext k
    exact Arc.identity sh k ω r t
  have ha := bands hb hn hh.le (floor_exists G hw (fun _ => rfl) hb hn hh)
  rw [he] at ha
  refine ⟨T,_,?_,hn,hc,hs,ha,ha.floor.zero,fun q => (ha.sectors q).bound,
    ha.odd.bound,ha.spin.bound⟩
  have heq : strengthAt (Arc.net sh) t = loadAt γ ξ t := by
    funext i
    simp only [strengthAt,Net.starAt,Net.at_end,Arc.net,loadAt]
  rwa [← heq]

end HHM.Strand
