module

public import Mirror.Families
public import Mirror.Dominated
public import Mirror.Coherent
public import Mirror.CutOrder
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Application to the full periodic Hubbard–Holstein system. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
namespace HHM.Full

open Tower Plaquette.Crystal
set_option synthInstance.maxSize 8192
variable {I : Type} [Fintype I] [DecidableEq I]
  {n d m : ℕ} {γ ξ ω r t β : ℝ}

abbrev tower (n d m : ℕ) := fockTower (Site n d m)
abbrev sections (n d m : ℕ) (ω r t γ ξ : ℝ) :=
  fun K => ham n d m K ω r t γ ξ
abbrev bare (n d m : ℕ) (r : ℝ) := fun K => meanPair n d m K r

theorem domain (sh : Shape n d m γ ξ) (hw : 0 < ω) (r t : ℝ) :
    (tower n d m).Domain (sections n d m ω r t γ ξ) := by
  refine ⟨fun _ => hermitian ..,?_,?_⟩
  · simpa only [Arc.identity,sections,tower] using graph ω r t (Arc.net sh)
  intro u hu
  refine ⟨massCap (Site n d m) (Arc n d m) ω t u,?_⟩
  intro K
  rw [sections,← Arc.identity sh]
  exact majorant (⟨Arc.net sh,ω,r,hw.le⟩ : System (Site n d m) (Arc n d m) K) hw hu t

theorem measured (I : Type) [Fintype I] [DecidableEq I] :
    (fockTower I).Observable (fun k => totalCharge k I) :=
  ⟨total, (Fintype.card I:ℝ)*1, fun k => sum_norm fun x => Atom.Z_norm x k⟩

theorem pairAvg [Nonempty I] (r : ℝ) :
    (fockTower I).Observable (fun k => HHM.avg (HHM.pair (I:=I) k r)) :=
  ⟨MatrixField.scale _ (MatrixField.sum univ (fun k => HHM.pair k r)
    (fun x _ => pairField r x)),1,fun k => Cells.avg_norm fun x => pair_short k r x⟩

theorem uniform (hm : 0 < m) (r : ℝ) :
    (tower n d m).Observable (bare n d m r) := by
  have : NeZero m := ⟨hm.ne'⟩
  simpa only [Cells.mean_eq,tower,bare] using pairAvg (I:=Site n d m) r

def boltz (n d m : ℕ) (ω r t γ ξ u : ℝ) :=
  (tower n d m).propagator (sections n d m ω r t γ ξ) u

def condensate (n d m : ℕ) (ω r t γ ξ β : ℝ) : ℝ :=
  let U := boltz n d m ω r t γ ξ (β/2)
  ‖(tower n d m).times (bare n d m r) U‖^2 / ‖U‖^2

theorem half (sh : Shape n d m γ ξ) (hw : 0 < ω) (r t : ℝ) (hn : 0 < n) (hb : 0 < β) :
    let U := boltz n d m ω r t γ ξ (β/2)
    inner ℝ U ((tower n d m).times (fun k => totalCharge k (Site n d m)) U) / ‖U‖^2 = 0 :=
  tendsto_nhds_unique ((domain sh hw r t).onepoint hb (measured _))
    (half_filled_full m ω r t γ ξ hn d β)

theorem density_limit (sh : Shape 3 d m γ ξ) (hw : 0 < ω) (r t : ℝ) (hb : 0 < β) :
    Tendsto (fun k => Cells.density d m k ω r t γ ξ β) atTop
      (𝓝 (condensate 3 d m ω r t γ ξ β)) := by
  have h := uniform (n:=3) (d:=d) sh.pos r
  have he := (domain sh hw r t).pairing hb h h
  rw [real_inner_self_eq_norm_sq] at he
  exact he

end HHM.Full
