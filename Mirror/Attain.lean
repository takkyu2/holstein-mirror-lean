module

public import Mirror.HouseBound
public import Mirror.LadderBlock
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Attainment by a single normalized infinite Fock singlet. Its Galerkin residual tends to zero in norm. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open scoped Kronecker
open Filter Topology HHM.Full Plaquette.Lattice.Time
namespace HHM.Strand.Cut
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {G : Net I E} {ω r t T y : ℝ}

def Realized (H : ∀ k, Sq (States I k)) (y : ℝ) : Prop :=
  ∃ w : Basis I → ℝ, HasSum (fun x => w x ^ 2) 1 ∧
    (∀ k, Singlet (w ∘ (fockTower I).loc k)) ∧
    Tendsto (fun k => discrepancy (H k) (w ∘ (fockTower I).loc k) y) atTop (𝓝 0)

theorem attain (hw : 0 < ω) (ht : ∀ i, strengthAt G t i ≤ T)
    (hn : 0 ≤ T) (hm : 0 < margin T) (hf : Floor (fun k => G.full k ω r t) y) :
    Realized (fun k => G.full k ω r t) y := by
  choose a v ha using lowest_exists hw r ht hn hm
  have hh := approach (graph ω r t G) hf ha
  obtain ⟨U,w,hn',hu,hv⟩ := select (fockTower I) v (fun k => (ha k).unit)
  have hb (k : ℕ) := at_block hw ha hu (hh.mono_left hu) (hv k)
  have hl := to_one hw (m:=fun k => (w ∘ (fockTower I).loc k) ⬝ᵥ (w ∘ (fockTower I).loc k))
    (fun k => (hb k).1) (fun k => (hb k).2.1)
  refine ⟨w,sum_one (fockTower I) w (fun k => (hb k).1) hl,
    fun k => selected_spin hu (fun l => (ha l).spin) (hv k),?_⟩
  have ht' := (hl.const_sub 1).const_mul ((kineticCost E t)^2)
  rw [sub_self,mul_zero] at ht'
  exact squeeze_zero (fun k => nn _) (fun k => (hb k).2.2) ht'

theorem attain_crystal {n d m : ℕ} {γ ξ : ℝ} (sh : Shape n d m γ ξ) (hw : 0 < ω)
    (ht : ∀ i : Site n d m, loadAt γ ξ t i ≤ T) (hn : 0 ≤ T) (hm : 0 < margin T)
    (hf : Floor (sections n d m ω r t γ ξ) y) : Realized (sections n d m ω r t γ ξ) y := by
  have he : (fun k => (Arc.net sh).full k ω r t) = sections n d m ω r t γ ξ :=
    funext fun k => Arc.identity sh k ω r t
  rw [← he] at hf ⊢
  exact attain hw (T:=T) (fun i => by
    simpa only [strengthAt,Net.starAt,Net.at_end,Arc.net,loadAt] using ht i) hn hm hf

end HHM.Strand.Cut
