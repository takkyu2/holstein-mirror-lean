module

public import Mirror.Specification
public import Mirror.MatchGroup
public import Mirror.MatchTrace
public import Mirror.MatchTime
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! All equal- and unequal-time measurements are evaluated on the same full heat vector. A uniform vector potential is a twist by the side length times its amplitude. -/
@[expose] public section
noncomputable section
open Matrix Finset Filter Topology
open scoped Kronecker
open scoped Matrix.Norms.L2Operator
open HHM.Full HHM.Full.Tower
namespace Mirror
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

theorem imaginary_current (m K : ℕ) (r t ξ : ℝ) (i : Fin n) (x : Grid n d) :
    (current m K r t ξ i x).map Complex.im = HHM.RT.current m K r t ξ i x := by
  simp only [current,directed_id,HHM.RT.current]
  ext a b
  simp [liftR]

theorem full_law (sh : HHM.Shape n d m γ ξ) (hw : 0 < ω)
    (ht : |t| ≤ 10^(-50:ℤ)) (r : ℝ) (hn : 0 < n) :
    FullLaw n d m ω r t γ ξ := by
  have h := domain sh hw r t
  obtain ⟨C,S,hcs⟩ := h.oscillation
  obtain ⟨Q,hq⟩ := (measured (Site n d m)).action
  obtain ⟨P,hp⟩ := (uniform (n:=n) (d:=d) sh.pos r).action
  choose D hd using fun x : Site n d m => (HHM.Ground.mark_pair r x).action
  choose X hx using fun i x => (HHM.RT.flux_obs sh ht r i x).action
  choose Y hy using fun i x => (HHM.RT.stress_obs sh ht r i x).action
  have hh (k i) : (sections n d m ω r t γ ξ k * sections n d m ω r t γ ξ k) i i ≤
      sections n d m ω r t γ ξ k i i ^ 2 + (|t| * ((Fintype.card (HHM.Arc n d m) : ℝ)*16))^2 := by
    simpa only [sections,HHM.Arc.identity] using per_state (HHM.Arc.net sh) ω r t i
  have hg := group_law hcs _ hh
  rw [FullLaw,ham_id,mean_id,pair_id]
  dsimp only
  refine ⟨C,S,Q,P,D,X,Y,?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact hg
  · exact hq.fixed
  · exact hp.fixed
  · exact fun x => (hd x).fixed
  · intro i x
    simp only [imaginary_current,stress,links_id]
    exact ⟨(hx i x).fixed,(hy i x).fixed⟩
  intro β hb
  have hz : part m ω r t γ ξ β (0 : Field n d) =
      ‖boltz n d m ω r t γ ξ (β/2)‖^2 := by
    rw [part_eq sh hw r t hb,zero_trace sh hw r t hb]
  rw [hz]
  refine ⟨boltz n d m ω r t γ ξ (β/2),?_⟩
  refine ⟨?_,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · exact h.lim (half_pos hb)
  · exact h.pos (half_pos hb)
  · exact tendsto_nhds_unique (hq.thermal h hb) (HHM.half_filled_full m ω r t γ ξ hn d β)
  · have he := hp.pairing h hb hp
    simp only [real_inner_self_eq_norm_sq] at he
    exact he
  · intro a b z
    rw [correlation]
    simp only [cutPair,ham_id,pair_id]
    exact ((hd (0,a)).pairing h hb (hd (red d z,b))).limUnder_eq
  · intro j
    rw [stress_id]
    exact ((hy j 0).thermal h hb).limUnder_eq
  · intro i j z s
    rw [time_limit_id]
    exact (hcs.line hb (hx i (red d z)) (hx j 0) (fun _ => HHM.RT.current_tr ..) s).limUnder_eq
  intro j s
  rw [part_eq sh hw r t hb,part_eq sh hw r t hb]
  exact straight sh hw r t hb j s

end Mirror
