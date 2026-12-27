module

public import Mirror.Specification
public import Mirror.WarmCase
public import Mirror.MatchHeat
public import Mirror.FieldMoment
public import Mirror.Coordinates
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The charged and uncharged heat laws and the normalized full Fock correlations. -/
@[expose] public section
noncomputable section
open Matrix Finset Filter Topology
open scoped Kronecker
open scoped Matrix.Norms.L2Operator
open HHM.Full
namespace Mirror
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

theorem uncut (sh : HHM.Shape n d m γ ξ) (hw : 0 < ω) (r t : ℝ) :
    HeatLaw (Ω:=Basis (Site n d m)) loc (sections n d m ω r t γ ξ)
      (fun β => part m ω r t γ ξ β (0 : Field n d)) := by
  obtain ⟨U,hu,hs,hg⟩ := uncharged sh hw r t
  refine ⟨U,?_,hs,hg⟩
  intro s hf
  dsimp only
  rw [part_eq sh hw r t hf]
  exact hu s hf

theorem with_field (sh : HHM.Shape n d m γ ξ) (hw : 0 < ω) (r t : ℝ) (A : Field n d) :
    HeatLaw (Ω:=Basis (Site n d m) × Bool) (fun K x => (loc K x.1,x.2))
      (fun K => charged m K ω r t γ ξ A) (fun β => 2*part m ω r t γ ξ β A) := by
  refine heat_of_domain (tower n d m).double (field_domain sh hw r t A) _
    (fun k => charged_moment sh k ω r t A) ?_
  intro s hs
  rw [part_eq sh hw r t hs,Z,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

theorem regular (sh : HHM.Shape n d m γ ξ) (hw : 0 < ω) (r t : ℝ) (hb : 0 < β)
    (A : Field n d) : ContDiff ℝ ⊤ (free m ω r t γ ξ β A) := by
  rw [free_eq sh hw r t hb]
  exact ((Z_smooth sh hw r t hb A).log (fun s =>
    (Z_pos sh hw r t hb (s • A)).ne')).neg.div_const β

theorem pair_limit (sh : HHM.Shape n d m γ ξ) (hw : 0 < ω) (r t : ℝ) (hb : 0 < β)
    (a b : Fin m) (z : Point n) :
    Tendsto (fun k => cutPair d k ω r t γ ξ β a b z)
      atTop (𝓝 (HHM.Ground.physical d ω r t γ ξ β a b z)) := by
  simp only [cutPair,ham_id,pair_id]
  exact (domain sh hw r t).pairing hb (HHM.Ground.mark_pair r (0,a))
    (HHM.Ground.mark_pair r (HHM.Ground.red d z,b))

theorem corr_eq (sh : HHM.Shape n d m γ ξ) (hw : 0 < ω) (r t : ℝ) (hb : 0 < β)
    (a b : Fin m) (z : Point n) :
    correlation d ω r t γ ξ β a b z = HHM.Ground.physical d ω r t γ ξ β a b z :=
  (pair_limit sh hw r t hb a b z).limUnder_eq

theorem gibbs (sh : HHM.Shape n d m γ ξ) (hw : 0 < ω) (r t : ℝ) (hn : 0 < n) :
    Gibbs n d m ω r t γ ξ := by
  rw [Gibbs,ham_id,peierls_id]
  refine ⟨fun k => HHM.zero_field n d m k ω r t γ ξ,uncut sh hw r t,
    with_field sh hw r t,?_⟩
  intro β hb
  refine ⟨?_,HHM.half_filled_full m ω r t γ ξ hn d β,?_⟩
  · intro A
    rw [part_eq sh hw r t hb]
    exact ⟨Z_limit sh hw r t hb A,Z_pos sh hw r t hb A,regular sh hw r t hb A⟩
  intro a b z
  rw [corr_eq sh hw r t hb]
  exact pair_limit sh hw r t hb a b z

end Mirror
