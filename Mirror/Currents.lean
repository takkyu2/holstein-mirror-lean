module

public import Mirror.Separation
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The first phase derivative is i times a real skew matrix. The second derivative carries two factors of the electron charge in pair units. -/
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

open Atom Cells
variable (m K : ℕ) (r t ξ : ℝ) (j : Fin n) (x : Grid n d)

def current :=
  (1/2:ℝ) • ((directed m K r t ξ j x)ᵀ - directed m K r t ξ j x)
def stress := (1/4:ℝ) • links m K r t ξ j x
def zone := sites m x ∪ sites m (step j x)

theorem current_tr : (current m K r t ξ j x)ᵀ = -current m K r t ξ j x := by
  rw [current,transpose_smul,transpose_sub,transpose_transpose,← smul_neg,neg_sub]

theorem glide_d (i : Fin n) :
    (glide i d m K).push (directed m K r t ξ j x) =
      (directed m K r t ξ j (step i x))ᵀ := by
  simp only [directed,map_sum,glide,map_smul,transpose_sum,transpose_smul,move_T]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  have hn : (x,b) ≠ (step j x,c) := fun h => step_ne j x (congrArg Prod.fst h.symm)
  rw [invert_move _ _ _ _ hn,moved_at,moved_at,step_switch i j,smul_smul]
  congr 1
  simp only [link,modulate,← anti_sign i j x]
  ring

theorem glide_current (i : Fin n) :
    (glide i d m K).push (current m K r t ξ j x) = -current m K r t ξ j (step i x) := by
  rw [current,current,map_smul,map_sub,Signed.push_transpose,glide_d,transpose_transpose,
    ← smul_neg,neg_sub]

theorem glide_stress (i : Fin n) :
    (glide i d m K).push (stress m K r t ξ j x) = stress m K r t ξ j (step i x) := by
  rw [stress,stress,map_smul,glide_links]

theorem zone_space : Within (zone m j x) x := by
  intro a ha
  rw [zone,mem_union,sites_mem,sites_mem] at ha
  rcases ha with h|h
  · rw [← h,sub_self,dist_zero]; decide
  rw [← h,dist_symm]
  exact dist_step j x

theorem zone_card (hm : m ≤ 32) : (zone m j x).card ≤ 64 := by
  apply (card_union_le ..).trans
  rw [sites_card,sites_card]; omega

theorem on_d (sh : Shape n d m γ ξ) (hw : 1 ≤ ω) :
    (crystal sh K r hw).On (zone m j x) (directed m K r t ξ j x) := by
  intro a ha
  rw [zone,mem_union,sites_mem,sites_mem,not_or] at ha
  exact Skip.many _ _ fun b _ => Skip.many _ _ fun c _ => (off_move
    (show a ≠ (x,b) from fun he => ha.1 (congrArg Prod.fst he.symm))
    (show a ≠ (step j x,c) from fun he => ha.2 (congrArg Prod.fst he.symm)) _).scale _

theorem on_current (sh : Shape n d m γ ξ) (hw : 1 ≤ ω) :
    (crystal sh K r hw).On (zone m j x) (current m K r t ξ j x) := by
  have he := on_d m K r t ξ j x sh hw
  exact (he.tr.minus he).scale _

theorem locate_current : Located (zone m j x) (current m K r t ξ j x) := by
  intro X h
  have hl (a : Fin m) := h (x,a) (mem_union_left _ ((sites_mem ..).mpr rfl))
  have hr (a : Fin m) := h (step j x,a) (mem_union_right _ ((sites_mem ..).mpr rfl))
  rw [current,directed,transpose_sum]
  apply Commute.smul_right
  apply Commute.sub_right
  · apply Commute.sum_right
    intro b _
    rw [transpose_sum]
    apply Commute.sum_right
    intro c _
    rw [transpose_smul,move_T]
    exact (System.passes (hr c) (hl b) _).symm.smul_right _
  exact Commute.sum_right _ _ _ fun b _ => Commute.sum_right _ _ _ fun c _ =>
    (System.passes (hl b) (hr c) _).symm.smul_right _

end HHM.RT
