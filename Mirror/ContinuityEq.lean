module

public import Mirror.PairCharge
public import Mirror.Weights
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Discrete continuity and the local stress commutator at every rank, with no projection onto a particle sector. -/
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

variable (m K : ℕ) (f : Grid n d → ℝ) (ω r t γ ξ : ℝ) (i : Fin n) (x : Grid n d)

theorem outgoing :
    lie (density m K f) (directed m K r t ξ i x) =
      (grad f i x/2) • directed m K r t ξ i x := by
  simp only [directed,lie_last,lie_smul,density_move,Finset.smul_sum,grad]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => smul_comm ..

theorem incoming :
    lie (density m K f) (directed m K r t ξ i x)ᵀ =
      (-(grad f i x/2)) • (directed m K r t ξ i x)ᵀ := by
  have he := congrArg Matrix.transpose (outgoing m K f r t ξ i x)
  rw [lie_tr,density_sym,transpose_smul] at he
  rw [neg_smul,← he,neg_neg]

theorem link_identity :
    lie (density m K f) (links m K r t ξ i x) =
      (-grad f i x) • current m K r t ξ i x := by
  rw [← sum_directions,lie_add,outgoing,incoming,current]
  module

theorem stress_identity :
    lie (density m K f) (current m K r t ξ i x) =
      (-grad f i x) • stress m K r t ξ i x := by
  rw [stress,← sum_directions,current,lie_smul,lie_sub,outgoing,incoming]
  module

def fluxSum := ∑ i, ∑ x, grad f i x • current m K r t ξ i x
def strain := ∑ i, ∑ x, (grad f i x)^2 • stress m K r t ξ i x

theorem continuity_eq :
    lie (density m K f) (ham n d m K ω r t γ ξ) = fluxSum m K f r t ξ := by
  simp only [ham,lie_sub,lie_last,density_local,sum_const_zero,zero_sub,link_identity,
    neg_smul,fluxSum,sum_neg_distrib,neg_neg]

theorem stress_eq :
    lie (density m K f) (lie (ham n d m K ω r t γ ξ) (density m K f)) =
      strain m K f r t ξ := by
  rw [lie_flip (ham n d m K ω r t γ ξ),continuity_eq,neg_lie]
  simp only [fluxSum,lie_last,lie_smul,stress_identity,smul_smul,smul_neg,neg_smul,sum_neg_distrib,
    neg_neg,strain,sq]

end HHM.RT
