module

public import Plaquette.Peierls
public import Plaquette.Tangent
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Variational comparison with a reference Hamiltonian. -/
@[expose] public section
noncomputable section
open Matrix Finset NormedSpace
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor


variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem weighted_trial [Nonempty κ] {K H : Sq κ} (hk : K.IsSymm) (hh : H.IsSymm)
    {μ : Sq κ →ₗ[ℝ] ℝ} (hm : Law μ) {c : ℝ} (hc : (exp H).trace ≤ Real.exp c) :
    μ K ≤ Gibbs.avg K (K-H) + c := by
  rw [← Real.exp_le_exp,Real.exp_add]
  exact (score_cap hk hm).trans ((Gibbs.endpoint hk hh (le_refl _)).trans
    (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le))


end Lattice
end Plaquette
