module

public import Mirror.Restore
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The real part of the true equal-time pair. Charge conservation removes anomalous terms before the oscillator limit. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y z : I}

def bare (K : ℕ) (r : ℝ) (x : I) :=
  (1/2:ℝ) • ((pair K r x)ᵀ + pair K r x)

theorem bare_sym (K : ℕ) (r : ℝ) (x : I) : (bare K r x)ᵀ = bare K r x := by
  rw [bare,transpose_smul,transpose_add,transpose_transpose,add_comm]

theorem bare_norm (K : ℕ) (r : ℝ) (x : I) : ‖bare K r x‖ ≤ 1 := by
  rw [bare,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (plus_cap ((norm_tr _).le.trans (pair_short ..))
    (pair_short ..)) (abs_nonneg _)).trans (by norm_num)

theorem bare_off (h : x ≠ y) (r : ℝ) : Skip x (bare K r y) :=
  ((off_pair h r).tr.add (off_pair h r)).scale _

theorem Skip.bare_comm {W : Sq (States I K)} (h : Skip x W) (r : ℝ) :
    Commute W (bare K r x) := by
  rw [bare,bare_eq,tile_tr]
  exact ((h _ _ _).add_right (h _ _ _)).smul_right _

theorem pair_charge (K : ℕ) (r : ℝ) (x : I) :
    lie (totalCharge K I) (pair K r x) = (-2:ℝ) • pair K r x := by
  rw [totalCharge,lie_one x _ (fun _ hj => (off_pair hj r).Z.symm)]
  norm_num [lie,charge_eq,bare_eq,Matrix.sub_mul,Matrix.mul_sub,tile_mul]
  module

variable {E : Type} [Fintype E] (G : HHM.System I E K) (g β r : ℝ)

theorem charge_cancel (x y : I) :
    G.avg g β (pair K r x * pair K r y) = 0 := by
  have he := ward ((G.conserve g).smul_left (-β)) (pair K r x * pair K r y)
  rw [lie_mul,pair_charge,pair_charge,Matrix.smul_mul,Matrix.mul_smul,
    map_add,map_smul,smul_eq_mul] at he
  rw [System.avg]
  linarith only [he]

theorem pair_corr (h : x ≠ y) :
    G.avg g β ((pair K r x)ᵀ * pair K r y) =
      2 * G.avg g β (bare K r x * bare K r y) := by
  have hμ := G.law g β
  have hh : G.avg g β ((pair K r x)ᵀ * (pair K r y)ᵀ) = 0 := by
    rw [← transpose_mul,hμ.tr,charge_cancel]
  have ht : Commute (pair K r x) (pair K r y)ᵀ := by
    rw [bare_eq y,tile_tr]
    exact off_pair h.symm r _ _ _
  have he : G.avg g β (pair K r x * (pair K r y)ᵀ) =
      G.avg g β ((pair K r x)ᵀ * pair K r y) := by
    rw [ht.eq,← hμ.tr,transpose_mul,transpose_transpose]
  rw [bare,bare,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,
    Matrix.mul_add,Matrix.mul_add]
  simp only [map_smul,smul_eq_mul,map_add,hh,he,charge_cancel]
  ring

end HHM.Atom
