module

public import Mirror.Channel
public import Mirror.MixedClock
public import Plaquette.Potential
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The Dirichlet price for a difference across one edge is at most one on every periodic grid. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Mirror Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open Filter Topology
namespace HHM.Label
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000
open HHM.Test

variable {n d : ℕ} {I : Type}
def dipole (x y : Grid n d) : Grid n d → ℝ := fun z => atomAt x z - atomAt y z

theorem dipole_mix (x y : Grid n d) (A : Grid n d → Sq I) :
    mix A (dipole x y) = A x - A y := by
  simp [mix,dipole,sub_smul,ite_smul,atomAt,sum_sub_distrib]

theorem dipole_cap (x y : Grid n d) :
    ∑ z, |dipole x y z| ≤ 2 := by
  refine (sum_le_sum fun z _ => abs_sub (atomAt x z) (atomAt y z)).trans ?_
  simp [sum_add_distrib,atomAt,apply_ite abs]; norm_num

theorem dipole_dir (i : Fin n) (x : Grid n d) :
    ∃ f, lap f = dipole x (step i x) ∧ dir f f ≤ 1 := by
  obtain ⟨f,hf,_⟩ := poisson (w:=dipole x (step i x))
    (by simp [dipole,atomAt,sum_sub_distrib])
  have he : dir f f = f x - f (step i x) := by
    rw [← lap_apply,hf]
    simp [dipole,atomAt,sub_mul,ite_mul,sum_sub_distrib]
  have hp (a : Fin n) (z : Grid n d) : 0 ≤ bondAt f f z (step a z) :=
    mul_self_nonneg _
  have hh : (dir f f)^2 ≤ dir f f := by
    conv_lhs => rw [he,sq]
    exact (single_le_sum (fun y _ => hp i y) (mem_univ x)).trans
      (single_le_sum (fun a _ => sum_nonneg fun z _ => hp a z) (mem_univ i))
  exact ⟨f,hf,by nlinarith only [hh]⟩

end HHM.Label
