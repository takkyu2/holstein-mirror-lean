module

public import Mirror.ClockLine
public import Plaquette.Potential
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Dirichlet cost from an explicit primitive on the longitudinal axis. This avoids estimates on a continuum Green function. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open Plaquette.Crystal HHM.Ground
namespace HHM.RT.Rod
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d R W : ℕ}

theorem poisson_flow (j : Fin n) (f g : Grid n d → ℝ)
    (hg : ∀ x, f x = g x - g (previous j x)) :
    ∃ p, lap p = f ∧ dir p p ≤ squareSum g := by
  have hz : ∑ x, f x = 0 := by
    have he : (∑ x, g (previous j x)) = ∑ x, g x := Equiv.sum_comp (advance j d).symm g
    simp only [hg,sum_sub_distrib,he,sub_self]
  obtain ⟨p,hp,_⟩ := poisson hz
  refine ⟨p,hp,?_⟩
  have hh : dir p p = ∑ x, g x * (p x-p (step j x)) := by
    have he : (∑ x, g (previous j x)*p x) = ∑ x, g x*p (step j x) :=
      Fintype.sum_equiv (advance j d).symm _ _ fun x => by
        change _ = g (previous j x)*p (step j (previous j x))
        rw [step_previous]
    rw [← lap_apply,hp]
    simp only [hg,sub_mul,mul_sub,sum_sub_distrib,he]
  have he : 2 * dir p p ≤ squareSum g + ∑ x, bondAt p p x (step j x) := by
    rw [hh,Finset.mul_sum,squareSum,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    unfold bondAt
    linarith only [sq_nonneg (g x - (p x-p (step j x)))]
  have ht : (∑ x, bondAt p p x (step j x)) ≤ dir p p :=
    single_le_sum (f:=fun i => ∑ x, bondAt p p x (step i x))
      (fun i _ => sum_nonneg fun _ _ => bond_nonneg ..) (mem_univ j)
  linarith only [he,ht]

def primitive (R : ℕ) (x : Cycle d) := slide (2*R) (tent R) x

theorem primitive_cost (hr : R ≤ 2*(d+1)) :
    (∑ x : Cycle d, primitive R x ^2) ≤ 4*(R:ℝ)^5 := by
  have hp (x : Cycle d) : primitive R x ≤ 2*(R:ℝ)^2 := by
    refine (sum_le_sum (s:=range (2*R)) fun i _ => tent_top R (x-(i:Cycle d))).trans ?_
    rw [sum_const,nsmul_eq_mul,card_range]; push_cast; exact le_of_eq (by ring)
  have hh := sum_le_sum (s:=univ) fun x _ =>
    mul_le_mul_of_nonneg_right (hp x)
      (show 0 ≤ primitive R x by unfold primitive slide; exact sum_nonneg fun _ _ => tent_nonneg ..)
  simp only [← sq,← Finset.mul_sum] at hh
  refine hh.trans ?_
  unfold primitive
  rw [slide_sum,tent_sum hr]; push_cast; exact le_of_eq (by ring)

theorem slab_prev (j : Fin n) (W : ℕ) (F : Cycle d → ℝ) (x : Grid n d) :
    slab j W F (previous j x) = slab j W (fun y => F (y-1)) x := by
  rw [slab,slab,tube_value,tube_value]
  simp only [previous]
  congr 1
  exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_erase.mp hi).1]

theorem trial_potential (j : Fin n) (hr : R ≤ 2*(d+1)) (hw : W ≤ 2*(d+1)) :
    ∃ p, lap p = trial j d R W ∧ dir p p ≤ 4*(R:ℝ)^5 * breadth n W := by
  have he (x : Grid n d) : trial j d R W x = slab j W (primitive R) x -
      slab j W (primitive R) (previous j x) := by
    rw [slab_prev,trial,slab,slab,slab,tube_value,tube_value,tube_value,← sub_mul,
      primitive,primitive,slide_diff,bipolar]
  obtain ⟨p,hp,hc⟩ := poisson_flow j _ _ he
  refine ⟨p,hp,hc.trans ?_⟩
  rw [slab_l2 hw]
  exact mul_le_mul_of_nonneg_right (primitive_cost hr) (by unfold breadth; positivity)

end HHM.RT.Rod
