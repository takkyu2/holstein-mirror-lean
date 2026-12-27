module

public import Mirror.Fixed
public import Mirror.Bare
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Single-site heat products with arbitrary external oscillator levels. All oscillator sums are taken in the displaced basis. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y z : I}

open Real Word Plaquette.Local Plaquette.Lattice.Time
def damp (K : ℕ) (ω w t : ℝ) : Sq (Ph K) :=
  Matrix.diagonal fun i => exp (-t*(ω*i.val+w))

variable (x : I) (K : ℕ) (ω r t : ℝ)

theorem tile_expand (i j : Fin 4) (A : Sq (Ph K)) :
    tile x i j A = ∑ n, ∑ m, A n m • u x i j n m := by
  simp only [u,← map_smul,← map_sum]
  congr 1
  ext n m
  simp [Matrix.sum_apply,Matrix.single_apply,ite_and]

theorem tile_damp (i : Fin 4) :
    tile x i i (damp K ω (fee i) t) =
      ∑ n, exp (-t*energy ω i n) • u x i i n n := by
  rw [tile_expand]
  simp [damp,Matrix.diagonal_apply,energy,ite_smul,sum_ite_eq]

theorem heat_tiles :
    heat (siteHam K ω x) t = ∑ i, tile x i i (damp K ω (fee i) t) := by
  rw [heat_spectral]
  exact sum_congr rfl fun i _ => (tile_damp ..).symm

theorem damp_left (i j : Fin 4) (A : Sq (Ph K)) :
    heat (siteHam K ω x) t * tile x i j A = tile x i j (damp K ω (fee i) t * A) := by
  simp only [heat_tiles,Finset.sum_mul,tile_mul,sum_ite_eq',mem_univ,ite_true]

theorem damp_right (i j : Fin 4) (A : Sq (Ph K)) :
    tile x i j A * heat (siteHam K ω x) t = tile x i j (A * damp K ω (fee j) t) := by
  simp only [heat_tiles,Finset.mul_sum,tile_mul,sum_ite_eq,mem_univ,ite_true]

def bridge (K : ℕ) (ω r l t u : ℝ) :=
  damp K ω 0 l * (displacement K r * damp K ω (1/2) t * displacement K r) * damp K ω 0 u

theorem concrete (q : Bool) (l u : ℝ) :
    fixed (siteHam K ω x) l t u (createW K r x q) (createW K r x (!q)) =
      polarity q • tile x 3 0 (bridge K ω r l t u) := by
  cases q <;>
    norm_num [fixed,polarity,c_up_eq,c_dn_eq,Matrix.add_mul,Matrix.sub_mul,
      Matrix.mul_sub,Matrix.mul_add,damp_right,tile_mul,damp_left,fee,bridge]

theorem target_heat (v : ℝ) :
    wrap (siteHam K ω x) v (pair K r x)ᵀ =
    tile x 3 0 (damp K ω 0 v * (bareShift K r)ᵀ * damp K ω 0 v) := by
  rw [wrap,bare_eq,tile_tr,damp_left,damp_right]
  norm_num [fee]

end HHM.Atom
