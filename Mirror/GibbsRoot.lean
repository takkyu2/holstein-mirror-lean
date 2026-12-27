module

public import Mirror.ExtraColumn
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The first oscillator moment per site controls a square root at the right end of a word. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped ComplexConjugate
open scoped Kronecker
open HHM.Atom
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {H : Sq I} {A B : CM I} {s : ℝ}

variable {K : ℕ} {μ : Sq (States I K) →ₗ[ℝ] ℝ}
def dress (x : I) (E : Op (Spin I)) : Sq (Ph K) →ₗ[ℝ] Sq (States I K) where
  toFun A := E ⊗ₖ place x K A
  map_add' A B := by rw [map_add,kronecker_add]
  map_smul' a B := by rw [map_smul,kronecker_smul]; rfl

theorem dress_eq (x : I) (E : Op (Spin I)) (A : Sq (Ph K)) :
    dress x E A = E ⊗ₖ localPh x A := rfl

theorem dress_mul (x : I) (E F : Op (Spin I)) (A B : Sq (Ph K)) :
    dress x E A * dress x F B = dress x (E*F) (A*B) := by
  rw [dress_eq,dress_eq,dress_eq,← mul_kronecker_mul,loc_mul]

theorem dress_unit (x : I) : dress x 1 (1 : Sq (Ph K)) = 1 := by
  rw [dress_eq,loc_one,one_kronecker_one]

theorem dress_tr (x : I) (E : Op (Spin I)) (A : Sq (Ph K)) :
    (dress x E A)ᵀ = dress x Eᵀ Aᵀ := by
  rw [dress_eq,dress_eq,← kroneckerMap_transpose,localPh_T]

theorem dress_norm (x : I) {E : Op (Spin I)} {A : Sq (Ph K)} (h : ‖E‖ ≤ 1)
    (a : ‖A‖ ≤ 1) : ‖dress x E A‖ ≤ 1 := tensor_short h ((loc_norm ..).trans a)

theorem odd_norm (K : ℕ) (x : I) : ‖oddSite K x‖ ≤ 2 := by
  rw [odd_eq]
  exact (plus_cap (tile_norm ..) (tile_norm ..)).trans (by rw [norm_one]; norm_num)

theorem root_moment {ω : ℝ} (h : Law μ) (hw : 1 ≤ ω) (x : I)
    (hx : μ (siteHam K ω x) ≤ 1) {d : ℕ} (hd : d ≤ 1) :
    μ ((dress x 1 (rootLevel K d))ᵀ * dress x 1 (rootLevel K d)) ≤ 4 := by
  rw [dress_tr,transpose_one,dress_mul,one_mul,root_gram,map_add,map_smul,dress_unit,
    map_add,map_smul,h.one,smul_eq_mul,mul_one]
  change μ (oscillator K x) + d ≤ 4
  have ho := (h.bound (oddSite K x)).trans (odd_norm ..)
  rw [siteHam,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hx
  have ha : μ (oscillator K x) ≤ 2 := le_of_mul_le_mul_left
    (by linarith only [hx,hw,(abs_le.mp ho).1]) (by linarith only [hw] : 0 < ω)
  linarith only [ha,show (d:ℝ) ≤ 1 by exact_mod_cast hd]

theorem with_root {A D : Sq (States I K)} (h : Law μ) (ha : ‖A‖ ≤ 1)
    (hd : μ (Dᵀ * D) ≤ 4) : |μ (A * D)| ≤ 2 := by
  have hu := (le_abs_self _).trans ((h.bound ((Aᵀ)ᵀ * Aᵀ)).trans <|
    (product_le ((norm_tr _).le.trans ((norm_tr _).le.trans ha)) ((norm_tr _).le.trans ha)))
  have hv := (h.cauchy_sq Aᵀ D).trans (mul_le_mul hu hd (h.square _) (by norm_num))
  rw [transpose_transpose] at hv
  exact le_of_sq_le_sq (by rw [sq_abs]; linarith only [hv]) (by norm_num)

end HHM.RT
