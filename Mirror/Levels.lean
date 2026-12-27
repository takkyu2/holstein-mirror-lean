module

public import Mirror.Units
public import Plaquette.Splice
import Mathlib.Tactic.FinCases

/-! Local energies and heat evolution on exact matrix units. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice Plaquette.Lattice.Time
open scoped Kronecker Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}

theorem heat_scalar (s t : ℝ) :
    heat (s • (1 : Sq I)) t = Real.exp (-t*s) • (1 : Sq I) := by
  rw [heat,smul_smul,← Matrix.diagonal_one,← diagonal_smul,Matrix.exp_diagonal,← diagonal_smul]
  congr 1
  funext i
  rw [Real.exp_eq_exp_ℝ]
  have he := NormedSpace.map_exp (Pi.evalRingHom (fun _ : I => ℝ) i) (continuous_apply i)
    ((-t*s) • (fun _ : I => (1:ℝ)))
  change _ = NormedSpace.exp ((-t*s) * 1) at he
  rw [mul_one] at he
  simpa only [Pi.smul_apply,smul_eq_mul,mul_one,Pi.evalRingHom_apply] using he

theorem eig_heat {A X : Sq I} {s : ℝ} (h : A*X = s • X) (t : ℝ) :
    heat A t * X = Real.exp (-t*s) • X := by
  have hh : SemiconjBy X (s • (1 : Sq I)) A := by
    rw [SemiconjBy,Matrix.mul_smul,mul_one,h]
  rw [← heat_through hh,heat_scalar,Matrix.mul_smul,mul_one]

def fee (i : Fin 4) : ℝ := if i = 0 ∨ i = 3 then 0 else 1/2

def energy (ω : ℝ) (i : Fin 4) (n : Ph K) := ω*n.val + fee i

def gnd (K : ℕ) : Sq (Ph K) := single 0 0 1

variable (x : I)

def P (K : ℕ) := u x 0 0 (0 : Ph K) 0 + u x 3 3 (0 : Ph K) 0

theorem P_tile (K : ℕ) : P x K = tile x 0 0 (gnd K) + tile x 3 3 (gnd K) := rfl

theorem P_proj (K : ℕ) : Projection (P x K) where
  symm := by simp only [IsSymm,P,transpose_add,u_tr]
  idem := by norm_num [P,Matrix.add_mul,Matrix.mul_add,u_mul]

theorem P_bound (K : ℕ) : ‖P x K‖ ≤ 1 := short (P_proj ..)

theorem osc_unit (i j : Fin 4) (n m : Ph K) :
    oscillator K x * u x i j n m = (n.val:ℝ) • u x i j n m := by
  have he : levelOp K * single n m (1:ℝ) = (n.val:ℝ) • single n m (1:ℝ) := by
    ext a b
    simp only [levelOp,diagonal_mul,Matrix.single_apply,Matrix.smul_apply,smul_eq_mul]
    split
    · next h => rw [h.1]
    simp
  rw [oscillator,u,tile_eq,← mul_kronecker_mul,one_mul,loc_mul,he]
  change e x i j ⊗ₖ (place x K ((n.val:ℝ) • single n m 1)) = _
  rw [map_smul,kronecker_smul]; rfl

theorem odd_unit (i j : Fin 4) (n m : Ph K) :
    (1/2:ℝ) • oddSite K x * u x i j n m = fee i • u x i j n m := by
  rw [Matrix.smul_mul,odd_eq,Matrix.add_mul]
  fin_cases i <;> norm_num [u,tile_mul,fee]

theorem energy_unit (ω : ℝ) (i j : Fin 4) (n m : Ph K) :
    siteHam K ω x * u x i j n m = energy ω i n • u x i j n m := by
  rw [siteHam,Matrix.add_mul,odd_unit,Matrix.smul_mul,osc_unit,smul_smul,← add_smul]
  rfl

theorem heat_unit (ω t : ℝ) (i j : Fin 4) (n m : Ph K) :
    heat (siteHam K ω x) t * u x i j n m = Real.exp (-t*energy ω i n) • u x i j n m :=
  eig_heat (energy_unit ..) _

theorem annihilates (K : ℕ) (ω : ℝ) : siteHam K ω x * P x K = 0 := by
  simp [P,Matrix.mul_add,energy_unit,energy,fee]

theorem site_symm (K : ℕ) (ω : ℝ) : (siteHam K ω x).IsSymm := by
  simp only [IsSymm,siteHam,odd_eq,transpose_add,transpose_smul,tile_tr,transpose_one,
    oscillator,← kroneckerMap_transpose,localPh_T,levelOp,diagonal_transpose]

theorem atom_heat_left (K : ℕ) (ω t : ℝ) : heat (siteHam K ω x) t * P x K = P x K :=
  heat_kills (annihilates ..) _

theorem atom_heat_right (K : ℕ) (ω t : ℝ) : P x K * heat (siteHam K ω x) t = P x K := by
  have he := congrArg Matrix.transpose (atom_heat_left x K ω t)
  rwa [transpose_mul,heat_tr,(site_symm ..).eq,(P_proj ..).symm.eq] at he

theorem heat_spectral (K : ℕ) (ω t : ℝ) :
    heat (siteHam K ω x) t =
      ∑ i, ∑ n : Ph K, Real.exp (-t*energy ω i n) • u x i i n n := by
  conv_lhs => rw [← mul_one (heat (siteHam K ω x) t),← u_sum x K]
  simp only [Finset.mul_sum,heat_unit]

end HHM.Atom
