module

public import Mirror.Amplitude
public import Mirror.Discard
import Mathlib.Tactic.FinCases

/-! Sign of the pair transmitted through a single site. The loss on
reversing the spin order and the one on transposing the individual
legs are distinct. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Local Plaquette.Lattice Plaquette.Lattice.Time
open scoped Kronecker Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] (x : I) (K : ℕ) (ω r t : ℝ)

def τ : Bool → Sq (States I K)
  | false => tile x 3 0 1
  | true => tile x 0 3 1

theorem tau_tr (p : Bool) : (τ x K p)ᵀ = τ x K (!p) := by
  cases p <;> simp [τ,tile_tr]

theorem tau_norm (p : Bool) : ‖τ x K p‖ ≤ 1 := by
  cases p <;> exact (tile_norm ..).trans_eq norm_one

theorem tau_P (p : Bool) : Commute (P x K) (τ x K p) := by
  cases p <;> norm_num [Commute,SemiconjBy,τ,P_tile,Matrix.add_mul,Matrix.mul_add,tile_mul]

theorem P_double : P x K * τ x K false * P x K = tile x 3 0 (gnd K) := by
  norm_num [τ,P_tile,Matrix.add_mul,Matrix.mul_add,tile_mul,gnd,Matrix.single_mul_single_same]

theorem tau_skip {R : Sq (States I K)} (h : Skip x R) (p : Bool) :
    Commute R (τ x K p) := by
  cases p <;> exact h _ _ _

def inner (q : Bool) : Fin 4 := if q then 1 else 2

theorem into (q : Bool) :
    P x K * createW K r x q = polarity q • tile x 3 (inner q) (gnd K * displacement K r) := by
  cases q <;> norm_num [P_tile,c_up_eq,c_dn_eq,Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,
    tile_mul,inner,polarity]

theorem out (q : Bool) :
    createW K r x (!q) * P x K = tile x (inner q) 0 (displacement K r * gnd K) := by
  cases q <;> norm_num [P_tile,c_up_eq,c_dn_eq,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,
    tile_mul,inner]

theorem no_single (q p : Bool) : P x K * leg K r x q p * P x K = 0 := by
  cases p <;> cases q <;> norm_num [leg,P_tile,c_up_eq,c_dn_eq,transpose_add,transpose_sub,
    tile_tr,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,tile_mul]

theorem via (q : Bool) (i : Fin 4) (n : Ph K) :
    P x K * createW K r x q * u x i i n n * createW K r x (!q) * P x K =
    if i = inner q then
      (polarity q * (shift r 0 n.val * shift (-r) 0 n.val)) • tile x 3 0 (gnd K)
    else 0 := by
  rw [Matrix.mul_assoc _ (createW K r x (!q)),into,out,Matrix.smul_mul,Matrix.smul_mul,u,tile_mul]
  by_cases h : i = inner q
  · subst i
    rw [ite_eq_left rfl,tile_mul,ite_eq_left rfl,ite_eq_left rfl,
      ← Matrix.mul_assoc _ (displacement K r),ground_sandwich,dp,map_smul,smul_smul]
  rw [ite_eq_right (Ne.symm h),ite_eq_right h,zero_mul,smul_zero]

theorem two_creations (q : Bool) :
    P x K * createW K r x q * heat (siteHam K ω x) t * createW K r x (!q) * P x K =
      (polarity q * ampK K ω r t) • (P x K * τ x K false * P x K) := by
  rw [heat_spectral,P_double,ampK]
  simp only [Finset.mul_sum,Finset.sum_smul,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,via]
  rw [sum_eq_single_of_mem (inner q) (mem_univ _)]
  · refine sum_congr rfl fun n _ => ?_
    have he : fee (inner q) = 1/2 := by cases q <;> norm_num [fee,inner]
    rw [ite_eq_left rfl,smul_smul,energy,he,show -t*(ω*n.val+1/2) = (-1/2-ω*n.val)*t by ring]
    congr 1
    ring
  intro i _ hi; simp [hi]

theorem two_legs (q p : Bool) :
    P x K * leg K r x q p * heat (siteHam K ω x) t * leg K r x (!q) p * P x K =
      (polarity q * polarity p * ampK K ω r t) • (P x K * τ x K p * P x K) := by
  cases p
  · simpa only [leg,polarity,Bool.false_eq_true,ite_false,mul_one] using
      two_creations x K ω r t q
  have he := congrArg Matrix.transpose (two_creations x K ω r t (!q))
  simp only [transpose_mul,transpose_smul,heat_tr,(site_symm ..).eq,(P_proj ..).symm.eq,
    Bool.not_not,tau_tr,← Matrix.mul_assoc] at he
  have hs : polarity (!q) = polarity q * polarity true := by cases q <;> norm_num [polarity]
  rw [hs] at he
  exact he

end HHM.Atom
