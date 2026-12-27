module

public import Mirror.Selectors

/-! One electron from a low state with prescribed intermediate
oscillator number. The sign in an annihilation depends on the spin. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Local Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} (x : I) (n : Ph K) (r : ℝ)

def enter (q p : Bool) := N x n * leg K r x q p * P x K

theorem number_gate (A : Sq (Ph K)) :
    single n n 1 * (A * gnd K) = A n 0 • single n 0 1 := by
  rw [gnd,← Matrix.mul_assoc,Matrix.single_mul_mul_single,Matrix.smul_single,smul_eq_mul,
    one_mul,mul_one]

theorem enter_c (q : Bool) :
    enter x n r q false = shift r 0 n.val • u x (inner (!q)) 0 n 0 := by
  have he := out x K r (!q)
  rw [Bool.not_not] at he
  rw [enter,leg,Matrix.mul_assoc,he,N_tile,number_gate,map_smul]
  rfl

theorem enter_a (q : Bool) :
    enter x n r q true = (polarity q * shift (-r) 0 n.val) • u x (inner q) 3 n 0 := by
  have he := congrArg Matrix.transpose (into x K r q)
  rw [transpose_mul,(P_proj ..).symm.eq,transpose_smul,tile_tr,transpose_mul,
    show (gnd K)ᵀ = gnd K from transpose_single ..] at he
  rw [enter,leg,Matrix.mul_assoc,he,Matrix.mul_smul,N_tile,number_gate,map_smul,smul_smul]
  have hf : (displacement K r)ᵀ n 0 = shift (-r) 0 n.val := shift_swap r n.val 0
  rw [hf]; rfl

theorem enter_energy (ω : ℝ) (q p : Bool) :
    siteHam K ω x * enter x n r q p = (ω*n.val+1/2) • enter x n r q p := by
  have he (a : Bool) : energy ω (inner a) n = ω*n.val+1/2 := by
    cases a <;> norm_num [energy,inner,fee]
  cases p
  · rw [enter_c,Matrix.mul_smul,energy_unit,he,smul_comm]
  rw [enter_a,Matrix.mul_smul,energy_unit,he,smul_comm]

theorem enter_off (q p : Bool) : P x K * enter x n r q p = 0 := by
  cases q <;> cases p <;> norm_num [P,enter_a,enter_c,Matrix.mul_smul,Matrix.add_mul,u_mul,inner]

theorem enter_skip {R : Sq (States I K)} (h : Skip x R) (q p : Bool) :
    Commute R (enter x n r q p) :=
  ((N_comm x h n).mul_right (h.mark r p q)).mul_right h.vacuum

theorem enter_tskip {R : Sq (States I K)} (h : Skip x R) (q p : Bool) :
    Commute R (enter x n r q p)ᵀ := by
  have he := congrArg Matrix.transpose (enter_skip x n r h.tr q p).eq
  rw [transpose_mul,transpose_mul,transpose_transpose] at he
  exact he.symm

end HHM.Atom
