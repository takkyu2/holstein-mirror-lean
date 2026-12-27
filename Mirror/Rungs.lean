module

public import Mirror.Trip

/-! Two-site excitation identities. Each summand is an exact
eigenoperator on the initially low subspace of this edge. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y : I}
variable (h : x ≠ y) (n m : Ph K) (ω r : ℝ)
include h

theorem rung_energy :
    (siteHam K ω x + siteHam K ω y) * (both x y n m * bond K r x y * bed x y K) =
      denom ω (n.val,m.val) • (both x y n m * bond K r x y * bed x y K) := by
  have hc (q : Bool) : (siteHam K ω x + siteHam K ω y) * trip y x m n r q =
      denom ω (n.val,m.val) • trip y x m n r q := by
    rw [add_comm (siteHam K ω x),trip_energy h.symm,denom,denom,add_comm (m.val:ℝ)]
  rw [trip_bond h,Matrix.mul_add]
  simp only [Finset.mul_sum,trip_energy h,hc,smul_add,Finset.smul_sum]

theorem rung_left : P x K * (both x y n m * bond K r x y * bed x y K) = 0 := by
  rw [trip_bond h,Matrix.mul_add]
  simp only [Finset.mul_sum,(trip_clear h n m r _).1,(trip_clear h.symm m n r _).2,
    sum_const_zero,add_zero]

theorem lift_link (K : ℕ) (hw : 0 ≤ ω) :
    (siteHam K ω x + siteHam K ω y) * (resolvent x y K ω * bond K r x y * bed x y K) =
      bond K r x y * bed x y K := by
  conv_rhs => rw [← one_mul (bond K r x y),← both_sum x y K]
  simp only [resolvent,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,rung_energy h]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have ht := (zero_lt_one.trans_le (denom_ge ω hw (i.val,j.val))).ne'
  rw [smul_smul,inv_mul_cancel₀ ht,one_smul]

theorem no_return (K : ℕ) :
    P x K * (resolvent x y K ω * bond K r x y * bed x y K) = 0 := by
  simp only [resolvent,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    rung_left h,smul_zero,sum_const_zero]

theorem no_direct (K : ℕ) : P x K * (bond K r x y * bed x y K) = 0 := by
  rw [← one_mul (bond K r x y),← both_sum x y K]
  simp only [Finset.sum_mul,Finset.mul_sum,rung_left h,sum_const_zero]

theorem res_swap (K : ℕ) : resolvent y x K ω = resolvent x y K ω := by
  rw [resolvent,resolvent,sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [both_rev h,denom,denom,add_comm (j.val:ℝ)]

end HHM.Atom
