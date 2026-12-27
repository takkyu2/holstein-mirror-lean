module

public import Mirror.Tail
public import Mirror.Wrap

/-! Operators in the commutant of every local matrix unit, including
odd ones. After removing the incident hopping terms the environment
belongs to this commutant. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice Plaquette.Lattice.Time
open scoped Kronecker Matrix.Norms.L2Operator
namespace HHM.Atom

variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}

def Skip (x : I) (R : Sq (States I K)) :=
  ∀ i j (A : Sq (Ph K)), Commute R (tile x i j A)

namespace Skip
variable {R S : Sq (States I K)} {x : I}

theorem zero (x : I) : Skip x (0 : Sq (States I K)) := fun _ _ _ => Commute.zero_left _

theorem one (x : I) : Skip x (1 : Sq (States I K)) := fun _ _ _ => Commute.one_left _

theorem add (h : Skip x R) (g : Skip x S) : Skip x (R+S) :=
  fun i j A => (h i j A).add_left (g i j A)

theorem mul (h : Skip x R) (g : Skip x S) : Skip x (R*S) :=
  fun i j A => (h i j A).mul_left (g i j A)

theorem sub (h : Skip x R) (g : Skip x S) : Skip x (R-S) :=
  fun i j A => (h i j A).sub_left (g i j A)

theorem scale (h : Skip x R) (a : ℝ) : Skip x (a • R) :=
  fun i j A => (h i j A).smul_left _

theorem many {J : Type} (F : J → Sq (States I K)) (s : Finset J)
    (h : ∀ i ∈ s, Skip x (F i)) : Skip x (∑ i ∈ s, F i) :=
  fun i j A => Commute.sum_left _ _ _ (fun a ha => h a ha i j A)

theorem tr (h : Skip x R) : Skip x Rᵀ := by
  intro i j A
  have he := congrArg Matrix.transpose (h j i Aᵀ).eq
  rw [transpose_mul,transpose_mul,tile_tr,transpose_transpose] at he
  exact he.symm

theorem warm (h : Skip x R) (t : ℝ) : Skip x (heat R t) :=
  fun i j A => (heat_through (h i j A).symm t).symm

theorem vacuum (h : Skip x R) : Commute R (P x K) :=
  (h 0 0 _).add_right (h 3 3 _)

theorem osc (h : Skip x R) : Commute R (oscillator K x) := by
  have he : oscillator K x = ∑ i, tile x i i (levelOp K) := by
    simp only [tile_eq,← kron_sum,e_sum,oscillator]
  rw [he]
  exact Commute.sum_right _ _ _ (fun i _ => h i i _)

theorem odd (h : Skip x R) : Commute R (oddSite K x) := by
  rw [odd_eq]; exact (h 1 1 _).add_right (h 2 2 _)

theorem site (h : Skip x R) (ω : ℝ) : Commute R (siteHam K ω x) :=
  (h.osc.smul_right _).add_right (h.odd.smul_right _)

theorem free (h : Skip x R) (ω t : ℝ) : Commute R (heat (siteHam K ω x) t) :=
  heat_through (h.site ω) t

theorem make (h : Skip x R) (r : ℝ) (q : Bool) : Commute R (createW K r x q) := by
  cases q
  · rw [c_up_eq]; exact (h ..).add_right (h ..)
  rw [c_dn_eq]; exact (h ..).sub_right (h ..)

theorem mark (h : Skip x R) (r : ℝ) (p q : Bool) : Commute R (leg K r x q p) := by
  cases p
  · exact h.make r q
  have he := congrArg Matrix.transpose (h.tr.make r q).eq
  rw [transpose_mul,transpose_mul,transpose_transpose] at he
  exact he.symm

end Skip

variable {x : I} {ω : ℝ} {R S : Sq (States I K)}

structure Detached (x : I) (ω : ℝ) (S R : Sq (States I K)) : Prop where
  env : Skip x R
  eq : S = R + siteHam K ω x

namespace Detached
variable (h : Detached x ω S R)
include h

theorem travel (t : ℝ) :
    heat S t = heat R t * heat (siteHam K ω x) t := by
  rw [h.eq,heat_shift (h.env.site _)]

theorem commute : Commute S (P x K) := by
  have hh := congrArg Matrix.transpose (annihilates x K ω)
  rw [transpose_mul,(site_symm ..).eq,(P_proj ..).symm.eq,transpose_zero] at hh
  rw [h.eq]
  exact h.env.vacuum.add_left (show Commute _ _ from (annihilates ..).trans hh.symm)

theorem passes (t : ℝ) : Commute (heat S t) (P x K) :=
  (heat_through h.commute.symm t).symm

theorem lift (t : ℝ) (i : Fin 4) (n : Ph K) :
    u x i 0 n 0 * heat S t * u x 0 i 0 n = heat R t * u x i i n n := by
  have hv : Commute (heat R t) (u x i 0 n 0) := h.env.warm t i 0 _
  have hu : heat (siteHam K ω x) t * u x 0 i 0 n = u x 0 i 0 n := by
    simp [heat_unit,energy,fee]
  rw [h.travel,← Matrix.mul_assoc,hv.symm.eq,Matrix.mul_assoc,Matrix.mul_assoc,hu,u_mul,
    ite_eq_left (by simp)]

theorem excited (t : ℝ) :
    heat S t * (1-P x K) = ∑ i, ∑ n : Ph K,
      leak ω t i n • (u x i 0 n 0 * heat S t * u x 0 i 0 n) := by
  simp only [h.lift]
  rw [h.travel,Matrix.mul_assoc,hot_heat]
  simp only [Finset.mul_sum,Matrix.mul_smul]

end Detached
end HHM.Atom
