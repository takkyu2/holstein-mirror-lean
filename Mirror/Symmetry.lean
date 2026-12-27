module

public import Mirror.Sparse
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Local charge of a hop, global particle conservation and the
identity between the two equatorial axes. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

def avg (g β : ℝ) := Gibbs.avg ((-β) • G.ham g)

theorem law (g β : ℝ) : Law (G.avg g β) := gibbs_law ((G.ham_sym g).smul _)

section
variable {x y : I}

theorem off_Z (h : x ≠ y) : Skip x (axisZ y K) := by
  rw [← YX]; exact (off_Y h).mul (off_X h)

theorem site_Z (x : I) (K : ℕ) (ω : ℝ) :
    Commute (siteHam K ω x) (axisZ x K) := by
  rw [siteHam,axisZ,charge_eq,odd_eq]
  apply Commute.add_left
  · apply Commute.smul_left
    rw [show oscillator K x = ∑ n : Ph K, (n.val:ℝ) • N x n from by
      conv_lhs => rw [← mul_one (oscillator K x),← u_sum x K]
      simp only [Finset.mul_sum,osc_unit,N_eq,smul_sum]
      rw [sum_comm]]
    apply Commute.sum_left
    intro n _
    apply Commute.smul_left
    rw [N_eq]
    apply Commute.sum_left
    intro i _
    fin_cases i <;> norm_num [Commute,SemiconjBy,u,Matrix.mul_sub,Matrix.sub_mul,tile_mul]
  · apply Commute.smul_left
    norm_num [Commute,SemiconjBy,Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.sub_mul,tile_mul]

theorem create_Z (x : I) (K : ℕ) (r : ℝ) (q : Bool) :
    lie (axisZ x K) (createW K r x q) = createW K r x q := by
  cases q <;> norm_num [lie,axisZ,charge_eq,c_up_eq,c_dn_eq,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_sub,Matrix.sub_mul,tile_mul] <;> abel

theorem destroy_Z (x : I) (K : ℕ) (r : ℝ) (q : Bool) :
    lie (axisZ x K) (createW K r x q)ᵀ = -(createW K r x q)ᵀ := by
  have he := congrArg Matrix.transpose (create_Z x K r q)
  rwa [lie_tr,Z_tr,neg_eq_iff_eq_neg] at he

theorem move_Z_left (K : ℕ) (r : ℝ) (h : x ≠ y) :
    lie (axisZ x K) (move K r x y) = -move K r x y := by
  rw [move,lie_last,← sum_neg_distrib]
  apply sum_congr rfl
  intro q _
  rw [lie_mul,lie_eq_zero ((off_Z h.symm).make r q),destroy_Z,zero_mul,mul_neg,zero_add]

theorem move_Z_right (K : ℕ) (r : ℝ) (h : x ≠ y) :
    lie (axisZ y K) (move K r x y) = move K r x y := by
  have he := congrArg Matrix.transpose (move_Z_left K r h.symm)
  rwa [lie_tr,Z_tr,transpose_neg,move_T,neg_inj] at he

theorem move_N (K : ℕ) (r : ℝ) (x y : I) : Commute (move K r x y) (totalCharge K I) := by
  apply Commute.symm
  apply sub_eq_zero.mp
  change lie _ _ = _
  rw [move,lie_last]
  apply sum_eq_zero
  intro q _
  have he (z : I) : lie (totalCharge K I) (createW K r z q) = createW K r z q :=
    (lie_one z _ (fun _ hj => (off_Z hj.symm).make r q)).trans (create_Z ..)
  have ha : (totalCharge K I)ᵀ = totalCharge K I := by
    rw [totalCharge,transpose_sum]
    exact sum_congr rfl fun _ _ => Z_tr ..
  have hd := congrArg Matrix.transpose (he x)
  rw [lie_tr,ha,neg_eq_iff_eq_neg] at hd
  rw [lie_mul,he,hd,mul_neg,add_neg_cancel]

theorem conserve (g : ℝ) : Commute (G.ham g) (totalCharge K I) := by
  apply Commute.add_left
  · apply Commute.sum_left
    intro x _
    apply Commute.sum_right
    intro y _
    by_cases h : x = y
    · subst y; exact site_Z ..
    exact (off_site (Ne.symm h) _).Z
  apply Commute.smul_left
  apply Commute.sum_left
  intro e _
  exact ((move_N ..).add_left (move_N ..)).smul_left _

theorem equator (g β : ℝ) (x y : I) :
    G.avg g β (axisX x K * axisX y K) = -G.avg g β (axisY x K * axisY y K) := by
  apply Lie_U1 ((G.conserve g).smul_left _)
  · rw [totalCharge,lie_one x _ (fun _ hj => (off_X hj).Z.symm)]
    rw [lie,ZX,XZ]
    module
  rw [totalCharge,lie_one y _ (fun _ hj => (off_Y hj).Z.symm)]
  rw [lie,ZY,YZ]
  module

end
end HHM.System
