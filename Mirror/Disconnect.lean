module

public import Mirror.Symmetry
public import Plaquette.Entropy
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A cut at one site lowers the partition function. Its thermal
expectation of every removed edge vanishes by the local Ward identity. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

open Time
def incident (g : ℝ) (i : I) := g • ∑ e ∈ G.starAt i, G.T e
def cut (g : ℝ) (i : I) := G.ham g - G.incident g i
def rest (g : ℝ) (i : I) := G.cut g i - siteHam K G.ω i

theorem cut_skip (g : ℝ) (i : I) : Skip i (G.rest g i) := by
  obtain ⟨R,h⟩ := G.toNet.remove K G.ω G.r g i
  have hh : G.cut g i = R + siteHam K G.ω i := h.eq
  rw [rest,hh,add_sub_cancel_right]
  exact h.env

theorem cut_eq (g : ℝ) (i : I) : G.cut g i = G.rest g i + siteHam K G.ω i :=
  (sub_add_cancel ..).symm

theorem incident_sym (g : ℝ) (i : I) : (G.incident g i).IsSymm := by
  rw [IsSymm,incident,transpose_smul,transpose_sum]
  exact congrArg (g • ·) (sum_congr rfl fun e _ => (G.T_sym e).eq)

theorem cut_sym (g : ℝ) (i : I) : (G.cut g i).IsSymm :=
  (G.ham_sym g).sub (G.incident_sym g i)

theorem rest_sym (g : ℝ) (i : I) : (G.rest g i).IsSymm :=
  (G.cut_sym g i).sub (site_symm ..)

theorem cut_Z (g : ℝ) (i : I) : Commute (G.cut g i) (axisZ i K) := by
  rw [G.cut_eq]
  exact (G.cut_skip g i).Z.add_left (site_Z ..)

theorem edge_zero (g β : ℝ) (i : I) (e : E) (he : e ∈ G.starAt i) :
    state (G.cut g i) β (G.T e) = 0 := by
  have hc := (G.cut_Z g i).smul_left (-β)
  have ha := ward hc (move K G.r (G.left e) (G.right e))
  have hb := ward hc (move K G.r (G.right e) (G.left e))
  rw [state,T,Net.T,bond,map_smul,map_add]
  rw [Net.in_star,Net.at_end] at he
  rcases he with rfl|rfl
  · rw [move_Z_left K _ (G.diff e),map_neg,neg_eq_zero] at ha
    rw [move_Z_right K _ (G.diff e).symm] at hb
    rw [ha,hb,add_zero,smul_zero]
  rw [move_Z_right K _ (G.diff e)] at ha
  rw [move_Z_left K _ (G.diff e).symm,map_neg,neg_eq_zero] at hb
  rw [ha,hb,add_zero,smul_zero]

theorem cut_partition (g β : ℝ) (i : I) :
    partition (G.cut g i) β ≤ partition (G.ham g) β := by
  have hz : state (G.cut g i) β (G.incident g i) = 0 := by
    rw [incident,map_smul,map_sum,sum_eq_zero (fun e h => G.edge_zero g β i e h),smul_zero]
  have hh : state (G.cut g i) β ((-β) • G.cut g i - (-β) • G.ham g) ≤ 0 := by
    rw [← smul_sub,show G.cut g i - G.ham g = -G.incident g i by rw [cut]; abel,
      map_smul,map_neg,hz,neg_zero,smul_zero]
  have ht := Gibbs.endpoint ((G.cut_sym g i).smul _) ((G.ham_sym g).smul _) hh
  rw [Real.exp_zero,one_mul] at ht
  exact ht

theorem one_leg (x y : I) (K : ℕ) (r : ℝ) (h : x ≠ y) :
    Atom.P x K * move K r x y * Atom.P x K = 0 := by
  simp only [move,Finset.mul_sum,Finset.sum_mul]
  apply sum_eq_zero
  intro q _
  rw [← Matrix.mul_assoc,((off_P h.symm).make r q).eq,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc (Atom.P x K)]
  have hh : Atom.P x K * (createW K r x q)ᵀ * Atom.P x K = 0 :=
    no_single x K r q true
  rw [hh,mul_zero]

theorem half_off (x y : I) (K : ℕ) (r : ℝ) (h : x ≠ y) :
    Atom.P x K * bond K r x y * Atom.P x K = 0 := by
  have hh := congrArg Matrix.transpose (one_leg x y K r h)
  rw [transpose_mul,transpose_mul,(Atom.P_proj ..).symm.eq,move_T,transpose_zero,
    ← Matrix.mul_assoc] at hh
  rw [bond,mul_add,add_mul,one_leg _ _ _ _ h,hh,add_zero]

theorem inc_off (g : ℝ) (i : I) :
    Atom.P i K * G.incident g i * Atom.P i K = 0 := by
  rw [incident,Matrix.mul_smul,Matrix.smul_mul,Finset.mul_sum,Finset.sum_mul]
  suffices hs : ∀ e ∈ G.starAt i, Atom.P i K * G.T e * Atom.P i K = 0 by
    rw [sum_eq_zero hs,smul_zero]
  intro e he
  rw [T,Net.T,Matrix.mul_smul,Matrix.smul_mul]
  rw [Net.in_star,Net.at_end] at he
  rcases he with rfl|rfl
  · rw [half_off _ _ _ _ (G.diff e),smul_zero]
  rw [bond_swap,half_off _ _ _ _ (G.diff e).symm,smul_zero]

end HHM.System
