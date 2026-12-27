module

public import Mirror.Collar
public import Mirror.Smear
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Restoring the two polarities of the collared word. The estimates are in the norm of heat words relative to the original Hamiltonian. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y z : I}

open Plaquette.Local Plaquette.Lattice.Time Word
variable {ω r ρ δ ε : ℝ} {H D R : Sq (States I K)}

def Small (K : ℕ) (r ω ρ δ ε : ℝ) :=
  ∀ a c : ℝ, 0 ≤ a → a ≤ δ → 0 ≤ c → c ≤ δ →
    mass (bridge K ω r (ρ-a) (a+c) (ρ-c) - rim K ω r ρ) ≤ ε

def gapW (S : Sq (States I K)) (x : I) (r ρ a c : ℝ) (p q : Bool) :=
  fixed S (ρ-a) (a+c) (ρ-c) (leg K r x q p) (leg K r x (!q) p) -
    (polarity q * polarity p) • wrap S ρ (token K r x p)

theorem gapW_pos (x : I) (K : ℕ) (ω r ρ a c : ℝ) (q : Bool) :
    gapW (siteHam K ω x) x r ρ a c false q =
    polarity q • tile x 3 0 (bridge K ω r (ρ-a) (a+c) (ρ-c) - rim K ω r ρ) := by
  simp only [gapW,leg,token,Bool.false_eq_true,ite_false,concrete,target_heat,map_sub,
    smul_sub,rim,show polarity false = 1 by rfl,mul_one]

theorem gapW_neg (x : I) (K : ℕ) (ω r ρ a c : ℝ) (q : Bool) :
    gapW (siteHam K ω x) x r ρ a c true q =
    polarity (!q) • tile x 0 3 (bridge K ω r (ρ-c) (c+a) (ρ-a) - rim K ω r ρ)ᵀ := by
  have he := congrArg Matrix.transpose (gapW_pos x K ω r ρ c a (!q))
  rw [transpose_smul,tile_tr] at he
  rw [← he]
  have hp : polarity (!q) = polarity q * polarity true := by cases q <;> norm_num [polarity]
  simp only [gapW,fixed,wrap,token,leg,Bool.false_eq_true,ite_false,ite_true,Bool.not_not,
    hp,show polarity false = 1 by rfl,mul_one,transpose_sub,transpose_smul,transpose_mul,
    transpose_transpose,heat_tr,(site_symm x K ω).eq,add_comm c a,Matrix.mul_assoc]

theorem Detached.gap (h : Detached x ω (H-D) R) (hd : ‖D‖ ≤ allowance)
    (hp : 0 < ρ) (hp' : ρ ≤ span) (hm : Small K r ω ρ δ ε)
    (p q : Bool) {a c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ δ) (hc : 0 ≤ c) (hc' : c ≤ δ) :
    Estimate H (2*ρ) (ε*2) (gapW (H-D) x r ρ a c p q) := by
  have hf : ρ-a+(a+c)+(ρ-c) = 2*ρ := by ring
  have hh : gapW (H-D) x r ρ a c p q = heat R (2*ρ) * gapW (siteHam K ω x) x r ρ a c p q := by
    rw [gapW,gapW,h.legs,h.one_token,hf,Matrix.mul_sub,Matrix.mul_smul]
  have he := h.pay_mass hd (by positivity : 0 ≤ 2*ρ) (by linarith)
  rw [hh]
  cases p
  · rw [gapW_pos,Matrix.mul_smul]
    refine ((he _ _ _).smul _).mono ?_
    rw [sign_abs,one_mul]
    exact mul_le_mul_of_nonneg_right (hm a c ha ha' hc hc') (by norm_num)
  rw [gapW_neg,Matrix.mul_smul]
  refine ((he _ _ _).smul _).mono ?_
  rw [sign_abs,one_mul,mass_tr]
  exact mul_le_mul_of_nonneg_right (hm c a hc hc' ha ha') (by norm_num)

end HHM.Atom
