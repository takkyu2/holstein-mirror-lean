module

public import Mirror.Factor
public import Mirror.Dynamic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Partition function of the unperturbed system at arbitrary
cutoff. Each site contributes exactly its local partition function. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

open Time

theorem dimension (I : Type) [Fintype I] [DecidableEq I] (K : ℕ) :
    (Fintype.card (States I K) : ℝ) = (dim K)^(Fintype.card I) := by
  simp only [States,Fock,Spin,Baths,Ph,Fintype.card_prod,Fintype.card_finset,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,
    Nat.cast_one,dim,mul_pow]
  rw [mul_comm (Fintype.card I),pow_mul]
  norm_num

theorem free_partial (ω t : ℝ) (s : Finset I) :
    partition (∑ i ∈ s, siteHam K ω i) t =
      part K ω t ^ s.card * dim K ^ (Fintype.card I) / dim K ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,partition,heat,smul_zero,NormedSpace.exp_zero,trace_one,dimension,
      card_empty,pow_zero,pow_zero,one_mul,div_one]
  | @insert i s hi ih =>
    have hh : Skip i (∑ j ∈ s, siteHam K ω j) :=
      Skip.many _ _ (fun j hj => off_site (x:=i) (y:=j) (fun he => hi (he.symm ▸ hj)) _)
    have he := free_trace hh ω t 1
    rw [one_smul,mul_one,ih] at he
    rw [card_insert_of_notMem hi,sum_insert hi,add_comm (siteHam K ω i),he,pow_succ,pow_succ]
    field_simp [(dim_pos K).ne']

theorem free_exact (t : ℝ) : partition G.initial t =
    part K G.ω t ^ (Fintype.card I) := by
  rw [initial,free_partial,card_univ,mul_div_cancel_right₀ _ (pow_ne_zero _ (dim_pos K).ne')]

theorem ref_trace (hw : 1 ≤ G.ω) :
    partition G.initial 512 ≤ Real.exp (Fintype.card I) := by
  rw [G.free_exact,← mul_one (Fintype.card I : ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 2).trans (part_lower ..))
    (part_upper K hw (by norm_num)) _

end HHM.System
