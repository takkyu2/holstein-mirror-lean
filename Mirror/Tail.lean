module

public import Mirror.Levels
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! Early-time suppression of local excitations. The geometric sum
counts oscillator levels, not the rank of the cutoff. -/
@[expose] public section
noncomputable section
open Matrix Finset Real Plaquette Plaquette.Tensor Plaquette.Lattice Plaquette.Lattice.Time
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}

def hot (i : Fin 4) (n : Ph K) := ¬((i = 0 ∨ i = 3) ∧ n = 0)
instance (i : Fin 4) (n : Ph K) : Decidable (hot i n) := by unfold hot; infer_instance

def leak (ω t : ℝ) (i : Fin 4) (n : Ph K) :=
  if hot i n then exp (-t * energy ω i n) else 0

theorem hot_cost {ω : ℝ} (hw : 1 ≤ ω) {i : Fin 4} {n : Ph K} (h : hot i n) :
    (1+(n.val:ℝ))/2 ≤ energy ω i n := by
  have ha := le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) n.val) hw
  rw [energy,fee]
  split
  · next hi =>
    have hn : (1:ℝ) ≤ n.val := by
      have hh : n ≠ 0 := fun he => h ⟨hi,he⟩
      have hh' : n.val ≠ 0 := fun e => hh (Fin.ext e)
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hh'
    linarith
  linarith [Nat.cast_nonneg (α:=ℝ) n.val]

theorem geom_half (N : ℕ) : ∑ j : Fin N, ((1:ℝ)/2)^j.val ≤ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,Fin.val_succ,pow_succ,← Finset.sum_mul]
    linarith

theorem half_decay : exp (-1) ≤ 1/2 := by
  rw [exp_neg,inv_eq_one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  linarith only [add_one_le_exp 1]

theorem cut_decay {t : ℝ} (ht : 512 ≤ t) : exp (-(t/2)) ≤ 10^(-60:ℤ) := by
  calc
    _ ≤ exp (256 * (-1)) := exp_le_exp.mpr (by linarith)
    _ = exp (-1) ^ (256:ℕ) := by simpa using exp_nat_mul (-1) 256
    _ ≤ (1/2)^256 := pow_le_pow_left₀ (exp_pos _).le half_decay _
    _ ≤ _ := by norm_num

theorem leak_pos (ω t : ℝ) (i : Fin 4) (n : Ph K) : 0 ≤ leak ω t i n := by
  unfold leak; split <;> positivity

theorem leak_one {ω t : ℝ} (hw : 1 ≤ ω) (ht : 512 ≤ t) (i : Fin 4) (n : Ph K) :
    leak ω t i n ≤ 10^(-60:ℤ)*(1/2)^n.val := by
  unfold leak; split
  · next h =>
    have hq : exp (-(t/2)) ≤ 1/2 :=
      (exp_le_exp.mpr (by linarith : -(t/2) ≤ -1)).trans half_decay
    refine le_trans (b:=exp (-(t/2)) * exp (-(t/2)) ^ n.val) ?_
      (mul_le_mul (cut_decay ht) (pow_le_pow_left₀ (exp_pos _).le hq _) (by positivity)
        (by positivity))
    rw [← exp_nat_mul,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (hot_cost hw h) (by linarith : 0 ≤ t)]
  positivity

theorem leak_sum {ω t : ℝ} (hw : 1 ≤ ω) (ht : 512 ≤ t) (K : ℕ) :
    ∑ i, ∑ n : Ph K, leak ω t i n ≤ 8 * 10^(-60:ℤ) := by
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun n _ => leak_one hw ht i n) ?_
  simp only [← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [geom_half (K+1)]

theorem high_eq (x : I) (K : ℕ) :
    1 - P x K = ∑ i, ∑ n : Ph K, if hot i n then u x i i n n else 0 := by
  rw [← u_sum x K,sub_eq_iff_eq_add]
  have he (i : Fin 4) :
      (∑ n : Ph K, u x i i n n) =
        (∑ n : Ph K, if hot i n then u x i i n n else 0) +
        (if i=0 ∨ i=3 then u x i i (0:Ph K) 0 else 0) := by
    have ha : (∑ n : Ph K, if ¬hot i n then u x i i n n else 0) =
        (if i=0 ∨ i=3 then u x i i (0:Ph K) 0 else 0) := by
      rw [sum_eq_single_of_mem 0 (mem_univ _)]
      · simp only [hot,not_not,and_true]
      intro n _ hn
      simp [hot,hn]
    rw [← ha,← sum_add_distrib]
    exact sum_congr rfl fun n _ => by by_cases h : hot i n <;> simp [h]
  simp only [he,sum_add_distrib]
  congr 1
  norm_num [Fin.sum_univ_succ,P]

theorem hot_heat (x : I) (K : ℕ) (ω t : ℝ) :
    heat (siteHam K ω x) t * (1-P x K) =
      ∑ i, ∑ n : Ph K, leak ω t i n • u x i i n n := by
  rw [high_eq]
  simp only [Finset.mul_sum,leak]
  exact sum_congr rfl fun i _ => sum_congr rfl fun n _ => by
    split <;> simp [heat_unit]

end HHM.Atom
