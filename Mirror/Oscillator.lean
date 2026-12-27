module

public import Mirror.Modes
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Full oscillator displacement transform in the number basis.
Arbitrary real displacements are treated uniformly, covering both r = 1/32 and r = 1. -/
@[expose] public section
noncomputable section
open Real Finset Filter Topology
namespace HHM

variable (r : ℝ)

theorem pol_next (j n : ℕ) :
    pol r j (n+1) = r * pol r j n + (j:ℝ) * pol r (j-1) n := by
  induction j generalizing n with
  | zero => simp [pol,pow_succ,mul_comm]
  | succ j ih =>
    have aux : (n:ℝ) * (pol r j n - r * pol r j (n-1)) =
        (j:ℝ) * (pol r j n + r * pol r (j-1) n) := by
      have h : (n:ℝ) * (pol r j n - r * pol r j (n-1)) =
          n * ((j:ℝ) * pol r (j-1) (n-1)) := by
        cases n with
        | zero => simp
        | succ n => rw [Nat.succ_sub_one, ih n]; ring
      rw [h]
      cases j with
      | zero => simp
      | succ j => rw [Nat.succ_sub_one,pol]; ring
    rw [pol,pol,ih n]
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    linarith only [aux]

theorem pol_swap (j n : ℕ) : pol r j n = pol (-r) n j := by
  induction j generalizing n with
  | zero =>
    induction n with
    | zero => simp [pol]
    | succ n ih =>
      rw [pol,pol,pow_succ,← ih,pol]; ring
  | succ j ih =>
    rw [pol,pol_next,ih n,ih (n-1)]
    ring

theorem pol_flip (j n : ℕ) :
    pol (-r) j n = (-1:ℝ)^(j+n) * pol r j n := by
  induction j generalizing n with
  | zero => simp only [pol,Nat.zero_add]; exact neg_pow r n
  | succ j ih =>
    rw [pol,pol,ih n,ih (n-1),Nat.succ_add,pow_succ]
    cases n with
    | zero => simp; ring
    | succ n =>
      simp only [Nat.succ_sub_one,Nat.add_succ,pow_succ]
      ring

theorem shift_swap (j n : ℕ) : shift r j n = shift (-r) n j := by
  rw [shift,shift,pol_swap,neg_sq,mul_comm (√(n.factorial:ℝ))]

theorem shift_flip (j n : ℕ) : shift (-r) j n = (-1:ℝ)^(j+n) * shift r j n := by
  rw [shift,shift,pol_flip,neg_sq]; ring

private def orth (j k : ℕ) : Prop :=
  HasSum (fun n => pol r j n * pol r k n / (n.factorial : ℝ))
    (if j = k then (j.factorial:ℝ) * exp (r^2) else 0)

private theorem orth_flip {j k : ℕ} (h : orth r j k) : orth r k j := by
  unfold orth at *
  by_cases h' : j = k
  · subst k; exact h
  · simpa only [h',Ne.symm h',↓reduceIte,mul_comm (pol r k _)] using h

private theorem orth_step {j k : ℕ} (a : orth r j k) (b : orth r j (k-1)) :
    orth r (j+1) k := by
  unfold orth at *
  have lift := (a.mul_left r).add (b.mul_left (k:ℝ))
  have aux : HasSum (fun n : ℕ => (n:ℝ) * pol r j (n-1) * pol r k n / (n.factorial:ℝ))
      (r * (if j = k then (j.factorial:ℝ) * exp (r^2) else 0) +
        (k:ℝ) * (if j = k-1 then (j.factorial:ℝ) * exp (r^2) else 0)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [sum_range_one,Nat.cast_zero,zero_mul,zero_div,sub_zero]
    convert lift using 1
    funext n
    rw [pol_next r k, Nat.factorial_succ, Nat.add_sub_cancel, Nat.cast_mul]
    have h : (↑(n+1):ℝ) ≠ 0 := by positivity
    field_simp
  convert aux.sub (a.mul_left r) using 1
  · funext n; rw [pol]; ring
  · cases k with
    | zero => simp
    | succ k =>
      by_cases eq : j = k
      · subst k; simp [Nat.factorial_succ]; ring
      · simp [eq]

theorem exp_series (x : ℝ) : HasSum (fun j : ℕ => x^j / (j.factorial : ℝ)) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _

private theorem orth_all (j k : ℕ) : orth r j k := by
  induction j generalizing k with
  | zero =>
    induction k with
    | zero =>
      simpa [orth,pol,← mul_pow,sq] using exp_series (r*r)
    | succ k ih => exact orth_flip r (orth_step r (orth_flip r ih) (orth_flip r ih))
  | succ j ih => exact orth_step r (ih _) (ih _)

theorem shift_orth (j k : ℕ) :
    HasSum (fun n => shift r j n * shift r k n) (if j = k then (1:ℝ) else 0) := by
  let c := exp (-(r^2)) / (√(j.factorial : ℝ) * √(k.factorial : ℝ))
  have h := orth_all r j k
  unfold orth at h
  convert h.mul_left c using 1
  · funext n
    have hfac : (0 : ℝ) < n.factorial := by positivity
    have e : exp (-(r^2)) = exp (-(r^2)/2) * exp (-(r^2)/2) := by rw [← exp_add]; ring_nf
    dsimp [shift,c]
    rw [e]
    field_simp
    rw [Real.sq_sqrt hfac.le]
    ring
  · by_cases h : j = k
    · subst k
      simp only [c,↓reduceIte,← sq,
        Real.sq_sqrt (by positivity : (0:ℝ) ≤ j.factorial), exp_neg]
      field_simp
    · simp [h]

theorem shift_column (j k : ℕ) :
    HasSum (fun n => shift r n j * shift r n k) (if j = k then (1:ℝ) else 0) := by
  simpa only [shift_swap r] using (shift_orth (-r) j k :
    HasSum (fun n => shift (-r) j n * shift (-r) k n) _)

theorem shift_lower (j n : ℕ) :
    √(↑(n+1):ℝ) * shift r j (n+1) =
    r * shift r j n + √(j:ℝ) * shift r (j-1) n := by
  have a : (0:ℝ) < ↑(n+1) := by positivity
  simp only [shift,pol_next r j n,Nat.factorial_succ n,Nat.cast_mul,Real.sqrt_mul a.le]
  cases j with
  | zero =>
    simp only [Nat.cast_zero,Real.sqrt_zero,zero_mul,add_zero]
    field_simp
  | succ j =>
    have b : (0:ℝ) < ↑(j.succ) := by positivity
    simp only [Nat.succ_sub_one,Nat.factorial_succ j,Nat.cast_mul,Real.sqrt_mul b.le]
    field_simp
    rw [Real.sq_sqrt b.le]
    ring

theorem square_sum (j : ℕ) : HasSum (fun n => shift r j n ^ 2) 1 := by
  simpa [sq] using shift_orth r j j

theorem bare_sum (j k : ℕ) : HasSum (fun n => shift (-r) j n * shift r k n) (undress r j k) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded
    ((square_sum (-r) j).summable.add (square_sum r k).summable) fun n => ?_
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith [sq_nonneg (shift (-r) j n - shift r k n),
    sq_nonneg (shift (-r) j n + shift r k n)]

theorem vacuum_product (s : ℝ) (n : ℕ) :
    shift r 0 n * shift s 0 n =
    exp (-(r^2+s^2)/2) * ((r*s)^n / (n.factorial:ℝ)) := by
  have p : (0:ℝ) < n.factorial := by positivity
  rw [show -(r^2+s^2)/2 = -(r^2)/2 + -(s^2)/2 by ring,Real.exp_add,mul_pow]
  simp only [shift,pol,Nat.factorial_zero,Nat.cast_one,Real.sqrt_one,one_mul]
  field_simp
  rw [sq_sqrt p.le]
  ring

theorem bare_vacuum : undress r 0 0 = exp (-2*r^2) := by
  unfold undress
  simp only [vacuum_product]
  rw [((exp_series (-r*r)).mul_left _).tsum_eq,← Real.exp_add]
  congr 1; ring

theorem shift_raise (j n : ℕ) :
    √(↑(j+1):ℝ) * shift r (j+1) n =
    -r * shift r j n + √(n:ℝ) * shift r j (n-1) := by
  simp only [shift_swap r,shift_lower]

theorem shifted_level (j n : ℕ) :
    ((n:ℝ)+r^2)*shift r j n - r *
      (√(↑(n+1):ℝ)*shift r j (n+1) + √(n:ℝ)*shift r j (n-1)) =
      (j:ℝ)*shift r j n := by
  have a : (n:ℝ)*shift r j n = √(n:ℝ) *
      (r*shift r j (n-1)+√(j:ℝ)*shift r (j-1) (n-1)) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one,← shift_lower,← mul_assoc,← sq,sq_sqrt (by positivity)]
  have b : (j:ℝ)*shift r j n = √(j:ℝ) *
      (-r*shift r (j-1) n+√(n:ℝ)*shift r (j-1) (n-1)) := by
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.succ_sub_one,← shift_raise,← mul_assoc,← sq,sq_sqrt (by positivity)]
  rw [shift_lower]
  linear_combination a - b

end HHM
