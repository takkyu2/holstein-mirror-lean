module

public import Mirror.SlotTrace
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Nonnegative sampled Fourier coefficient of the cross-plane insertion, at each integer harmonic of the thermal circle. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped Kronecker
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] {u : Signed (I × I) J} {P Q : X → X → Sq J} {H : Sq J}

variable {β ν : ℝ}
def Harmonic (β ν : ℝ) := ∃ a : ℤ, ν*β = (a:ℝ)*(2*Real.pi)

theorem sampled_psd [Nonempty J] (h : H.IsSymm) (hp : Reflects u H) (hb : 0 < β)
    (A : Sq I) (n : ℕ) (w : Fin (n+1) → ℝ) :
    0 ≤ ∑ i, ∑ j, w i * w j * Time.pair H β ((j-i).val*pitch β n)
      (twin u A 1) (twin u 1 A) := by
  let B := twin u A 1
  let C := twin u 1 A
  let P (k : ℕ) (i j : Fin (n+1)) := layer H (pitch β n) B C k i.val j.val
  have he (k : ℕ) : Balanced u (P k) := by
    induction k with
    | zero =>
      simpa only [P,layer,sequence2,seen,not_lt_zero,ite_false,mul_one,ite_self,
        Nat.cast_zero,zero_mul,heat_zero] using! Balanced.base u (Fin (n+1))
    | succ k ih =>
      have hh (i j : ℕ) :
          atSlot B k i * atSlot C k j = twin u (atSlot A k i) (atSlot A k j) := by
        unfold atSlot B C
        split_ifs <;> simp only [twin_mul,mul_one,one_mul,twin_one]
      simp only [P,layer_step,hh]
      exact hp _ _ (ih.slots (fun i => atSlot A k i.val)) _ (pitch_pos hb n).le
  simp_rw [← layer_pair H (twin u A 1) (twin u 1 A) β n]
  simp only [← mul_div_assoc,← Finset.sum_div]
  exact div_nonneg ((he (n+1)).read w) (positive h β).le

theorem harmonic_shift (h : Harmonic β ν) {n : ℕ} (i j : Fin (n+1)) :
    Real.cos (ν*((j-i).val*pitch β n)) =
      Real.cos (ν*(i.val*pitch β n))*Real.cos (ν*(j.val*pitch β n)) +
      Real.sin (ν*(i.val*pitch β n))*Real.sin (ν*(j.val*pitch β n)) := by
  rw [mul_comm (Real.cos _) (Real.cos _),mul_comm (Real.sin _) (Real.sin _),← Real.cos_sub,← mul_sub]
  rcases le_or_gt i.val j.val with h'|h'
  · rw [diff_le h',sub_mul]
  obtain ⟨a,ha⟩ := h
  rw [diff_lt h',sub_mul,pitch_eq,mul_sub,ha,Real.cos_int_mul_two_pi_sub,sub_mul,
    ← neg_sub ((j.val:ℝ)*pitch β n),mul_neg,Real.cos_neg]

def clockSum (H : Sq J) (β ν : ℝ) (A B : Sq J) (n : ℕ) :=
  pitch β n * ∑ i : Fin (n+1), Real.cos (ν*(i.val*pitch β n)) *
     Time.pair H β (i.val*pitch β n) A B

theorem clock_pos [Nonempty J] (h : H.IsSymm) (hp : Reflects u H) (hb : 0 < β)
    (hv : Harmonic β ν) (A : Sq I) (n : ℕ) :
    0 ≤ clockSum H β ν (twin u A 1) (twin u 1 A) n := by
  let f (i : Fin (n+1)) := Real.cos (ν*(i.val*pitch β n)) *
    Time.pair H β (i.val*pitch β n) (twin u A 1) (twin u 1 A)
  have he (i : Fin (n+1)) : ∑ j, f (j-i) = ∑ j, f j := Equiv.sum_comp (Equiv.subRight i) f
  have hc : 0 ≤ ∑ i, ∑ j, f (j-i) := by
    have hh (i j : Fin (n+1)) := harmonic_shift hv i j
    simp only [f,hh,add_mul,sum_add_distrib]
    exact add_nonneg (sampled_psd h hp hb A n (fun i => Real.cos (ν*(i.val*pitch β n))))
      (sampled_psd h hp hb A n (fun i => Real.sin (ν*(i.val*pitch β n))))
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hc
  exact mul_nonneg (pitch_pos hb n).le (nonneg_of_mul_nonneg_right hc (by positivity))

end HHM.RT
