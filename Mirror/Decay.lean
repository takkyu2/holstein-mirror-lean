module

public import Mirror.Radii
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A summable envelope in the infinite lattice and the same row bound on every periodic quotient. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open Plaquette.Crystal HHM.Ground
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

theorem geo_shell (n : ℕ) {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    Summable fun z : Point n => r ^ rad z := by
  let f (i : ℕ) := 2^n/r * (((i+1:ℕ):ℝ)^n * r^(i+1))
  have hs : Summable f :=
    ((summable_pow_mul_geometric_of_norm_lt_one n (show ‖r‖ < 1 by
      rwa [Real.norm_eq_abs,abs_of_pos hr])).comp_injective Nat.succ_injective).mul_left _
  apply summable_of_sum_le (c:=∑' i, f i) (fun z => by change 0 ≤ r^rad z; positivity)
  intro s
  rw [← sum_fiberwise_of_maps_to (g:=rad) (t:=s.image rad) (s:=s)
    (fun i hi => mem_image_of_mem _ hi)]
  refine le_trans (sum_le_sum fun k _ => ?_) (hs.sum_le_tsum (s.image rad)
    (fun i _ => by unfold f; positivity))
  let t := s.filter (fun z => rad z = k)
  have hc : (t.card:ℝ) ≤ (2*((k+1:ℕ):ℝ))^n := by
    have ht : t ⊆ block n k := fun z h => (in_block z k).mpr (mem_filter.mp h).2.le
    have he := card_le_card ht
    rw [block_card] at he
    exact_mod_cast he.trans (Nat.pow_le_pow_left (by omega : 2*k+1 ≤ 2*(k+1)) n)
  calc
    _ = ∑ _z ∈ t, r^k := sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
    _ = (t.card:ℝ)*r^k := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hc (pow_nonneg hr.le k)).trans_eq (by
      unfold f; rw [mul_pow,pow_succ]; field_simp)

def tailWeight (b : ℝ) (z : Point n) := Real.exp (-b * rad z)
def area (n : ℕ) := ∑' z : Point n, (1/2:ℝ)^rad z

theorem exp_shell {b : ℝ} (hb : 0 < b) (n : ℕ) : Summable (tailWeight (n:=n) b) := by
  have hs := geo_shell n (Real.exp_pos (-b)) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb))
  unfold tailWeight
  simpa only [← Real.exp_nat_mul,mul_comm _ (-b)] using hs

theorem finite_row {X : Type} [Fintype X] (f : X → Grid n d) (hf : Function.Injective f) :
    (∑ x, (1/2:ℝ)^dist0 (f x)) ≤ area n := by
  have hi := rep_inj.comp hf
  rw [area]
  change (∑ x, (1/2:ℝ)^(rad ((rep ∘ f) x))) ≤ _
  rw [← sum_image (f:=fun z : Point n => (1/2:ℝ)^rad z) hi.injOn]
  exact (geo_shell n (by norm_num : (0:ℝ) < 1/2) (by norm_num)).sum_le_tsum _
    (fun _ _ => by positivity)

theorem area_nonneg (n : ℕ) : 0 ≤ area n := tsum_nonneg fun _ => by positivity

theorem slow_exp {a b : ℝ} (ha : a ≤ b) (R : ℕ) (u : ℝ)
    (hc : a ≤ b * (1/2)^R * Real.exp |u|) (hb : 0 ≤ b)
    (ξ : ℝ) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) :
    a ≤ b * Real.exp (-(ξ/2) * R) * Real.exp (ξ*|u|) := by
  rw [mul_assoc b,← Real.exp_add,show -(ξ/2) * R + ξ*|u| = ξ*(|u|-(R:ℝ)/2) by ring]
  rcases le_total 0 (|u|-(R:ℝ)/2) with h|h
  · exact ha.trans (le_mul_of_one_le_right hb (Real.one_le_exp (mul_nonneg hξ h)))
  rw [show (1/2:ℝ)^R = Real.exp ((R:ℝ) * (-Real.log 2)) by
    rw [Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num),one_div],
    mul_assoc b,← Real.exp_add] at hc
  apply hc.trans
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hb
  linarith only [mul_le_mul_of_nonpos_right hξ' h,
    mul_le_mul_of_nonneg_left (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
      (Nat.cast_nonneg (α:=ℝ) R)]

end HHM.RT
