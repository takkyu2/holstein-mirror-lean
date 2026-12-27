module

public import Mirror.Windows
public import Plaquette.EnergyFlow
import Mathlib.Tactic.FieldSimp

/-! A bound on all but the uniform mode of the cubic box. It uses
an explicit nearest-neighbour current, with no continuum limit. -/
@[expose] public section
noncomputable section
open Finset Plaquette.Crystal Plaquette.Crystal.Flow
namespace HHM
namespace Test
variable {d m N P : ℕ} {ω r t γ ξ β δ J : ℝ}

def centered (x y : Cube d) := atomAt x y - (total d)⁻¹

theorem centered_sum (x : Cube d) : ∑ y, centered x y = 0 := by
  have h := total_pos d
  simp only [centered,atomAt,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,
    sum_const,card_univ,nsmul_eq_mul]
  exact sub_eq_zero.mpr (mul_inv_cancel₀ h.ne').symm

theorem green (hd : 2 ≤ d) (x : Cube d) :
    ∃ f, lap f = centered x ∧ ∑ y, f y = 0 ∧ dir f f ≤ 0.2825 := by
  obtain ⟨f,he,hf⟩ := poisson (centered_sum x)
  refine ⟨f,he,hf,?_⟩
  have ha : dir f f = f x := by
    rw [← lap_apply,he]
    simp only [centered,atomAt,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,
      sum_ite_eq,mem_univ,ite_true,← Finset.mul_sum,hf,mul_zero,sub_zero]
  have hb := price_potential x hd f (-1)
  rw [expectation,hf,zero_div] at hb
  linarith

theorem centered_mass (x : Cube d) : ∑ y, |centered x y| ≤ 2 := by
  refine le_trans (sum_le_sum (fun y (_ : y ∈ univ) => abs_sub (atomAt x y) (total d)⁻¹)) ?_
  have hh : (∑ y, |atomAt x y|) = 1 := by simp [atomAt,apply_ite abs]
  rw [sum_add_distrib,hh,sum_const,card_univ,nsmul_eq_mul,abs_of_pos (inv_pos.mpr (total_pos d))]
  change 1 + total d * (total d)⁻¹ ≤ 2
  rw [mul_inv_cancel₀ (total_pos _).ne']
  norm_num

theorem blocks_exist (hj : 0 < J) (hs : J*span ≤ 1) (hb : 100 ≤ β*J) :
    ∃ N : ℕ, 0 < N ∧ N*span ≤ β ∧ 99 ≤ J*(N*span) ∧ J*(N*span) ≤ 100 := by
  let N := ⌊100/(J*span)⌋₊
  have h := span_pos
  have ha : (N:ℝ) * (J*span) ≤ 100 :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have ht : 100 < ((N:ℝ)+1)*(J*span) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  refine ⟨N,?_,?_,?_,?_⟩
  · by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero] at ht
    linarith
  · apply le_of_mul_le_mul_right _ hj
    linarith
  · linarith
  · linarith

theorem centered_IR (K : ℕ) (hd : 2 ≤ d) (he : Even d) (hm : 0 < m)
    (ht : 0 < t) (hx : 0 ≤ ξ) (hN : 0 < N) (hs : Sampled ω r P δ)
    (hb : N*span ≤ β) (hc : 0 < transfer ω r) (x : Cube d) :
    Q 3 d m K N P ω r t γ ξ β δ (centered x) ≤
    (0.251 * 0.2825) / (m * (transfer ω r * t^2) * (N*span)) := by
  obtain ⟨f,hf,_,hg⟩ := green hd x
  have hr := span_pos
  rw [← hf,mul_div_right_comm]
  exact (H12 _ _ _ he hm ht hx hN hs hb hc f).trans (mul_le_mul_of_nonneg_left hg (by positivity))

end Test
end HHM
