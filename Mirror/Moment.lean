module

public import Mirror.Boltzmann
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Symmetrized mode sums and the sharp discrete time-average inequality. -/
@[expose] public section
noncomputable section
open Finset Matrix Plaquette Plaquette.Tensor Plaquette.Lattice Plaquette.Lattice.Time
namespace HHM.Lag
variable {n : ℕ} {s β : ℝ} {I : Type} [Fintype I] [DecidableEq I]
    {H A : Sq I} (h : H.IsSymm)

def average (H : Sq I) (β s : ℝ) (n : ℕ) (A B : Sq I) :=
  mean n fun i j => Time.pair H β (delay s i j) A B

include h

theorem spin_sum (ha : Aᵀ = A) :
    average H β s n A A = (∑ i, ∑ j, ratioMean β s n (level h i) (level h j) *
      fourier h A i j ^ 2) / partition H β := by
  have hh (b : ℝ) : Time.pair H β b A A =
      (∑ i, ∑ j, coeff β b (level h i) (level h j) * fourier h A i j ^ 2) *
        (partition H β)⁻¹ := by
    rw [pair_modes h,div_eq_mul_inv]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [mode_sym h ha i j,coeff,sq,mul_assoc]
  simp only [average,hh,mean_times,mean_sum,ratioMean,div_eq_mul_inv]

theorem tangent_sum (ha : Aᵀ = A) (a : ℝ) :
    (2*a-a^2)*state H β (A*A) - (a^2*n*s/4)*state H β (double H A) =
    (∑ i, ∑ j, low β s n a (level h i) (level h j) * fourier h A i j ^ 2) /
      partition H β := by
  rw [state_modes h,state_modes h,← mul_div_assoc,← mul_div_assoc,← sub_div,fourier_mul]
  simp only [energy_mode h ha,Matrix.mul_apply,Finset.mul_sum,← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mode_sym h ha i j,low]; ring

variable [Nonempty I]
theorem support (hb : 0 ≤ β) (hs : 0 ≤ s) (hn : 0 < n) (ha : Aᵀ = A) (a : ℝ) :
    (2*a-a^2)*state H β (A*A) - (a^2*n*s/4)*state H β (double H A) ≤
    average H β s n A A := by
  rw [tangent_sum h ha,spin_sum h ha]
  apply div_le_div_of_nonneg_right _ (positive h β).le
  let F (q : ℝ → ℝ → ℝ) (i j : I) :=
    q (level h i) (level h j) * fourier h A i j ^ 2
  let U := F (low β s n a)
  let V := F (ratioMean β s n)
  have he (i j : I) : U i j + U j i ≤ V i j + V j i := by
    simp only [U,V,F,mode_sym h ha i j,← add_mul]
    exact mul_le_mul_of_nonneg_right (twin hb hn hs a _ _) (sq_nonneg _)
  have hh := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => he i j
  have sw (W : I → I → ℝ) : (∑ i, ∑ j, W j i) = ∑ i, ∑ j, W i j := sum_comm
  simp only [sum_add_distrib,sw U,sw V] at hh
  change (∑ i, ∑ j, U i j) ≤ ∑ i, ∑ j, V i j
  linarith only [hh]

theorem H15 (hb : 0 < β) (hs : 0 ≤ s) (hn : 0 < n) (ha : Aᵀ = A) :
    let G := state H β (A*A)
    let D := state H β (double H A)
    let C := average H β s n A A
    G^2 ≤ C * (G+n*s*D/4) := by
  let G := state H β (A*A)
  let D := state H β (double H A)
  let U := G+n*s*D/4
  have hg : 0 ≤ G := by unfold G; rw [← pair_zero]; exact time_lower h ha _ _
  have hd : 0 ≤ D := positive_double h hb ha
  have hu : G ≤ U := by unfold U; exact le_add_of_nonneg_right (by positivity)
  change G^2 ≤ average H β s n A A * U
  by_cases hz : U = 0
  · have : G = 0 := by linarith
    rw [this,hz,mul_zero]; norm_num
  have hp := support h hb.le hs hn ha (G/U)
  have he : G^2/U = (2*(G/U)-(G/U)^2)*G - ((G/U)^2*n*s/4)*D := by
    field_simp
    unfold U
    ring
  exact (div_le_iff₀ (lt_of_le_of_ne (hg.trans hu) (Ne.symm hz))).mp (he.le.trans hp)

end HHM.Lag
