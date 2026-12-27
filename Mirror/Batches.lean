module

public import Mirror.Wrap
public import Mirror.Near

/-! A single estimate for the effective observable in one window
suffices for the entire response, at all volumes. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice Plaquette.Lattice.Time
open scoped Matrix.Norms.L2Operator
namespace HHM.Test
open Word
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
variable {I X : Type} [Fintype I] [DecidableEq I] {m K : ℕ}

def bunch (P : ℕ) (ω δ r : ℝ) (H : Sq (States I K)) (β : ℝ) (σ : X → Fin m → I)
    (x : X) {N : ℕ} (i : Fin N) :=
  ∑ a : Ink P, ink m ω r δ a • wrap H (span/2) (parcel H β δ r σ x i a)

variable {N P : ℕ} {ω β δ r : ℝ} {H : Sq (States I K)} {σ : X → Fin m → I}
    {x y : X} {i j : Fin N} {A B : Sq (States I K)} {ε : ℝ}

theorem split_piece (hs : Sampled ω r P δ) (h : i < j) (b : Bool) :
    piece m N P ω r δ H β σ (crossed b x y) (crossed b y x) (crossed b i j) (crossed b j i) =
    holding H β (Lag.delay span i j) (bunch P ω δ r H β σ x i) (bunch P ω δ r H β σ y j) := by
  have he : holding H β (Lag.delay span i j) (bunch P ω δ r H β σ x i)
        (bunch P ω δ r H β σ y j) =
      ∑ a : Ink P, ∑ c : Ink P, ink m ω r δ a * ink m ω r δ c *
        entry H (train N P) β δ r σ (crossed b (stamp x i a) (stamp y j c))
          (crossed b (stamp y j c) (stamp x i a)) := by
    simp only [place_rows H β δ r σ x y i j h hs.covers,← hold]
    simp only [bunch,holding,Finset.sum_mul,Finset.mul_sum,trace_sum,Finset.sum_div]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
    simp only [Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]
    ring
  rw [he]
  cases b
  · rfl
  simp only [crossed,ite_true,piece]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by rw [mul_comm (ink m ω r δ c)]

theorem separate (hb : N*span ≤ β) (h : apart i j) :
    2*span ≤ Lag.delay span i j ∧ Lag.delay span i j + 2*span ≤ β := by
  refine ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast h.1) span_pos.le,le_trans ?_ hb⟩
  rw [Lag.delay,← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.2) span_pos.le

theorem far_error (hH : H.IsSymm) (hs : Sampled ω r P δ) (hb : N*span ≤ β)
    (ha : ‖A‖ ≤ 1) (hc : ‖B‖ ≤ 1) (sa : Aᵀ = A) (sc : Bᵀ = B) (h : apart i j)
    (hx : Estimate H (2*span) ε (bunch P ω δ r H β σ x i-wrap H span A))
    (hy : Estimate H (2*span) ε (bunch P ω δ r H β σ y j-wrap H span B)) :
    |piece m N P ω r δ H β σ x y i j - Time.pair H β (Lag.delay span i j) A B| ≤ ε*(2+ε) := by
  obtain ⟨ht,hu⟩ := separate hb h
  rcases lt_trichotomy i j with hij|hij|hij
  · have he := split_piece (H:=H) (σ:=σ) (x:=x) (y:=y) (β:=β) hs hij false
    simp only [crossed,Bool.false_eq_true,ite_false] at he
    rw [he]
    exact hold_error hH ht hu hx hy ha hc
  · subst j
    simp [apart,gapBins] at h
  have he := split_piece (H:=H) (σ:=σ) (x:=y) (y:=x) (β:=β) hs hij true
  simp only [crossed,ite_true,Lag.delay,gap_flip j.val] at he
  rw [Lag.delay]
  rw [he,← pair_flip hH sa sc]
  exact hold_error hH ht hu hy hx hc ha

theorem batch_error (hH : H.IsSymm) (hs : Sampled ω r P δ) (hb : N*span ≤ β)
    (hm : 0 < m) (hn : 0 < N) (he : 0 ≤ ε)
    (ha : ‖A‖ ≤ 1) (hc : ‖B‖ ≤ 1) (sa : Aᵀ = A) (sc : Bᵀ = B)
    (hx : ∀ i : Fin N, Estimate H (2*span) ε (bunch P ω δ r H β σ x i-wrap H span A))
    (hy : ∀ j : Fin N, Estimate H (2*span) ε (bunch P ω δ r H β σ y j-wrap H span B)) :
    |blocks m N P ω r δ H β σ x y - Lag.average H β span N A B| ≤
      ε*(2+ε)+5*(contactFee m+1)/N := by
  refine average_cap hn (by positivity) (by unfold contactFee; positivity) ?_
    (fun i j h => far_error hH hs hb ha hc sa sc h (hx i) (hy j))
  intro i j
  have hp := span_pos
  have ht : 0 ≤ Lag.delay span i j := by unfold Lag.delay; positivity
  have hu : Lag.delay span i j ≤ β := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hp.le) hb
    exact_mod_cast (by unfold gapBins; omega : gapBins i.val j.val ≤ N)
  have hc' := part_cost H hH ht hu ha hc
  rw [one_mul] at hc'
  exact (abs_sub ..).trans (add_le_add (piece_bound hm hs H hH β hb σ x y i j) hc')

end HHM.Test
