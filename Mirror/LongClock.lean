module

public import Mirror.LongTime
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Clock and spatial scales for the positive-temperature winding test. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Crystal.Layer
open Plaquette.Lattice.Time
namespace HHM.Slab
set_option synthInstance.maxSize 8192
variable {n d m K N P : ℕ} {ω r t γ ξ β δ : ℝ}

open Flow (length length_pos)
open Cells Test
variable {J u b L : ℝ}

structure Clock (N : ℕ) (β J : ℝ) : Prop where
  pos : 0 < N
  fit : N*span ≤ β
  large : 99 ≤ J*(N*span)
  fraction : β ≤ 2*(N*span)

theorem clock_exists (hp : 0 < J) (hc : J * span ≤ 1) (hb : 100 ≤ β * J) :
    ∃ N, Clock N β J := by
  have hr := span_pos
  have hpos : 0 < β := pos_of_mul_pos_left (by linarith : 0 < β*J) hp.le
  let N := ⌊β/span⌋₊
  have h : β < ((N:ℝ)+1)*span := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
  have ht := mul_lt_mul_of_pos_left h hp
  refine ⟨N,?_,(le_div_iff₀ hr).mp (Nat.floor_le (by positivity)),?_,?_⟩
  · by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero] at ht
    linarith only [ht,hc,hb]
  · linarith only [ht,hc,hb]
  apply le_of_mul_le_mul_left _ hp
  linarith only [ht,hc,hb]

def scale (m : ℕ) (β J : ℝ) := m*(β*J)
def level (m d : ℕ) (β J : ℝ) := Real.sqrt (1/(scale m β J * length d))

structure Size (L b u : ℝ) : Prop where
  long : 1 ≤ L
  large : 1 ≤ b
  room : b ≤ L
  pos : 0 < u
  tiny : u ≤ 10^(-12:ℤ)
  sq : u^2 = 1/(b*L)

theorem space (sh : Shape 3 d m γ ξ)
    (w : Window K ω r t β (transfer ω r) (ratio ω r)) (hl : β ≤ length d) :
    Size (length d) (scale m β (rate ω r t)) (level m d β (rate ω r t)) := by
  have ht : |t| ≤ 10^(-50:ℤ) := by rw [abs_of_pos w.hg]; exact w.hi
  have he := mul_le_mul_of_nonneg_left (rate_max w.hw r ht) w.pos.le
  have hw : 100 ≤ β * rate ω r t := w.low
  norm_num at he
  have hL : (10:ℝ)^24 ≤ length d := by linarith only [hw,he,hl]
  have hm : 1 ≤ scale m β (rate ω r t) := by
    have hu := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) m)
    unfold scale
    linarith only [hu,show (1:ℝ) ≤ m by exact_mod_cast sh.pos]
  have hh := length_pos d
  have hp : 0 < scale m β (rate ω r t) := by linarith
  refine ⟨by linarith only [hL],hm,?_,?_,?_,?_⟩
  · unfold scale
    have hu := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) m)
    have hc := mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ 32 by exact_mod_cast sh.cap) w.pos.le
    linarith only [hu,hc,w.pos,hl]
  · unfold level; positivity
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num,?_⟩
    rw [div_le_iff₀ (by positivity)]
    norm_num
    linarith only [hL,le_mul_of_one_le_left hh.le hm]
  exact Real.sq_sqrt (by positivity)

theorem Size.area (h : Size L b u) : 1/L^2 ≤ u^2 := by
  have hl : 0 < L := by linarith only [h.long]
  have hb : 0 < b := by linarith only [h.large]
  rw [h.sq,pow_two L]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right h.room hl.le)

theorem Size.price (h : Size L b u) {c : ℝ} (hc : c ≤ 1/b) : c / L ≤ u^2 := by
  rw [h.sq,← div_div]
  exact div_le_div_of_nonneg_right hc (by linarith only [h.long])

theorem Clock.unit (h : Clock N β J) (hm : 0 < m) (hj : 0 < J) :
    0.251 / (m*J*(N*span)) ≤ 1/scale m β J := by
  have hh := h.pos
  have hs := span_pos
  have hp : 0 < β := lt_of_lt_of_le (by positivity) h.fit
  rw [scale,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h.fraction
    (show 0 ≤ (m:ℝ)*J by positivity),show 0 < (m:ℝ)*J*(N*span) by positivity]

end HHM.Slab
