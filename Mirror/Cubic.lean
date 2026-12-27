module

public import Mirror.Variance
public import Mirror.Many
import Mathlib.Tactic.Positivity

/-! Cubic finite-box order criterion. Only spatial averages of the
local moments enter. No common value for local expectations is assumed. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice Plaquette.Lattice.Time
open Plaquette.Crystal Plaquette.Crystal.Flow
namespace HHM.Test
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
variable {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Nonempty X]
    {N : ℕ} {β s : ℝ}

theorem average_support {H : Sq I} {A : X → Sq I} (h : H.IsSymm) (hb : 0 < β)
    (ha : ∀ x, (A x)ᵀ = A x) (hn : 0 < N) (a : ℝ)
    (hc : ∀ x, Lag.average H β span N (A x-avg A) (A x-avg A) ≤ s) :
    (2*a-a^2)*(moment (state H β) A - state H β (avg A * avg A)) -
      (a^2*N*span/4)*debit (state H β) H A ≤ s := by
  have he := avg_le fun x => (Lag.support h hb.le span_pos.le hn
    (show (A x-avg A)ᵀ = A x-avg A by rw [transpose_sub,ha,avg_tr ha]) a).trans (hc x)
  rw [avg_sub,avg_mul,avg_mul,← moment,← debit,var_moment,var_debit] at he
  refine le_trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_self _ (positive_double h hb (avg_tr ha))) ?_)) he
  have := span_pos; positivity

variable {d m K P : ℕ} {ω r t γ ξ δ : ℝ}
    {A : Cube d → Sq (States (Site 3 d m) K)}

def gMin (m : ℕ) : ℝ := if m = 3 then 0.108 else 0.09

theorem arithmetic {J G M D : ℝ} (hm : 3 ≤ m) (hn : 0 < N) (hj : 0 < J)
    (hl : 99 ≤ J*(N*span)) (hu : J*(N*span) ≤ 100)
    (hg : gMin m ≤ G) (hd : D ≤ 16.5 * G * J)
    (h : (2*0.0024-0.0024^2)*(G-M) - (0.0024^2*N*span/4)*D ≤
      (0.251 * 0.2825) / (m * J * (N*span)) + 4 * 10^(-12:ℤ)) :
    0.004 ≤ M := by
  have hs := span_pos
  have hg' : 0 ≤ G := le_trans (by unfold gMin; split <;> norm_num) hg
  have hm' : 0 < m := by omega
  have hd' := mul_le_mul_of_nonneg_left hd
    (show (0:ℝ) ≤ 0.0024^2*N*span/4 by positivity)
  have hh := mul_le_mul_of_nonneg_left hu hg'
  have hc := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) m)
  rw [← mul_assoc] at hc
  norm_num at h
  unfold gMin at hg
  split at hg
  · next he =>
    have hr : (0.251 * 0.2825) / (m * J * (N*span)) ≤ 0.000239 := by
      rw [div_le_iff₀ (by positivity)]
      have h3 : (m:ℝ)=3 := by exact_mod_cast he
      linarith only [hc,h3]
    norm_num at hr
    linarith only [h,hg,hd',hh,hr]
  next he =>
    have hr : (0.251 * 0.2825) / (m * J * (N*span)) ≤ 0.000180 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hc,show (4:ℝ) ≤ m by exact_mod_cast (show 4 ≤ m by omega)]
    norm_num at hr
    linarith only [h,hg,hd',hh,hr]

theorem cubic_estimate (sh : Shape 3 d m γ ξ) (hd : 2 ≤ d) (he : Even d)
    (hx : 0 ≤ ξ) (hw : 1 ≤ ω) (hr : r^2*ω = 1) (ht : 0 < t) (ht' : t ≤ 10^(-50:ℤ))
    (hk : Atom.Accurate K ω r) (ha : Adjusted K site A) (hn : 0 < N)
    (hl : 99 ≤ rate ω r t * (N*span)) (hb : N*span ≤ β) (hs : Sampled ω r P δ)
    (x : Cube d) :
    Lag.average (ham 3 d m K ω r t γ ξ) β span N (A x-avg A) (A x-avg A) ≤
      (0.251 * 0.2825) / (m * rate ω r t * (N*span)) + 4 * 10^(-12:ℤ) := by
  have hm : |t| ≤ 10^(-50:ℤ) := by rwa [abs_of_pos ht]
  have hl' := enough hw hm hl
  have hh := weighted (sh.ready hw hr hk hm) hs ha (hermitian ..) hb hl' (centered x)
  rw [mix_centered] at hh
  have hy := centered_IR (γ:=γ) K hd he sh.pos ht hx hn hs hb
    (transfer_pos (by linarith) _) x
  have hv := (abs_le.mp (hh.trans (mul_le_mul_of_nonneg_right
    (show (∑ y, |centered x y|)^2 ≤ 4 from
      (pow_le_pow_left₀ (by positivity) (centered_mass x) 2).trans (by norm_num)) (by norm_num)))).1
  unfold Q experiment at hy
  unfold rate
  have hh' {a b c d : ℝ} (u : a ≤ b) (v : -c ≤ a-d) : d ≤ b+c := by linarith
  exact hh' hy hv

theorem cubic_criterion (sh : Shape 3 d m γ ξ) (hd : 2 ≤ d) (he : Even d) (hm : 3 ≤ m)
    (hx : 0 ≤ ξ) (hw : 1 ≤ ω) (hr : r^2*ω = 1) (ht : 0 < t) (ht' : t ≤ 10^(-50:ℤ))
    (hk : Atom.Accurate K ω r) (ha : Adjusted K site A) (hc : 1/20 ≤ transfer ω r)
    (hb : 100 ≤ β * rate ω r t) :
    let H := ham 3 d m K ω r t γ ξ
    let μ := state H β
    gMin m ≤ moment μ A → debit μ H A ≤ 16.5 * moment μ A * rate ω r t →
      0.004 ≤ μ (avg A * avg A) := by
  intro H μ hg hd'
  have hh : 0 < rate ω r t := mul_pos (by linarith : 0 < transfer ω r) (by positivity)
  have he' : rate ω r t * span ≤ 1 :=
    (mul_le_mul_of_nonneg_right (rate_max hw r (by rwa [abs_of_pos ht])) span_pos.le).trans
      (by norm_num [span])
  obtain ⟨N,hn,hN,hl,hu⟩ := blocks_exist hh he' hb
  obtain ⟨P,δ,hs⟩ := mesh_exists (by linarith) hr hc
  have hp : 0 < β := (mul_pos (by positivity : 0 < (N:ℝ)) span_pos).trans_le hN
  exact arithmetic hm hn hh hl hu hg hd' (average_support (hermitian ..) hp ha.sym hn 0.0024
    (cubic_estimate sh hd he hx hw hr ht ht' hk ha hn hl hN hs))

end HHM.Test
