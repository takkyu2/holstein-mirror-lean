module

public import Mirror.RemoteY
public import Mirror.ConvexPower
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A slow, approximately central contraction with the required correlation after the second filter. -/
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

open Atom Cells
variable {q : Params n m} {u : Box} {δ a b : ℝ}

variable {F : Filter Box} {C : Data n m}

theorem keep_facing (h : q.Fits u) (c : ℝ) {S : Finset (Point n)}
    {R : Type} [Fintype R] [Nonempty R] {p : R → Site n u.d m} (hp : Function.Injective p)
    (hN : penalty c * (1026 / Fintype.card R) ≤ 0.001^2)
    (hy : facing q u S (gather u.k p) 0.011) :
    facing q u S (smooth (q.symm u) c (gather u.k p)) 0.01 := by
  have ht : |q.t| ≤ 10^(-50:ℤ) := by rw [abs_of_pos q.ht]; exact q.hi
  have hh := gather_cost (crystal h.shape u.k q.r q.hw) ht u.β hp
  rw [crystal_ham] at hh
  have h' := (mul_le_mul_of_nonneg_left hh
    (show 0 ≤ penalty c by unfold penalty; positivity)).trans hN
  intro z hz i
  have hv := (blur_keep (q.symm u) (by linarith only [h.late] : 1 ≤ u.β) c (gather u.k p)
    (Y_norm (samplePoint u i z) u.k)).trans h'
  let Y := axisY (samplePoint u i z) u.k
  change (q.μ u (Y * _) - q.μ u (Y * _))^2 ≤ _ at hv
  have he := le_of_sq_le_sq hv (by norm_num)
  exact le_trans (sub_le_iff_le_add.mp he) (by
    unfold Y
    linarith only [hy z hz i])

theorem reserve (h : Limit q F C) (S : Finset (Point n)) (a : ℝ) (hd : 0 < δ) :
    ∀ᶠ u in F, ∃ M : Op n m u, Anchor (q.H u) M δ ∧ quiet u M δ ∧
      facing q u S (smooth (q.symm u) a M) 0.01 := by
  let b := 3/δ
  let c := Real.sqrt (a^2+b^2)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (max (moment b * (8 * area n) / δ) (penalty c * 1026 / 0.001^2))
  have hm : 0 < (Fintype.card (Fin (N+1)):ℝ) := by positivity
  have hN' := hN.le.trans (by simp : (N:ℝ) ≤ Fintype.card (Fin (N+1)))
  have hx : moment b * (8*area n / Fintype.card (Fin (N+1))) ≤ δ := by
    rw [← mul_div_assoc,div_le_iff₀ hm,mul_comm δ]
    exact (div_le_iff₀ hd).mp (le_trans (le_max_left ..) hN')
  have hw : penalty c * (1026 / Fintype.card (Fin (N+1))) ≤ 0.001^2 := by
    rw [← mul_div_assoc,div_le_iff₀ hm,mul_comm (0.001^2:ℝ)]
    exact (div_le_iff₀ (by norm_num)).mp (le_trans (le_max_right ..) hN')
  filter_upwards [h.fits,remote h S N] with u hu hr
  obtain ⟨p,hp,hy⟩ := hr
  have hi : Function.Injective p := fun _ _ he => hp (congrArg Prod.fst he)
  refine ⟨smooth (q.symm u) b (gather u.k p),?_,gather_quiet hu hp hb hx,?_⟩
  · refine ⟨smooth_sym _ _ (gather_skew ..),(smooth_norm _ hb _).trans (gather_norm ..),?_⟩
    refine (smooth_speed _ hb _).trans ?_
    rw [div_le_iff₀ hb,show δ*b = 3 by unfold b; field_simp]
    linarith only [gather_norm u.k p]
  rw [smooth_twice]
  exact keep_facing hu c hi hw hy

end HHM.RT
