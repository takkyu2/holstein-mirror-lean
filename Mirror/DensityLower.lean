module

public import Mirror.SumSignal
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A quantitative lower bound on the screened energy for long, fixed profiles along any local limit. -/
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

variable {P : ℕ} {w W v η L : ℝ} {M : Op n m u} {S : Finset (Point n)}

theorem small_tol (he : 0 < η) (W a : ℝ) {e : ℝ} (ho : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ tolerates η W e δ ∧ accurate a W δ := by
  obtain ⟨d,hd,ht⟩ := tolerance he W ho
  let J := 10^10 * moment a * (4*W)
  let δ := min d (0.001 / (|J|+1))
  have hp : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hp,ht δ hp.le (min_le_left ..),?_⟩
  have hh := (le_div_iff₀ (by positivity : 0 < |J|+1)).mp
    (show δ ≤ 0.001 / (|J|+1) from min_le_right ..)
  unfold accurate
  rw [← mul_assoc (10^10 * moment a)]
  change J*δ ≤ _
  linarith only [mul_le_mul_of_nonneg_right (le_abs_self J) hp.le,hp,hh]

theorem density_lower (h : Limit q F C) (S : Finset (Point n)) (W L : ℝ)
    (hs : Sampled q.ω q.r P w) (ha : 131072 ≤ a) (he : 0 < η)
    (hu : 1 ≤ a*η) {e : ℝ} (ho : 0 < e) :
    ∀ᶠ u in F, ∀ f : Grid n u.d → ℝ, Profile m S W L a f →
      ∀ p : ℝ, 0 < p → Test.Priced (q.H u) u.β (mix (source q u P w) f) p →
        10^(-7:ℤ) * squareSum f ^ 2 ≤ p * (work q u f η + e) := by
  obtain ⟨δ,hd,ht,hc⟩ := small_tol he W a ho
  filter_upwards [h.fits,reserve h S a hd] with u hf hr
  obtain ⟨M,hM,hq,hy⟩ := hr
  intro f hp p hp' hB
  have hs' := signal_sum hf hs ha hM hq hy hc hp
  have h0 : 0 ≤ squareSum f := sum_nonneg fun _ _ => sq_nonneg _
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 0.002 * squareSum f)
    (by simpa only [neg_mul,neg_neg] using neg_le_neg hs' :
      0.002 * squareSum f ≤ -q.μ u (lie (driver q u a f M) (mix (source q u P w) f))) 2
  rw [neg_sq] at hh
  have hb : 0 ≤ u.β := by linarith only [hf.late]
  have hi := anchor_screened (q.symm u) hb he ht hM (hq.density hd.le hp.mass)
  have hw := (hh.trans (gaussian_schwarz (q.symm u) hB hp' ha he hu
    (density m u.k f * M))).trans (mul_le_mul_of_nonneg_left hi (by positivity))
  rw [work]
  norm_num
  linarith only [hw,sq_nonneg (squareSum f)]

end HHM.RT
