module

public import Mirror.SiteSignal
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A lower signal for integer-valued profiles. Its gradient condition is independent of the volume and the phonon cutoff. -/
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

structure Profile (m : ℕ) (S : Finset (Point n)) (W L a : ℝ) (f : Grid n d → ℝ) : Prop where
  supp : ∀ x, f x ≠ 0 → ∃ z ∈ S, red d z = x
  mass : boxMass m f ≤ W
  size : ∀ x, |f x| ≤ L
  bounded : L ≤ W
  step : ∀ x, |f x| ≤ f x ^ 2
  flat : 10^10 * moment a * L * (variation f * (8*area n)) ≤ 0.001 * squareSum f

def accurate (a W δ : ℝ) := 10^10 * moment a * (4*W*δ) ≤ 0.001

theorem signal_arith {s v y e B : ℝ} (hd : 0 ≤ δ) (he : 0 ≤ e)
    (hs : |s-v*y| ≤ B * (e + 2*δ*(W+|v|)) + 10^(-12:ℤ) * |v|)
    (hb : 0 ≤ B) (hv : |v| ≤ L) (hl : L ≤ W) (h1 : |v| ≤ v^2)
    (hy : v ≠ 0 → y ≤ -0.005) (hc : B * (4*W*δ) ≤ 0.001) :
    v*s ≤ B*L*e - 0.003*v^2 := by
  by_cases hzero : v = 0
  · have hp := (abs_nonneg _).trans hv
    rw [hzero,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
    positivity
  have hq := mul_le_mul_of_nonneg_left (hy hzero) (sq_nonneg v)
  have ha : v*(s-v*y) ≤ |v| * (B * (e + 2*δ*(W+|v|)) + 10^(-12:ℤ) * |v|) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg v))
  have hδ : B*(2*δ*(W+|v|)) ≤ 0.001 :=
    le_trans (mul_le_mul_of_nonneg_left
      (by linarith only [mul_le_mul_of_nonneg_left (hv.trans hl) hd]) hb) hc
  have hu := mul_le_mul_of_nonneg_right hv (mul_nonneg hb he)
  norm_num at ha
  linarith only [hq,ha,mul_le_mul_of_nonneg_left hδ (abs_nonneg v),hu,h1,sq_abs v,sq_nonneg v]

theorem signal_sum (h : q.Fits u) (hs : Sampled q.ω q.r P w) (ha : 131072 ≤ a)
    (hM : Anchor (q.H u) M δ) (hq : quiet u M δ) (hy : facing q u S (smooth (q.symm u) a M) 0.01)
    (hc : accurate a W δ) {f : Grid n u.d → ℝ} (hf : Profile m S W L a f) :
    q.μ u (lie (driver q u a f M) (mix (source q u P w) f)) ≤ -0.002 * squareSum f := by
  simp only [mix,lie_last,lie_smul,map_sum,map_smul,smul_eq_mul]
  have ht (x : Grid n u.d) : f x * q.μ u (lie (driver q u a f M) (source q u P w x)) ≤
      10^10 * moment a * L * errAt f x - 0.003*(f x)^2 := by
    refine signal_arith hM.nonneg (err_pos f x) (site_signal h hs ha hM hq f hf.mass x)
      (mul_nonneg (by norm_num) (moment_nonneg a)) (hf.size x) hf.bounded (hf.step x) ?_ hc
    intro hx
    obtain ⟨z,hz,rfl⟩ := hf.supp x hx
    exact cell_coherent h hy hz
  have hp := (abs_nonneg _).trans (hf.size 0)
  refine (sum_le_sum (s:=univ) fun x _ => ht x).trans ?_
  rw [sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hh := (mul_le_mul_of_nonneg_left (err_total f)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 10^10) (moment_nonneg a)) hp)).trans hf.flat
  change _ - 0.003 * squareSum f ≤ _
  linarith only [hh]

end HHM.RT
