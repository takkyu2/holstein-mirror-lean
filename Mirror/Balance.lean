module

public import Mirror.Broad
public import Mirror.Budget2D
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The mixed-time bound with the two different spatial polynomials. The order N is fixed before the temperature is sent to zero. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Mirror Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open Filter Topology
namespace HHM.Test
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Time.Band Walk
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {H A B : Sq I}
    {m N d P K : ℕ} {β J ω r δ γ ξ t : ℝ}

theorem Priced.balanced (hp : Priced H β B (0.084/(m*J : ℝ))) (hH : H.IsSymm)
    (ha : Aᵀ = A) (hm : 0 < m) (hj : 0 < J) (hb : 0 ≤ β)
    (hβ : 10^14 * ((N:ℝ)+1)^2 ≤ β*J) (hh : ‖A‖ ≤ N+1) :
    0.4 * Time.pair H β 131072 B A ≤
      (0.01/J)*state H β (double H A) + (0.084/m+0.000001) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ht := hp.mix_mid hH ha hb hh
  have hu : Time.pair H β (β/2) B A ≤ 0.000001 := by
    apply le_of_sq_le_sq _ (by norm_num)
    have hb' : 0 < β*J := lt_of_lt_of_le (by positivity) hβ
    apply le_of_mul_le_mul_left _ hb'
    have hl := mul_le_mul_of_nonneg_left ht hj.le
    have h₁ : 0.084/(m*J) ≤ 0.084/J :=
      div_le_div_of_nonneg_left (by norm_num) hj (le_mul_of_one_le_left hj.le hm')
    have h₂ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2))
        (sq_nonneg ((N:ℝ)+1))) hj.le
    have h₃ : J*(2*(0.084/J)*((N:ℝ)+1)^2) = 0.168*((N:ℝ)+1)^2 := by field_simp; ring
    linarith only [hl,h₂,h₃,hβ,sq_nonneg ((N:ℝ)+1)]
  have he := mul_le_mul_of_nonneg_left (hp.quantum hH ha (0.1/J)) hj.le
  unfold fluctuating at he
  have hb'' (q : ℝ) :
      J * (4 * (0.1/J) * q) = 0.4*q := by field_simp; ring
  have hv (z : ℝ) :
      J * ((0.1/J)^2*z + 0.084/(m*J)) = (0.01/J)*z + 0.084/m := by field_simp; ring
  rw [hb'',hv] at he
  linarith only [he,hu]

theorem slow_mass (x : Board d) (N : ℕ) : (∑ y, |slow d N x y|) ≤ (N:ℝ)+1 := by
  have ha (i : ℕ) : cut (1/4) N i ≤ 1 := by
    induction i with
    | zero => simp [cut,cf_zero]
    | succ i ih => exact (cut_le (by norm_num) (by norm_num) _ _).trans ih
  simp only [slow,Walk.ker,Walk.pol,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine (sum_le_sum fun i _ => abs_sum_le_sum_abs (fun j => cut (1/4) N j * (Walk.P d ^ j) x i) _).trans ?_
  rw [sum_comm]
  simp only [abs_of_nonneg (mul_nonneg (cut_nn (by norm_num : (0:ℝ) ≤ 1/4) _ _) (walk_nn ..)),
    ← Finset.mul_sum,walk_sum,mul_one]
  exact (sum_le_sum (fun i _ => ha i)).trans_eq (by simp)

theorem mixed_fast (sh : Shape 2 d m γ ξ) (hs : Sampled ω r P δ) (he : Even d)
    (hw : 1 ≤ ω) (ht : 0 < t) (hi : t ≤ 10^(-50:ℤ))
    (hx : 0 ≤ ξ) (hb : 20000000 ≤ β)
    (hβ : 10^14 * ((N:ℝ)+1)^2 ≤ β * rate ω r t)
    (hd : 2*N+2 ≤ d) {V : Board d → Sq (States (Site 2 d m) K)}
    (ha : Adjusted K site V) (z : Board d) :
    let H := ham 2 d m K ω r t γ ξ
    let F := mix (centeredPair P ω δ r H site) (fast d N z)
    let G := mix V (slow d N z)
    0.4 * Time.pair H β 131072 F G ≤
      (0.01 / rate ω r t)*state H β (double H G) + (0.084/m+0.000001) := by
  intro H F G
  have hj : 0 < rate ω r t := mul_pos (transfer_pos (by linarith) _) (by positivity)
  have hh := broad_row (K:=K) (γ:=γ) hs he sh.pos sh.cap hw ht hi hx hb _
    (by rw [potential z N]; exact fast_mass z N) (fast_cost z hd)
  rw [potential] at hh
  refine hh.balanced (hermitian ..) (mix_sym ha.sym _) sh.pos hj (by linarith) hβ ?_
  exact (mix_bound (ha.norm sh.pos) _).trans (by rw [mul_one]; exact slow_mass z N)

end HHM.Test
