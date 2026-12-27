module

public import Mirror.WideRT
public import Mirror.RodPrice
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The fixed rate selects a lower threshold on the longitudinal scale, but it never enters the constant in the energy bound. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open Plaquette.Crystal HHM.Ground
namespace HHM.RT.Rod
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d R W : ℕ}

def threshold (n : ℕ) (a : ℝ) := 32000 * 10^10 * moment a * n * area n

def allowance (n m R W : ℕ) := (R:ℝ) + m * (2*(R:ℝ)^2 * breadth n W)

def scale (n R W : ℕ) := 4*(R:ℝ)*breadth n W

variable {m : ℕ} {a : ℝ}
theorem Wide.profile (h : Wide d R W) (j : Fin n) (ha : threshold n a ≤ R) (m : ℕ) :
    Profile m (block n (4*R+W)) (allowance n m R W) R a (trial j d R W) := by
  have hw : 0 ≤ breadth n W := by unfold breadth; positivity
  refine ⟨fun _ hx => h.in_support _ hx,?_,fun x => trial_size j x _ _,?_,h.trial_step _,?_⟩
  · rw [boxMass,h.total_abs,allowance]; exact le_add_of_nonneg_left (by positivity)
  · unfold allowance; exact le_add_of_nonneg_right (by positivity)
  have hb := moment_nonneg a
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (h.total j) (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (area_nonneg n))) (by positivity)) ?_
  have ht := mul_le_mul_of_nonneg_right ha (show 0 ≤ (R:ℝ)^2 * breadth n W by positivity)
  unfold threshold at ht
  linarith only [ht,h.total_sq j]

theorem energy_arith {J r v x y : ℝ} (hj : 0 < J) (hr : 0 < r) (hv : 0 < v)
    (hy : r^3*v ≤ y)
    (hh : 10^(-7:ℤ) * y^2 ≤ 2*r^5*v/J * (x + 10^(-8:ℤ)*J*r*v)) :
    10^(-8:ℤ) * J ≤ x / (4*r*v) := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hj] at hh
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hy 2) hj.le
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*r^5*v)
  norm_num at hh ⊢
  linarith only [hh,hs]

variable {q : Params n m} {F : Filter Box} {C : Data n m} {η : ℝ}

theorem fixed_lower (h : Limit q F C) (he : 0 < η) (ha : 131072 ≤ a) (hu : 1 ≤ a*η)
    (j : Fin n) (hp : 1 ≤ R) (ht : threshold n a ≤ R) {k : ℕ} (hw : R^3 ≤ 2^k) :
    ∀ᶠ u in F, 10^(-8:ℤ) * (m*q.J) ≤
      work q u (trial j u.d R (2^k)) η / scale n R (2^k) := by
  have hm := (q.shape (by decide : 0 < 2)).pos
  have hj : 0 < m*q.J := mul_pos (by positivity) q.Jpos
  have hv : 0 < breadth n (2^k) := by unfold breadth; positivity
  obtain ⟨P,w,hs⟩ := mesh_exists q.positive.le q.hr q.hc
  let S := block n (4*R+2^k)
  have hg := density_lower h S (allowance n m R (2^k)) R hs ha he hu
    (show 0 < 10^(-8:ℤ)*(m*q.J)*R*breadth n (2^k) by positivity)
  filter_upwards [hg,h.fits,h.large.eventually (eventually_ge_atTop (4*R+2^k))] with u hb hf hd
  have hy : Wide u.d R (2^k) := ⟨hp,by omega,hw,by omega⟩
  have hcost := priced_trial hf hs j hp hy.line hy.fits
  have hc : 0 < price n R (2^k) (m*q.J) := by unfold price; positivity
  exact energy_arith hj (by positivity) hv (hy.total_sq j)
    (hb _ (hy.profile j ht m) _ hc hcost)

end HHM.RT.Rod
