module

public import Mirror.DyadRT
public import Mirror.RebateClock
public import Mirror.CrestRT
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The debit for removing the equal-clock terms grows only linearly with transverse volume. -/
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

open Test Crystal.Layer
variable {m K N P k : ℕ} {ω r t γ ξ β δ : ℝ}

def trial (j : Fin n) (d R W : ℕ) := slab j W (bipolar R (d:=d))

theorem line_contact (K : ℕ) (γ : ℝ) (hm : 0 < m) (hu : m ≤ 32)
    (hs : Sampled ω r P δ) (hb : N*span ≤ β) (i : Fin N) (j : Fin n)
    (hr : 4*R ≤ 2*(d+1)) :
    -(4*(R:ℝ)^4*10^75) ≤ diagForm n d m K P ω r t γ ξ β δ i (trial j d R 1) := by
  let H := ham n d m K ω r t γ ξ
  let g := trial j d R 1
  have hh := quad_cost (A:=fun x y => piece m N P ω r δ H β site x y i i) (B:=fun _ _ => 0)
    g (fun x y => by
      rw [sub_zero]
      exact (piece_bound hm hs H (hermitian ..) β hb site x y i i).trans (contact_top hu))
  have he : (∑ x, |g x|) = 2*(R:ℝ)^2 := by
    unfold g trial
    rw [slab_l1 (by omega : 1 ≤ 2*(d+1)),bipolar_sum hr,
      breadth,Nat.cast_one,one_pow,mul_one]
  simp only [mul_zero,sum_const_zero,sub_zero,he] at hh
  rw [diagForm,experiment,focus_eq]
  refine le_trans ?_ (abs_le.mp hh).1
  exact le_of_eq (by ring)

def debit (n R W : ℕ) := 4 * (R:ℝ)^4 * breadth n W * 10^75

theorem transverse_contact (K : ℕ) (γ : ℝ) (he : Even d) (hm : 0 < m) (hu : m ≤ 32)
    (ht : 0 < t) (hx : 0 ≤ ξ) (hs : Sampled ω r P δ) (hb : N*span ≤ β)
    (i : Fin N) (j : Fin n) (hr : 4*R ≤ 2*(d+1)) (hw : 2^k ≤ 2*(d+1)) :
    -debit n R (2^k) ≤ reading (trial j d R (2^k))
      (piece m N P ω r δ (ham n d m K ω r t γ ξ) β site) i i := by
  have ht' := dyadic_lower (focus_reflection (n:=n) K γ he hm ht hx hs hb i) j (bipolar R) hw
  have hh := line_contact (ξ:=ξ) (t:=t) K γ hm hu hs hb i j hr
  rw [← focus_eq]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh
    (show 0 ≤ breadth n (2^k) by unfold breadth; positivity)).trans ht')
  exact le_of_eq (by unfold debit; ring)

end HHM.RT.Rod
