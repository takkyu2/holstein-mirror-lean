module

public import Mirror.MixedClock
public import Mirror.CenteredPair
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The microscopic row cost for the broad pair. No temporal norm is assigned to the centered pair on its own. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Mirror Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open Filter Topology
namespace HHM.Test
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Word Time.Band
variable {n d K m N P : ℕ} {ω δ β t γ ξ r : ℝ}

theorem broad_row (hs : Sampled ω r P δ) (he : Even d) (hm : 0 < m)
    (hu : m ≤ 32) (hw : 1 ≤ ω) (ht : 0 < t) (hi : t ≤ 10^(-50:ℤ))
    (hx : 0 ≤ ξ) (hb : 20000000 ≤ β)
    (f : Grid n d → ℝ) (hh : (∑ x, |lap f x|) ≤ 2) (hr : dir f f ≤ 0.33) :
    let H := ham n d m K ω r t γ ξ
    let J := rate ω r t
    Priced H β (mix (centeredPair P ω δ r H site) (lap f)) (0.084/(m*J)) := by
  intro H J
  have hH : H.IsSymm := hermitian ..
  obtain ⟨l,hl⟩ := fits hb
  have hlb : ((l+1:ℕ):ℝ)*span ≤ β := by rw [span,mul_comm,Nat.cast_add,Nat.cast_one]; exact hl.left
  refine ⟨mix_sym (pair_tr hH) _,l,hl,?_⟩
  obtain ⟨u,hu'⟩ := cheap (piece m (l+1) P ω r δ H β site)
    (fun x y i => (piece_bound hm hs H hH β hlb site x y i i).trans (contact_top hu))
    (fun x y _ _ hij => off_piece hH hs x y hij) (lap f)
  refine ⟨u,hu'.trans ?_⟩
  have hp : 0 < transfer ω r := transfer_pos (by linarith) _
  have hj : 0 < J := mul_pos hp (by positivity)
  have hy : J ≤ 10^(-100:ℤ) := rate_max hw r (by rwa [abs_of_pos ht])
  have hz := H12 (γ:=γ) n d K he hm ht hx (Nat.succ_pos l) hs hlb hp f
  rw [Q,experiment,expand] at hz
  change form (lap f) (fun x y => Lag.mean (l+1) (piece m (l+1) P ω r δ H β site x y)) ≤
    0.251 / (m * J * (((l+1:ℕ):ℝ)*span)) * dir f f at hz
  have hm' : (m:ℝ) ≤ 32 := by exact_mod_cast hu
  rw [span] at hz
  have hc : (m:ℝ)*J ≤ 32 * 10^(-100:ℤ) :=
    mul_le_mul hm' hy hj.le (by norm_num)
  have hi' := mul_le_mul (pow_le_pow_left₀ (by positivity) hh 2) hc
    (by positivity) (by norm_num)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hz
  rw [le_div_iff₀ (by positivity)]
  norm_num at hi'
  linarith only [hz,hi',hr]

end HHM.Test
