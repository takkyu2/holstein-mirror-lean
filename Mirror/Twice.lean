module

public import Mirror.FirstMoment
public import Mirror.Eight
public import Mirror.Proximity
public import Plaquette.MixSize
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The squared norm of the successive insertions on the front and back. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Surface Plaquette.Surface.Phase
open scoped Kronecker
namespace HHM.Wind
set_option synthInstance.maxSize 8192

open Test Plaquette.Crystal.Layer
open Flow (length length_pos)
variable {n d : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (a : Fin n) (b : Cycle d) (m K : ℕ) (ω r t γ ξ : ℝ)
    (l : List T) (β δ : ℝ) (w : T → T → ℝ) (j : ℕ)

open Filter Topology Plaquette.Lattice.Time
set_option maxHeartbeats 650000
variable {ω r t γ ξ m δ β} {N P : ℕ}

theorem normalized (c : Bool) (hm : 0 < m) (hn : 0 < N) (hs : Sampled ω r P δ) :
    ∑ i, |weight (filterWeight (N:=N) (P:=P) m ω r δ)
      (plane a (lhs b c) ∘ cells a b false) i| ≤ 48/m := by
  refine weight_sum _ ?_ ?_ hm hn hs
  · intro v
    simp only [Function.comp_apply,plane,sheetAt,Pi.smul_apply,smul_eq_mul]
    have hp := length_pos d
    split <;> positivity
  have he := on_face a b c (fun _ => 1)
  simp only [mul_one] at he
  rw [he]
  have hp := length_pos d
  cases c <;> simp [Fintype.sum_prod_type,sideWeight] <;> field_simp <;> rfl

theorem twice {γ : ℝ} (he : Even d) (hm : 0 < m) (hm' : m ≤ 32)
    (ht : 0 < t) (hx : 0 ≤ ξ) (hs : Sampled ω r P δ) (hn : 0 < N) (hb : N*span ≤ β) :
    ∀ᶠ j in atTop, size ((beam a m t (train N P) δ (filterWeight m ω r δ) j d false *
        beam a m t (train N P) δ (filterWeight m ω r δ) j d true) *ᵥ
        base a b m K ω r t γ ξ (train N P) β δ j) ≤
      10^16 * partition (ham n d m K ω r t γ ξ) β := by
  have hh := eight a b m K ω r t γ ξ (train N P) β δ hm he ht.le hx
    (train_unique ..) train_at (allotted hs hb) hs.fine.le
  have hz := positive (hermitian n d m K ω r t γ ξ) β
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (hh i))] with j hj
  have hu := together_size (by positivity : 0 ≤ 2*(m:ℝ)^8 *
      partition (ham n d m K ω r t γ ξ) β) hj
    (normalized a b false hm hn hs) (normalized a b true hm hn hs)
  have hv := active a b m K ω r t γ ξ (train N P) β δ (filterWeight m ω r δ) j
  have h₁ := hv false hm ht hs.fine
  have h₂ := hv true hm ht hs.fine
  unfold Active at h₁ h₂
  dsimp only at h₁ h₂
  rw [h₁.second,h₂.first,mulVec_mulVec] at hu
  refine hu.trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hz.le
  rw [show (48/(m:ℝ))^4 * (2*m^8) = 2*48^4*m^4 by field_simp]
  have hc : (m:ℝ) ≤ 32 := by exact_mod_cast hm'
  linarith only [pow_le_pow_left₀ (Nat.cast_nonneg m) hc 4]

end HHM.Wind
