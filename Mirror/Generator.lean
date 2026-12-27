module

public import Mirror.Families
public import Mirror.Remainder
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The limiting generator on every pair of basis vectors. Only
scalar second moments at the two specified vectors occur in the bound. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
namespace HHM.Full

namespace Tower
variable {M : ℕ → Type} {Ω : Type} (T : Tower M Ω)
variable [DecidableEq Ω] [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
    {A B : ∀ k, Sq (M k)} {k l n : ℕ} {C : ℝ}

variable [∀ k, Nonempty (M k)] {T} {H : ∀ k, Sq (M k)}

theorem Domain.rate (h : T.Domain H) (c : ℝ)
    (hc : ∀ k i, (H k * H k) i i ≤ H k i i ^ 2 + c) (x y : Ω) :
    ∃ D : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 →
      |T.propagator H s (x,y) - (if x = y then 1 else 0) + s*T.entry H x y| ≤ s^2 * D := by
  obtain ⟨B,hb⟩ := h.2.2 1 one_pos
  have hB := (positive (h.1 0) 1).trans_le (hb 0)
  refine ⟨(1+B)*((T.entry H x x ^ 2+c) + (T.entry H y y ^ 2+c)),fun s hs hu => ?_⟩
  have hv := atLimit (h.lim hs) x y
  refine le_of_tendsto (((hv.sub_const _).add_const _).abs) ?_
  filter_upwards [T.enclosed x,T.enclosed y] with k hx hy
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  simp only [lifted,put_at,T.entry_loc h.2.1,EmbeddingLike.apply_eq_iff_eq]
  rw [← mul_assoc (s^2)]
  have he := remainder (h.1 k) i j hs.le hu (hb k)
  rw [Matrix.one_apply] at he
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add (hc k i) (hc k j)) (by positivity))

theorem Domain.generator (h : T.Domain H) (c : ℝ)
    (hc : ∀ k i, (H k * H k) i i ≤ H k i i ^ 2 + c) (x y : Ω) :
    Tendsto (fun s => (T.propagator H s (x,y) - (if x = y then 1 else 0)) / s)
      (𝓝[>] 0) (𝓝 (-T.entry H x y)) := by
  obtain ⟨D,hD⟩ := h.rate c hc x y
  rw [tendsto_iff_dist_tendsto_zero]
  have hl : Tendsto (fun s : ℝ => s*D) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
    simpa using hh.mul_const D
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
    with s hs hu
  change 0 < s at hs
  have hh (a b : ℝ) : a/s + b = (a+s*b)/s := by field_simp
  rw [Real.dist_eq,sub_neg_eq_add,hh,abs_div,abs_of_pos hs,
    div_le_iff₀ hs]
  exact (hD s hs (le_of_lt hu)).trans_eq (by ring)

end Tower
end HHM.Full
