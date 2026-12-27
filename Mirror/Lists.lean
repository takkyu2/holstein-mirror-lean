module

public import Mirror.Scan
public import Mirror.PointCriterion
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Bounds on arithmetic means of lattice differences that hold for all lists of distinct points avoiding the test edge. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Mirror Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open Filter Topology
namespace HHM.Ground
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r g γ ξ β : ℝ}

open Atom
variable {q : Params n m} {s : Box} {k M : ℕ} {ε L : ℝ}
    {R : Type} [Fintype R] [Nonempty R] {F : Filter Box} {C : Data n m}

def diff (C : Data n m) (a b : Fin m) (i : Fin n) (z : Point n) :=
  C a b z - C a b (z - unit i)

theorem Params.Fits.scan (h : q.Fits s) (a b : Fin m) (i : Fin n)
    (he : 0 < ε) (hh : Label.Resolved s.k q.ω q.r ε k)
    (hc : 2*q.fee k ≤ s.β*ε^2) (hl : 0 < L) (hl' : |q.fee k|+10 ≤ L*ε)
    (hm : 4 ≤ ((M:ℝ)+1)*ε^2) (hd : L^2*65536*rowCap q.ω q.t M ≤ (Fintype.card R:ℝ))
    (p : R → Point n) (hp : Function.Injective (red s.d ∘ p))
    (hz : ∀ j, red s.d (p j) ≠ red s.d 0) (hi : ∀ j, red s.d (p j) ≠ red s.d (unit i)) :
    |franck q.r ^ 2 * avg (diff (q.atBox s) a b i ∘ p)| ≤ 7*ε := by
  have ha := h.projected a b 0 p hz he hm
  have hb := h.projected a b (unit i) p hi he hm
  have hi' : Function.Injective (samplePoint s b ∘ p) :=
    fun _ _ hv => hp (congrArg Prod.fst hv)
  have hx := h.dipole a i he hh hc hl hl' hi' hd
  rw [Matrix.sub_mul,map_sub] at hx
  simp only [sub_zero,Function.comp_def,diff,avg_sub,avg_mul,mul_sub] at ha hb hx ⊢
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp hb).1,(abs_le.mp hb).2,(abs_le.mp hx).1,(abs_le.mp hx).2]

namespace Limit
variable (h : Limit q F C)
include h

omit [Nonempty R] in
theorem injective {p : R → Point n} (hp : Function.Injective p) :
    ∀ᶠ s in F, Function.Injective (red s.d ∘ p) := by
  have he : ∀ᶠ s in F, ∀ i j, red s.d (p i) = red s.d (p j) → i = j := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases hh : i = j
    · exact Eventually.of_forall fun _ _ => hh
    exact (h.distinct (mt (@hp i j) hh)).mono fun _ ht hz => (ht hz).elim
  exact he.mono fun _ hh _ _ => hh _ _

theorem scan (a b : Fin m) (i : Fin n)
    (he : 0 < ε) (hh : ∀ᶠ K in atTop, Label.Resolved K q.ω q.r ε k)
    (hl : 0 < L) (hl' : |q.fee k|+10 ≤ L*ε)
    (hm : 4 ≤ ((M:ℝ)+1)*ε^2) (hd : L^2*65536*rowCap q.ω q.t M ≤ (Fintype.card R:ℝ))
    (p : R → Point n) (hp : Function.Injective p)
    (hz : ∀ j, p j ≠ 0) (hi : ∀ j, p j ≠ unit i) :
    |franck q.r ^ 2 * avg (diff C a b i ∘ p)| ≤ 7*ε := by
  have ht : Tendsto (fun s => avg (diff (q.atBox s) a b i ∘ p)) F
      (𝓝 (avg (diff C a b i ∘ p))) :=
    avg_limit fun j => (h.corr a b (p j)).sub (h.corr a b (p j-unit i))
  have := h.proper
  apply le_of_tendsto ((ht.const_mul _).abs)
  have hv := h.cold.atTop_mul_const (pow_pos he 2)
  filter_upwards [h.fits,h.full.eventually hh,hv.eventually (eventually_ge_atTop (2*q.fee k)),
    h.injective hp,Filter.eventually_all.mpr (fun j => h.distinct (hz j)),
    Filter.eventually_all.mpr (fun j => h.distinct (hi j))] with s hs hh' hc hu hz' hi'
  exact hs.scan a b i he hh' hc hl hl' hm hd p hu hz' hi'

theorem lists (a b : Fin m) (i : Fin n) (he : 0 < ε) :
    ∃ N : ℕ, ∀ p : Fin (N+1) → Point n, Function.Injective p →
      (∀ j, p j ≠ 0) → (∀ j, p j ≠ unit i) → |avg (diff C a b i ∘ p)| < ε := by
  have hf : 0 < franck q.r ^ 2 := pow_pos (franck_pos _) _
  let δ := franck q.r ^ 2 * ε / 8
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨k,hk⟩ := Label.resolution q.positive hδ q.r
  let L := (|q.fee k|+10)/δ
  have hl : 0 < L := by unfold L; positivity
  have hl' : |q.fee k|+10 ≤ L*δ := (div_mul_cancel₀ _ hδ.ne').symm.le
  obtain ⟨M,hM⟩ := exists_nat_gt (4/δ^2)
  rw [div_lt_iff₀ (by positivity)] at hM
  obtain ⟨N,hN⟩ := exists_nat_gt (L^2*65536*rowCap q.ω q.t M)
  refine ⟨N,fun p hp hz hi => ?_⟩
  have hu := h.scan a b i hδ hk hl hl' (M:=M) (by linarith only [hM,sq_nonneg δ])
    (by rw [Fintype.card_fin]; push_cast; linarith only [hN]) p hp hz hi
  rw [abs_mul,abs_of_pos hf] at hu
  apply lt_of_mul_lt_mul_left _ hf.le
  unfold δ at hu
  linarith only [hu,mul_pos hf he]

end Limit
end HHM.Ground
