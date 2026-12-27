module

public import Mirror.CarryAbel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Bounded almost convex sequences cannot have a macroscopic positive initial slope. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped ComplexConjugate
open MeasureTheory
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {H : Sq I} {A B : CM I} {s : ℝ}

variable [Nonempty I] {M X Y : Sq I} {δ W η β : ℝ}

theorem bounded_convex {c e : ℝ} (hc : 0 ≤ c) (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ l : ℕ → ℝ, 0 ≤ l 0 → (∀ k, l k ≤ c) →
      (∀ k, 2*l (k+1) ≤ l k + l (k+2) + d) → l 1 ≤ l 0 + e := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*c/e)
  have hp : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  rw [div_lt_iff₀ he] at hN
  let d := e / (2*N)
  have ht : (N:ℝ)*d = e/2 := by unfold d; field_simp
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,?_⟩
  intro l hlo hhi hcur
  by_contra! hh
  have hs (k : ℕ) : e - k*d ≤ l (k+1) - l k := by
    induction k with
    | zero => simp only [Nat.cast_zero,zero_mul]; linarith only [hh]
    | succ k ih => push_cast; linarith only [ih,hcur k]
  have hg (k : ℕ) (hk : k ≤ N) : k*(e/2) ≤ l k := by
    induction k with
    | zero => simpa only [Nat.cast_zero,zero_mul] using hlo
    | succ k ih =>
      have hu := Nat.le_of_succ_le hk
      have hw := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hd.le
      push_cast
      linarith only [ih hu,hw,ht,hs k]
  linarith only [hN,hg N le_rfl,hhi N]

theorem screened_curve (h : H.IsSymm) (hb : 0 ≤ β) (he : 0 < η)
    (hM : Anchor H M δ) (hX : Follows X M W δ) :
    2*screened H β η (X*M) (X*M) ≤ screened H β η X X +
      screened H β η (X*M*M) (X*M*M) + 2*toll η W * δ := by
  have ht := carry_screened h he hM hX (hX.next hM) β
  have hp := screened_pos h hb he (X + X*M*M)
  simp only [screened,abel_add h β he,abel_add' h β he] at *
  rw [abel_symm h β he (X*M*M) X] at hp
  linarith only [hp,ht]


def tolerates (η W e δ : ℝ) : Prop :=
  ∀ l : ℕ → ℝ, 0 ≤ l 0 → (∀ k, l k ≤ 2*η*W^2) →
    (∀ k, 2*l (k+1) ≤ l k + l (k+2) + 2*toll η W * δ) → l 1 ≤ l 0 + e

theorem tolerance (he : 0 < η) (W : ℝ) {e : ℝ} (ho : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ, 0 ≤ δ → δ ≤ d → tolerates η W e δ := by
  obtain ⟨u,hu,hh⟩ := bounded_convex (by positivity : 0 ≤ 2*η*W^2) ho
  have hc : 0 ≤ toll η W := by unfold toll; positivity
  refine ⟨u/(2*toll η W+1),by positivity,?_⟩
  intro δ hd hd' l hlo hhi hl
  apply hh l hlo hhi
  intro k
  apply (hl k).trans
  apply add_le_add le_rfl
  rw [le_div_iff₀ (by positivity)] at hd'
  linarith only [hd,hd']

theorem anchor_screened {e : ℝ} (h : H.IsSymm) (hb : 0 ≤ β) (he : 0 < η)
    (hd : tolerates η W e δ) (hM : Anchor H M δ) (hX : Follows X M W δ) :
    screened H β η (X*M) (X*M) ≤ screened H β η X X + e := by
  let Z (k : ℕ) := X*M^k
  have z0 : Z 0 = X := by simp [Z]
  have zs (k : ℕ) : Z (k+1) = Z k * M := by unfold Z; rw [pow_succ,Matrix.mul_assoc]
  have hz (k : ℕ) : Follows (Z k) M W δ := by
    induction k with
    | zero => rw [z0]; exact hX
    | succ k ih => rw [zs]; exact ih.next hM
  have ht := hd (fun k => screened H β η (Z k) (Z k)) (screened_pos h hb he _)
    (fun k => screened_cap h he (hz k).bound β) (fun k => by
      rw [zs (k+1),zs]; exact screened_curve h hb he hM (hz k))
  simpa only [Z,pow_one,pow_zero,mul_one] using ht

end HHM.RT
