module

public import Mirror.StrongMap
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! On each finite block, the generator converges strongly. Only the second moments of individual number states are used. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
namespace HHM.Full.Tower
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {M : ℕ → Type} {Ω : Type} {T : Tower M Ω}
  [DecidableEq Ω] [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
    {A B H : ∀ k, Sq (M k)} {k l n : ℕ} {R : ℝ}

open HHM.RT
variable {X Y : End Ω}

theorem at_unit (i j : M n) (a : ℝ) :
    put (T.loc n) (Matrix.single i j a) = lp.single 2 (T.loc n i,T.loc n j) a := by
  rw [put,sum_eq_single i]
  · rw [sum_eq_single j]
    · simp
    · intro b _ h; simp [h.symm]
    simp
  · intro l _ h; simp [h.symm]
  simp

theorem at_larger (hn : n ≤ k) (i j : M n) (a : ℝ) :
    clip (T.loc k) (lp.single 2 (T.loc n i,T.loc n j) a) =
      Matrix.single (T.more hn i) (T.more hn j) a := by
  rw [← T.agree hn i,← T.agree hn j,← at_unit,cut_put]

theorem Domain.core_one (h : T.Domain H) (c : ℝ)
    (hc : ∀ k i, (H k * H k) i i ≤ H k i i ^ 2 + c)
    (i j : M n) (a : ℝ) :
    ∃ v, Tendsto (fun k => actHS (T.loc k) (H k)
      (lp.single 2 (T.loc n i,T.loc n j) a)) atTop (𝓝 v) := by
  have hs := T.supported h.2.1 (Matrix.single i j a)
  rw [at_unit] at hs
  obtain ⟨v,hv⟩ := hs.converges (B:=(H n i i ^ 2 + c)*a^2) (by
    intro l
    have hl : n ≤ l+n := by omega
    rw [actHS,at_larger hl,put_norm,transpose_mul,transpose_single,(h.1 _).eq,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ (H (l+n)) (H (l+n)),single_mul_mul_single]
    have ht (z : M (l+n)) (b : ℝ) : (Matrix.single z z b).trace = b := by
      simp
    rw [ht]
    have hu := hc (l+n) (T.more hl i)
    rw [T.entries h.2.1 hl] at hu
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hu (sq_nonneg _)))
  exact ⟨v,(tendsto_add_atTop_iff_nat n).mp hv⟩

omit [∀ k, DecidableEq (M k)] in
theorem act_list {ι : Type} (s : Finset ι) (u : ι → HS Ω)
    (H : ∀ k, Sq (M k)) (k : ℕ) :
    actHS (T.loc k) (H k) (∑ i ∈ s, u i) = ∑ i ∈ s, actHS (T.loc k) (H k) (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hh : clip (T.loc k) 0 = 0 := rfl
    simp only [sum_empty,actHS,hh,Matrix.mul_zero]
    simp [put]
  | @insert i s he ih =>
    rw [sum_insert he,sum_insert he,← ih]
    have hh (x y : HS Ω) : clip (T.loc k) (x+y) = clip (T.loc k) x + clip (T.loc k) y := rfl
    rw [actHS,hh,Matrix.mul_add,put_add]
    rfl

theorem Domain.core (h : T.Domain H) (c : ℝ)
    (hc : ∀ k i, (H k * H k) i i ≤ H k i i ^ 2 + c)
    (D : Sq (M n)) :
    ∃ v, Tendsto (fun k => actHS (T.loc k) (H k) (put (T.loc n) D)) atTop (𝓝 v) := by
  choose v hv using fun i j => h.core_one c hc i j (D i j)
  refine ⟨∑ i, ∑ j, v i j,?_⟩
  simp only [put,act_list]
  exact tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => hv i j))

end HHM.Full.Tower
