module

public import Mirror.SpinFloor
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Variational statement on the finite-support core, uniform in the phonon rank, and on its form closure. Complex rays are written as two real components. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open scoped Kronecker
namespace HHM.Strand
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}

variable {E : Type} [Fintype E]
def strengthAt (N : Net I E) (t : ℝ) (i : I) :=
  ∑ e ∈ N.starAt i, |t*N.weight e|

theorem max_star [Nonempty I] (N : Net I E) (t : ℝ) :
    ∃ T, IsGreatest (Set.range (strengthAt N t)) T ∧ 0 ≤ T ∧ T ≤ 1024 * |t| := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (strengthAt N t) univ_nonempty
  refine ⟨_,⟨⟨i,rfl⟩,?_⟩,sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  · rintro _ ⟨j,rfl⟩; exact hi j (mem_univ _)
  calc
    _ ≤ ∑ _e ∈ N.starAt i, |t| * 4 := sum_le_sum fun e _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (N.price e) (abs_nonneg _)
    _ ≤ (256:ℝ) * (|t| * 4) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast N.star_cap i) (by positivity)
    _ = _ := by ring

abbrev TestSpace (I : Type) := ∀ k, (States I k → ℝ) → Prop
def Supported (I : Type) [Fintype I] [DecidableEq I] (q : ℝ) : TestSpace I := fun _ v =>
  ∀ j, v j ≠ 0 → singleSpin j = q
def OddSpace (I : Type) : TestSpace I := fun _ v => ∀ j, v j ≠ 0 → Odd j.1.card
def SpinSpace (I : Type) [Fintype I] [DecidableEq I] : TestSpace I :=
  fun _ v => IntegerSpin v

variable {H : ∀ K, Sq (States I K)} {y t T a : ℝ}

def FormBound (H : ∀ K, Sq (States I K)) (P : TestSpace I) (a : ℝ) :=
  ∀ K v, P K v → a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H K *ᵥ v)

open Filter Topology
def Energies (H : ∀ K, Sq (States I K)) (P : TestSpace I) : Set ℝ :=
  {e | ∃ k : ℕ → ℕ, ∃ u v : ∀ i, States I (k i) → ℝ,
      (∀ i, P (k i) (u i) ∧ P (k i) (v i)) ∧
      Tendsto (fun i => u i ⬝ᵥ u i + v i ⬝ᵥ v i) atTop (𝓝 1) ∧
      Tendsto (fun i => u i ⬝ᵥ (H (k i) *ᵥ u i) + v i ⬝ᵥ (H (k i) *ᵥ v i))
        atTop (𝓝 e)}

theorem FormBound.bound {P : TestSpace I} (h : FormBound H P a) :
    a ∈ lowerBounds (Energies H P) := by
  rintro _ ⟨k,u,v,hp,hn,he⟩
  simpa only [mul_one] using le_of_tendsto_of_tendsto (hn.const_mul a) he
    (Eventually.of_forall fun i => by
      dsimp only
      rw [mul_add]
      exact add_le_add (h _ _ (hp i).1) (h _ _ (hp i).2))

theorem Floor.zero (h : Floor H y) :
    IsGLB (Energies H (Supported I 0)) y := by
  refine ⟨FormBound.bound (fun K v _ => h.1 K v),?_⟩
  intro x hx
  by_contra! hh
  obtain ⟨k,v,hn,hs,he⟩ := h.2 (x-y) (sub_pos.mpr hh)
  have hh' : v ⬝ᵥ (H k *ᵥ v) ∈ Energies H (Supported I 0) := by
    refine ⟨fun _ => k,fun _ => v,fun _ => 0,fun _ => ⟨neutral_single hs,
      by intro j hj; exact (hj rfl).elim⟩,?_,?_⟩
    · simpa only [hn,zero_dotProduct,add_zero] using
        (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ)))
    simpa only [zero_dotProduct,add_zero] using
      (tendsto_const_nhds (x:=v ⬝ᵥ (H k *ᵥ v)) (f:=atTop (α:=ℕ)))
  linarith only [hx hh',he]

structure Bands (H : ∀ K, Sq (States I K)) (y T : ℝ) : Prop where
  floor : Floor H y
  spin : FormBound H (SpinSpace I) (y + margin T * 2)
  odd : FormBound H (OddSpace I) (y + margin T)
  sectors : ∀ q, FormBound H (Supported I q) (y + margin T * |q|)

theorem bands {G : ∀ K, System I E K} (ht : ∀ K, Budget (G K) t T)
    (hT : 0 ≤ T) (hm : 0 ≤ margin T) (he : Floor (fun K => (G K).ham t) y) :
    Bands (fun K => (G K).ham t) y T := by
  refine ⟨he,fun K _ hv => integer_cost (ht K) hT hm (he.1 K) hv,?_,?_⟩
  · intro K v hv
    simpa only [mul_one] using sector_cost (c:=1) (ht K) hT hm (he.1 K) v
      fun j hj => odd_cost j (hv j hj)
  intro q K v hv
  exact sector_cost (ht K) hT hm (he.1 K) v fun j hj => by rw [hv j hj]

end HHM.Strand
