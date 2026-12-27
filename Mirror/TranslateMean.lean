module

public import Mirror.Patch
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Averaging any finite list of translates in an arbitrary periodic box preserves the uniform component. No invariance assumption on the state enters this step. -/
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

variable {X I R : Type} [AddCommGroup X] [Fintype X] [Fintype I]
    [DecidableEq I] [Fintype R] [Nonempty R]

theorem avg_exchange {X Y M : Type} [Fintype X] [Fintype Y] [AddCommGroup M]
    [Module ℝ M] (A : X → Y → M) :
    avg (fun x => avg (A x)) = avg (fun y => avg (fun x => A x y)) := by
  simp only [avg,← Finset.smul_sum]
  rw [sum_comm,smul_comm]

omit [DecidableEq I] [Fintype I] in
theorem avg_shift (A : X → Sq I) (z : R → X) :
    avg (fun x => avg (fun i => A (x+z i))) = avg A := by
  rw [avg_exchange (fun x i => A (x+z i))]
  have he (i : R) : avg (fun x => A (x+z i)) = avg A :=
    congrArg ((Fintype.card X:ℝ)⁻¹ • ·) (Equiv.sum_comp (Equiv.addRight (z i)) A)
  simp only [he,avg_const]

theorem mix_lower {μ : Sq I →ₗ[ℝ] ℝ} (h : Law μ) {A : X → Sq I}
    (ha : ∀ x, (A x)ᵀ = A x) (z : R → X) :
    μ (avg A * avg A) ≤
      avg (fun x => avg fun i => avg fun j => μ (A (x+z i)*A (x+z j))) := by
  let U (x : X) := avg fun i => A (x+z i)
  have hu (x : X) : (U x)ᵀ = U x := avg_tr fun _ => ha _
  have hh : 0 ≤ moment μ (fun x => U x - avg U) := by
    rw [moment,← avg_const (X:=X) (0:ℝ)]
    apply avg_mono
    intro x
    have he := h.square (U x - avg U)
    rwa [transpose_sub,hu,avg_tr hu] at he
  rw [var_moment,show avg U = avg A from avg_shift A z] at hh
  simp only [avg_map,avg_left,avg_right]
  rw [← avg_map]
  exact sub_nonneg.mp hh

theorem sparse_list {Y : Type} [DecidableEq Y] (e : R → Y)
    (hi : Function.Injective e) (S : Finset Y)
    (hu : (S.card:ℝ) ≤ 0.0002*Fintype.card R)
    {f : R → ℝ} (hf : ∀ j, f j ≤ 1) (ho : ∀ j, e j ∉ S → f j ≤ 0.0033) :
    avg f ≤ 0.0035 := by
  classical
  let T := univ.filter fun j => e j ∈ S
  have h : T.card ≤ S.card := card_le_card_of_injOn e
    (fun i hi => (mem_filter.mp hi).2) hi.injOn
  have ht : (T.card:ℝ) ≤ S.card := by exact_mod_cast h
  have hp : (0:ℝ) < Fintype.card R := by positivity
  rw [avg,smul_eq_mul,Finset.mul_sum]
  refine avoid T (fun _ => by positivity) ?_ (fun _ => le_rfl) ?_ hf
    (fun j _ hj => ho j (fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)))
  · rw [sum_const,nsmul_eq_mul,card_univ,mul_inv_cancel₀ hp.ne']
  rw [← div_eq_mul_inv,div_le_iff₀ hp]
  exact ht.trans hu

end HHM.Ground
