module

public import Mirror.Slab
public import Mirror.ClockCharge
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Restrict the time kernel itself to a single chosen clock window. The same spatial reflection proof then applies to the diagonal term alone. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Local Plaquette.Surface
open Plaquette.Crystal Plaquette.Crystal.Layer Plaquette.Lattice.Time
namespace HHM.Test
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K N P : ℕ} {ω r t γ ξ β δ : ℝ}

def focused (i : Fin N) (m : ℕ) (ω r δ : ℝ) (x y : Tick N P) :=
  if x.1 = i ∧ y.1 = i then sample ω r δ x.2 y.2 / scale m P ω r δ else 0

section
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
  (i : Fin N) (m P : ℕ) (ω r δ : ℝ)

theorem pick_focus (f : X → ℝ) (F : Mark X (Tick N P) → ℝ) :
    (∑ j, weight (focused i m ω r δ) f j * F j) =
      ∑ x, ∑ a, (f x * ink m ω r δ a) * F (stamp x i a) := by
  simp only [Fintype.sum_prod_type,weight,focused]
  refine sum_congr rfl fun x _ => sum_congr rfl fun p _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · refine sum_congr rfl fun u _ => ?_
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · refine sum_congr rfl fun v _ => ?_
      simp only [and_self,ite_true,stamp,ink,div_eq_mul_inv]; ring
    intro j _ hj
    simp [hj]
  intro j _ hj
  simp [hj]

theorem unpack_focus (f : X → ℝ) (F : Mark X (Tick N P) → Mark X (Tick N P) → ℝ) :
    (∑ j, ∑ k, weight (focused i m ω r δ) f j * (weight (focused i m ω r δ) f k * F j k)) =
    ∑ x, ∑ y, f x * f y *
      ∑ a : Ink P, ∑ b, ink m ω r δ a * ink m ω r δ b * F (stamp x i a) (stamp y i b) := by
  simp only [← Finset.mul_sum,pick_focus i m P ω r δ f]
  refine sum_congr rfl fun x _ => ?_
  simp only [Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem focus_eq (H : Sq (States I K)) (β : ℝ) (σ : X → Fin m → I) (f : X → ℝ) :
    observe H (train N P) β δ r σ (focused i m ω r δ) f =
      reading f (piece m N P ω r δ H β σ) i i := by
  unfold reading form piece
  rw [← unpack_focus i m P ω r δ f (entry H (train N P) β δ r σ)]
  simp only [observe,raw,entry,Finset.sum_div,mul_div_assoc,mul_assoc]

end

def diagForm (n d m K P : ℕ) (ω r t γ ξ β δ : ℝ) (i : Fin N) :=
  experiment m K ω r t γ ξ (train N P) β δ (focused i m ω r δ) n d

theorem focus_regular (n d m K P : ℕ) (ω r t γ ξ β δ : ℝ) (i : Fin N) :
    Regular (diagForm n d m K P ω r t γ ξ β δ i) := by
  let B := fun x y => piece m N P ω r δ (ham n d m K ω r t γ ξ) β site x y i i
  have he : diagForm n d m K P ω r t γ ξ β δ i = formOf B :=
    funext fun f => focus_eq ..
  rw [he]
  exact regular_pull B (π:=id) (fun _ _ => rfl) (fun _ _ => rfl)

theorem focus_reflection (K : ℕ) (γ : ℝ) (he : Even d) (hm : 0 < m) (ht : 0 < t)
    (hx : 0 ≤ ξ) (hs : Sampled ω r P δ) (hb : N*span ≤ β) (i : Fin N) :
    Reflections (diagForm n d m K P ω r t γ ξ β δ i) := by
  have hk := focus_regular n d m K P ω r t γ ξ β δ i
  have hl := allotted hs hb
  refine ⟨hk,fun a b f w h => turn a b m K ω r t γ ξ (train N P) β δ
    (focused i m ω r δ) he ht.le hx hl hs.fine.le f w h.1 h.2,?_⟩
  intro a b f w h
  have hp := fold_cost a b m K ω r t γ ξ (train N P) β δ
    (focused i m ω r δ) he hm ht hx hl hs.fine (train_unique ..) train_at h.panel
  change diagForm n d m K P ω r t γ ξ β δ i (f-w) ≤
    (diagForm n d m K P ω r t γ ξ β δ i (f+w) +
     diagForm n d m K P ω r t γ ξ β δ i (-(f+w)))/2 + _ at hp
  rw [hk.neg] at hp
  simp only [Pi.zero_apply,zero_pow (by decide : (2:ℕ) ≠ 0),sum_const_zero,mul_zero] at hp
  rw [cov]
  linarith only [hp]

end HHM.Test
