module

public import Mirror.SlipPad
public import Mirror.SignedProbe
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Sum over spin-resolved electron legs before using the time-bin bounds. Both charge signs are retained. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open Plaquette.Local HHM.Word HHM.Test
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I X : Type} [Fintype I] [DecidableEq I] {m K N P : ℕ}
    {ω r w β : ℝ} {H Z M : Sq (States I K)} {σ : X → Fin m → I} {x : X}

variable {v A D : ℝ}

structure Legs (H Z M : Sq (States I K)) (r : ℝ) (σ : X → Fin m → I) (x : X)
    (v A D : ℝ) : Prop where
  charge : ∀ i q p, Controlled H Z M (v * Wind.electron p) A (leg K r (σ x i) q p)
  center : ∀ i q p, Controlled H M M 0 D (leg K r (σ x i) q p)
  last : ‖evolve H (-span) M‖ ≤ 3

theorem column_size (K : ℕ) (r : ℝ) (σ : X → Fin m → I) (x : X) (p q : Bool) :
    ‖Test.col K r σ x p q‖ ≤ m := by
  simpa only [Test.col,Fintype.card_fin,mul_one] using sum_norm (fun i => short_leg K r (σ x i) q p)

theorem column_test {c : ℝ} {q p : Bool}
    (h : ∀ i, Controlled H Z M c A (leg K r (σ x i) q p)) :
    Controlled H Z M c (m*A) (Test.col K r σ x p q) := by
  intro u hu
  rw [Test.col,map_sum]
  simpa only [Fintype.card_fin] using sum_norm (fun i => h i u hu)

theorem Legs.parcel (h : Legs H Z M r σ x v A D) (hs : Sampled ω r P w)
    (hd : 0 ≤ D) (β : ℝ) (i : Fin N) (a : Ink P) (hne : a.2.1 ≠ a.2.2) :
    Estimate H (2*span) (2*(m*A)*m+|v| * (m*(m*D)))
      (slip H Z M span (-span) (v*polarity a.1) (wrap H (span/2) (Test.parcel H β w r σ x i a))) := by
  obtain ⟨q,hq,_⟩ := arranged hne
  obtain ⟨hl,ht,hu,hf,_⟩ := Test.times hq hs.fine.le
  have ha := slip_burst hl hs.fine.le ht hu (hf.trans hs.covers)
    (column_size K r σ x a.1 q) (column_size K r σ x a.1 (!q))
    (column_test (fun i => h.charge i q a.1)) (column_test (fun i => h.charge i (!q) a.1))
    (column_test (fun i => h.center i (!q) a.1))
  rw [twice_electron] at ha
  rw [parcel_eq _ _ _ _ _ _ _ _ _ hq,wrap_smul,map_smul]
  have hh := ha.smul (polarity q)
  rw [Atom.sign_abs,one_mul] at hh
  exact hh.mono (add_le_add le_rfl (mul_le_mul_of_nonneg_right (electron_le v _) (by positivity)))

end HHM.RT
