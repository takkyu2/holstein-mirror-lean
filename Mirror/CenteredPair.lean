module

public import Mirror.Reversed
public import Mirror.Many
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Remove the two free half-gaps algebraically. All later norm bounds will be taken after reinserting them. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Mirror Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open Filter Topology
namespace HHM.Test
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000
open Word
variable {I X : Type} [Fintype I] [DecidableEq I] {m K N P : ℕ}
    {ω δ β r : ℝ} {H : Sq (States I K)} {σ : X → Fin m → I}

variable {A : X → Sq (States I K)}

def centeredPair (P : ℕ) (ω δ r : ℝ) (H : Sq (States I K)) (σ : X → Fin m → I) (x : X) :=
  wrap H (-span) (bunch P ω δ r H 0 σ x (0:Fin 1))

theorem pair_tr (hH : H.IsSymm) (x : X) :
    (centeredPair P ω δ r H σ x)ᵀ = centeredPair P ω δ r H σ x := by
  rw [centeredPair,wrap_tr hH,bunch_sym hH]

theorem recenter (x : X) (i : Fin N) :
    bunch P ω δ r H β σ x i = wrap H span (centeredPair P ω δ r H σ x) := by
  have hu (B : Sq (States I K)) : wrap H span (wrap H (-span) B) = B := by
    rw [wrap,wrap,← Matrix.mul_assoc,← Matrix.mul_assoc,← heat_add,add_neg_cancel,heat_zero,
      one_mul,Matrix.mul_assoc,← heat_add,neg_add_cancel,heat_zero,mul_one]
  rw [centeredPair,hu,bunch,bunch]
  apply sum_congr rfl
  intro a _
  by_cases he : a.2.1 = a.2.2
  · simp [ink,sample,he]
  obtain ⟨q,hq,_⟩ := arranged he
  rw [parcel_eq _ _ _ _ _ _ _ _ _ hq,parcel_eq _ _ _ _ _ _ _ _ _ hq]

theorem off_piece (hH : H.IsSymm) (hs : Sampled ω r P δ) (x y : X)
    {i j : Fin N} (h : i ≠ j) :
    piece m N P ω r δ H β σ x y i j =
      Time.pair H β (Lag.delay span i j)
        (centeredPair P ω δ r H σ x) (centeredPair P ω δ r H σ y) := by
  rcases lt_or_gt_of_ne h with hij|hij
  · have he := split_piece (H:=H) (σ:=σ) (x:=x) (y:=y) (β:=β) hs hij false
    simpa only [crossed,Bool.false_eq_true,ite_false,recenter,center] using he
  have he := split_piece (H:=H) (σ:=σ) (x:=y) (y:=x) (β:=β) hs hij true
  simp only [crossed,ite_true,Lag.delay,gap_flip j.val,recenter,center] at he
  rw [he,pair_flip hH (pair_tr hH _) (pair_tr hH _)]
  rfl

theorem pad_law (hr : Ready ω r H σ) (hs : Sampled ω r P δ) (ha : Adjusted K σ A)
    (hH : H.IsSymm) {s : ℝ} (hl : 2*span ≤ s) (hu : s+2*span ≤ β) (x y : X) :
    |Time.pair H β s (centeredPair P ω δ r H σ x) (A y) -
      Time.pair H β s (A x) (A y)| ≤ 10^(-13:ℤ) := by
  have hd := revise hr hs ha β x (0:Fin 1)
  rw [recenter] at hd
  have he := hold_cost hH hl hu hd (wrap_cost H (ha.norm hr.pos y))
  rw [mul_one] at he
  rw [← center,← center H β s (A x)]
  simp only [holding,Matrix.mul_sub,Matrix.sub_mul,trace_sub,sub_div] at he ⊢
  exact he

end HHM.Test
