module

public import Mirror.TimeReverse
public import Mirror.Batches
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The centered, generally large, matrix for two insertions. It is symmetric before spectral estimates are applied. -/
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

def inkTurn : Ink P ≃ Ink P :=
  Equiv.prodCongr (show Bool ≃ Bool from ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩) (Equiv.prodCongr Fin.revPerm Fin.revPerm)

theorem turn_sub (a : Ink P) (q : Bool) :
    subindex (inkTurn a) q = (subindex a q).rev := by cases q <;> rfl

theorem turn_ink (a : Ink P) (m : ℕ) (ω r δ : ℝ) :
    ink m ω r δ (inkTurn a) = - ink m ω r δ a := by
  rcases a with ⟨p,i,j⟩
  have he : gapBins i.rev.val j.rev.val = gapBins i.val j.val := by
    rw [Fin.val_rev,Fin.val_rev,gapBins,gapBins]; omega
  have hh : sample ω r δ i.rev j.rev = sample ω r δ i j := by
    simp only [sample,he,show i.rev = j.rev ↔ i=j from Fin.revPerm.injective.eq_iff]
  change polarity (!p)*sample ω r δ i.rev j.rev / scale m P ω r δ = _
  rw [hh,ink]
  cases p <;> simp [polarity,neg_div]

theorem col_tr (K : ℕ) (r : ℝ) (σ : X → Fin m → I) (x : X) (p q : Bool) :
    (col K r σ x p q)ᵀ = col K r σ x (!p) q := by
  cases p <;> simp [col,leg,transpose_sum]

theorem turn_parcel (hH : H.IsSymm) (x : X) (i : Fin N) (a : Ink P) (ha : a.2.1 ≠ a.2.2) :
    parcel H β δ r σ x i (inkTurn a) = -(parcel H β δ r σ x i a)ᵀ := by
  obtain ⟨q,hq,_⟩ := arranged ha
  have he : subindex (inkTurn a) (!q) < subindex (inkTurn a) (!(!q)) := by
    rw [turn_sub,turn_sub,Bool.not_not,Fin.rev_lt_rev]; exact hq
  have hh {j k : Fin P} (h : j < k) :
      ages (i:=k.rev) (j:=j.rev) δ =
      let t := ages (i:=j) (j:=k) δ
      (t.2.2,t.2.1,t.1) := by
    simp only [ages,Fin.val_rev]
    rw [show P-(j.val+1)-(P-(k.val+1))-1=k.val-j.val-1 by omega,
      show P-(j.val+1)=P-j.val-1 by omega,show P-(P-j.val-1)-1=j.val by omega,
      show P-(k.val+1)=P-k.val-1 by omega]
  rw [parcel_eq _ _ _ _ _ _ _ _ _ he,parcel_eq _ _ _ _ _ _ _ _ _ hq,
    turn_sub,turn_sub,Bool.not_not,hh hq,transpose_smul,burst_tr hH,col_tr,col_tr]
  change polarity (!q) • _ = _
  have hm : polarity (!q) = -polarity q := by cases q <;> norm_num [polarity]
  rw [hm,neg_smul]; rfl

theorem bunch_sym (hH : H.IsSymm) (x : X) (i : Fin N) :
    (bunch P ω δ r H β σ x i)ᵀ = bunch P ω δ r H β σ x i := by
  rw [bunch,transpose_sum]
  symm
  rw [← inkTurn.sum_comp]
  refine sum_congr rfl fun a _ => ?_
  rw [turn_ink,transpose_smul,wrap_tr hH]
  by_cases ha : a.2.1 = a.2.2
  · simp [ink,sample,ha]
  rw [turn_parcel hH x i a ha,neg_smul,wrap,Matrix.mul_neg,Matrix.neg_mul,smul_neg,neg_neg]
  rfl

end HHM.Test
