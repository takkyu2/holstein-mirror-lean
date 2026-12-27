module

public import Mirror.Matsubara
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exchange of the two tensor factors acts on the whole thermal commutator. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped Kronecker
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] {u : Signed (I × I) J} {P Q : X → X → Sq J} {H : Sq J}

variable {β ν : ℝ}

theorem line_iso (v : Signed I J) (G : Sq I) (β s : ℝ) (A B : Sq I) :
    line (v.push G) β s (v.push A) (v.push B) = line G β s A B := by
  have hh (β : ℝ) : heat (v.push G) β = v.push (heat G β) := by
    rw [heat,heat,Signed.push_exp,map_smul]
  unfold line mean partition comm tau wave gen
  rw [← v.traceC (liftR (heat G β) * (liftR Bᵀ * _ - _ * liftR Bᵀ))]
  simp only [hh,Signed.traceR,map_mul,map_sub,Signed.real,Signed.push_transpose,
    Signed.pushC_exp,Signed.scale,map_smul]

theorem abel_iso (v : Signed I J) (G : Sq I) (β ν : ℝ) (A B : Sq I) :
    abel (v.push G) β ν (v.push A) (v.push B) = abel G β ν A B := by
  simp only [abel,line_iso]

def swapSides (I : Type) : Signed (I × I) (I × I) :=
  ⟨Equiv.prodComm _ _,fun _ => 1,fun _ => one_mul _⟩

theorem swap_twin (A B : Sq I) : (swapSides I).push (A ⊗ₖ B) = B ⊗ₖ A := by
  apply (swapSides I).ext
  intro i j
  change (swapSides I).conjugate _ _ _ = _
  rw [Signed.entry]
  simp [swapSides,mul_comm]

def Exchange (u : Signed (I × I) J) (H : Sq J) :=
  ∃ W, H = u.push W ∧ (swapSides I).push W = W

theorem exchange_of {Z : Type} [Fintype Z] (u : Signed (I × I) J) (A : Sq I) (B : Z → Sq I)
    (he : twin u A 1 + twin u 1 A + ∑ z, twin u (B z) (B z) = -H) :
    Exchange u H := by
  refine ⟨-(A ⊗ₖ 1 + 1 ⊗ₖ A + ∑ z, B z ⊗ₖ B z),?_,?_⟩
  · unfold twin at he
    simp only [map_neg,map_add,map_sum,he,neg_neg]
  simp only [map_neg,map_add,map_sum,swap_twin,add_comm (1 ⊗ₖ A)]

def duet (u : Signed (I × I) J) (A B : Sq I) := twin u A 1 + (twin u 1 B)ᵀ

theorem duet_exchange (h : Exchange u H) {A B : Sq I} (ha : Aᵀ = -A) (hb : Bᵀ = -B) (β ν : ℝ) :
    abel H β ν (duet u A B) (duet u A B) = abel H β ν (duet u B A) (duet u B A) := by
  obtain ⟨W,rfl,hw⟩ := h
  have hh (A B : Sq I) : duet u A B = u.push (A ⊗ₖ 1 + 1 ⊗ₖ Bᵀ) := by
    rw [duet,twin,twin,map_add,← Signed.push_transpose,← kroneckerMap_transpose,transpose_one]
  rw [hh,hh,abel_iso,abel_iso]
  have he := abel_iso (swapSides I) W β ν (A ⊗ₖ 1 + 1 ⊗ₖ Bᵀ) (A ⊗ₖ 1 + 1 ⊗ₖ Bᵀ)
  have hx : (swapSides I).push (A ⊗ₖ 1 + 1 ⊗ₖ Bᵀ) = -(B ⊗ₖ 1 + 1 ⊗ₖ Aᵀ) := by
    rw [map_add,swap_twin,swap_twin,hb,ha]
    ext; simp
  rw [hw,hx] at he
  rw [← he]
  simp only [abel,line_neg]

end HHM.RT
