module

public import Mirror.SpinSubspace
public import Mirror.Dominated
public import Mirror.Remainder
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A common variational bottom of all finite-support forms. The lower bound uses the uncut, finite-volume heat-trace majorant. -/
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

variable {E : Type} [Fintype E] (G : ∀ K, System I E K)

variable {t T ε : ℝ}

theorem finite_singlet {A : System I E K} (ht : Budget A t T)
    (hT : 0 ≤ T) (hm : 0 < margin T) (he : Lower (A.ham t) ε)
    {v : States I K → ℝ} (hv : A.ham t *ᵥ v = ε • v) : Singlet v := by
  have hz : neutral v = v := by
    funext j
    by_cases hh : v j = 0
    · simp [neutral,hh]
    have hh' := gap_vector ht hT hm.le he hv j hh
    have hc : singleSpin j = 0 := by
      by_contra hq
      linarith only [hh',mul_pos hm (abs_pos.mpr hq)]
    simp [neutral,hc]
  exact hz ▸ low_singlet ht hT hm.le he hv (by linarith)

def levels (t : ℝ) : Set ℝ :=
  {x | ∃ K i, level ((G K).ham_sym t) i = x}

theorem lower_global {ω : ℝ} (hw : 0 < ω) (hw' : ∀ K, (G K).ω = ω) (t : ℝ) :
    BddBelow (levels G t) := by
  refine ⟨-Full.massCap I E ω t 1,?_⟩
  rintro _ ⟨K,i,rfl⟩
  have hh := Full.majorant (G K) (show 0 < (G K).ω by rw [hw']; exact hw)
    (show (0:ℝ) < 1 by norm_num) t
  rw [hw'] at hh
  have hu := (Full.mode_cap ((G K).ham_sym t) i).trans hh
  linarith only [hu,Real.add_one_le_exp (-level ((G K).ham_sym t) i)]

def Floor (H : ∀ K, Sq (States I K)) (y : ℝ) : Prop :=
  (∀ K, Lower (H K) y) ∧
  ∀ δ : ℝ, 0 < δ → ∃ K, ∃ v : States I K → ℝ,
    v ⬝ᵥ v = 1 ∧ Singlet v ∧ v ⬝ᵥ (H K *ᵥ v) < y + δ

theorem floor_exists {ω : ℝ} (hw : 0 < ω) (hw' : ∀ K, (G K).ω = ω)
    (ht : ∀ K, Budget (G K) t T) (hT : 0 ≤ T) (hm : 0 < margin T) :
    Floor (fun K => (G K).ham t) (sInf (levels G t)) := by
  constructor
  · intro K v
    apply rayleigh ((G K).ham_sym t)
    intro i hi
    exact (not_le.mpr hi (csInf_le (lower_global G hw hw' t) ⟨K,i,rfl⟩)).elim
  intro δ hd
  have hn : (levels G t).Nonempty :=
    ⟨_,0,⟨∅, fun _ => 0⟩,rfl⟩
  obtain ⟨_,⟨K,i,rfl⟩,hi⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right _ hd)
  obtain ⟨j,hj⟩ := bottom ((G K).ham_sym t)
  refine ⟨K,mode ((G K).ham_sym t) j,mode_norm ..,finite_singlet (ht K) hT hm hj
    (mode_eigen ((G K).ham_sym t) j),?_⟩
  have hc := hj (mode ((G K).ham_sym t) i)
  rw [mode_norm,mul_one,mode_eigen,dotProduct_smul,mode_norm,smul_eq_mul,mul_one] at hc
  rw [mode_eigen,dotProduct_smul,mode_norm,smul_eq_mul,mul_one]
  exact hc.trans_lt hi

end HHM.Strand
