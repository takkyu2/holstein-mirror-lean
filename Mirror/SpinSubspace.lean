module

public import Mirror.Ladder
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The neutral weight by itself does not specify a spin singlet. Control its image under both ladder operators. -/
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

def Singlet (v : States I K → ℝ) : Prop := ∀ b, ladder I K b *ᵥ v = 0

def IntegerSpin (v : States I K → ℝ) : Prop :=
  (∀ j, v j ≠ 0 → Even j.1.card) ∧ ∀ w, Singlet w → w ⬝ᵥ v = 0

theorem neutral_single {v : States I K → ℝ} (h : Singlet v)
    (j : States I K) (hv : v j ≠ 0) : singleSpin j = 0 := by
  have hh : diagonal singleSpin *ᵥ v = 0 := by
    rw [← bracket_ladder,lie,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,h,h,
      mulVec_zero,mulVec_zero,sub_zero]
  have hj := congrFun hh j
  rw [mulVec_diagonal] at hj
  exact (mul_eq_zero.mp hj).resolve_right hv

open scoped Classical in
def neutral (v : States I K → ℝ) (j : States I K) := if singleSpin j = 0 then v j else 0

theorem shift_entry {b : Bool} (i j : States I K) (h : ladder I K b i j ≠ 0) :
    singleSpin i - singleSpin j = if b then (-2:ℝ) else 2 := by
  have he := congrFun (congrFun (shift_ladder (I:=I) K b) i) j
  rw [lie,Matrix.sub_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul] at he
  apply mul_right_cancel₀ h
  rw [sub_mul,mul_comm (singleSpin j)]
  exact he

theorem shift_sector (v : States I K → ℝ) (i : States I K) (b : Bool) :
    (ladder I K b *ᵥ neutral v) i =
      if singleSpin i = (if b then (-2:ℝ) else 2) then (ladder I K b *ᵥ v) i else 0 := by
  let c : ℝ := if b then -2 else 2
  by_cases hi : singleSpin i = c
  · rw [ite_eq_left hi]
    refine sum_congr rfl fun j _ => ?_
    by_cases hz : ladder I K b i j = 0
    · simp [hz]
    have hh : singleSpin i - singleSpin j = c := shift_entry i j hz
    simp [neutral,show singleSpin j = 0 by linarith only [hh,hi]]
  rw [ite_eq_right hi]
  apply sum_eq_zero
  intro j _
  by_cases hz : ladder I K b i j = 0
  · simp [hz]
  have hh : singleSpin i - singleSpin j = c := shift_entry i j hz
  simp [neutral,show singleSpin j ≠ 0 by intro h; apply hi; linarith only [hh,h]]

variable {E : Type} [Fintype E] {G : System I E K} {t T ε : ℝ}

theorem low_singlet (ht : Budget G t T) (hT : 0 ≤ T) (hm : 0 ≤ margin T)
    (he : Lower (G.ham t) ε) {v : States I K → ℝ} {y : ℝ}
    (hv : G.ham t *ᵥ v = y • v) (hy : y < ε + margin T * 2) :
    Singlet (neutral v) := by
  intro b
  funext i
  rw [shift_sector,Pi.zero_apply]
  by_cases hi : singleSpin i = (if b then (-2:ℝ) else 2)
  · rw [ite_eq_left hi]
    by_contra h
    have h' : G.ham t *ᵥ (ladder I K b *ᵥ v) = y • (ladder I K b *ᵥ v) := by
      rw [mulVec_mulVec,← (invariant G t b).eq,← mulVec_mulVec,hv,mulVec_smul]
    have hn := gap_vector ht hT hm he h' i h
    rw [hi,show |if b then (-2:ℝ) else 2| = 2 by split <;> norm_num] at hn
    exact not_le.mpr hy hn
  rw [ite_eq_right hi]

theorem integer_cost (ht : Budget G t T) (hT : 0 ≤ T) (hm : 0 ≤ margin T)
    (he : Lower (G.ham t) ε) {v : States I K → ℝ} (hv : IntegerSpin v) :
    (ε + margin T * 2) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (G.ham t *ᵥ v) := by
  apply rayleigh (G.ham_sym t)
  intro i hi
  have hc := mode_eigen (G.ham_sym t) i
  refine Eq.trans ?_ (hv.2 _ (low_singlet ht hT hm he hc hi))
  refine sum_congr rfl fun j _ => ?_
  by_cases h : singleSpin j = 0
  · simp [neutral,h]
  by_cases hz : v j = 0
  · simp [hz]
  by_cases ha : mode (G.ham_sym t) i j = 0
  · simp [ha,neutral,h]
  exact (not_le.mpr hi ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (even_cost j (hv.1 j hz) h) hm)).trans
      (gap_vector ht hT hm he hc j ha))).elim

end HHM.Strand
