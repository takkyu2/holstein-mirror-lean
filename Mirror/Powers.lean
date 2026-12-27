module

public import Mirror.Reveal
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The cost bound for a matrix row of every power of the Euler kernel. -/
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

variable {E : Type} [Fintype E] {G : System I E K} {t T ε δ q : ℝ}

theorem valid_mark (a) (ha : valid G t ε δ T q a) (x : Spin I) (hx : x ∈ a.left) :
    pin flags x * a.op = a.op := by
  rcases ha with h|⟨s,rfl⟩
  · exact h.left x hx
  change x ∈ s at hx
  simp only [vertical,← Matrix.mul_assoc,← show mark K x = pin flags x from rfl,mask_mem hx]

namespace Mesh
variable (h : Mesh G t ε δ T q)
include h

theorem showL (a) (ha : valid G t ε δ T q a) (x : Spin I) (hx : x ∉ a.left) :
    Test (valid G t ε δ T q) a.fuel (pin flags x * a.op) a.cost := by
  rcases ha with h'|⟨s,rfl⟩
  · exact h'.refineL (fun _ hp => Or.inl hp) x hx
  change x ∉ s at hx
  by_cases hf : Fresh s x.1
  · intro A D u hu hh
    have hp (b : Piece (Spin I) (States I K)) (hb : Passive flags polarity b) :
        ‖A * b.op * D‖ ≤ u * b.cost := by
      apply hh _ (Or.inl hb)
      have := card_le_univ s
      simp only [hb.rank,reserve,vertical]
      omega
    have hl := reveal_cost G (A:=A) (D:=D) hu hf hp h.cost
    have hv : (vertical G t ε δ T q (insert x s)).fuel < (vertical G t ε δ T q s).fuel := by
      have := card_le_univ s
      simp only [vertical,card_insert_of_notMem hx]; omega
    have hr := hh _ (Or.inr ⟨_,rfl⟩) hv
    rw [show pin flags x = mark K x from rfl,reveal,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.smul_mul]
    refine (norm_sub_le ..).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.step]
    refine (add_le_add hr (mul_le_mul_of_nonneg_left hl h.step.le)).trans_eq ?_
    simp only [vertical,chargeCost,card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
    ring
  have hz : pin flags x * (vertical G t ε δ T q s).op = 0 := by
    change mark K x * (mask K s * _ * _) = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← mask_insert,mask_dead hx hf,zero_mul,zero_mul]
  rw [hz]; exact zero_test (h.nonneg s)

theorem rules : Rules (pin (flags (I:=I) (K:=K))) polarity q (valid G t ε δ T q) where
  pos := by
    rintro a (ha|⟨s,rfl⟩)
    · exact (norm_nonneg _).trans ha.bound
    exact h.nonneg s
  balance := by
    rintro a (ha|⟨s,rfl⟩)
    · exact ha.balance
    rfl
  bound := by
    rintro a (ha|⟨s,rfl⟩) he
    · exact ha.bound
    exact h.vertical_bound s he
  hasL := valid_mark
  hasR := by
    intro a ha x hx
    have hh := congrArg Matrix.transpose (valid_mark _ (valid_tr a ha) x hx)
    simpa only [flipPiece,transpose_mul,transpose_transpose,(pin_proj flags x).symm.eq] using hh
  addL := h.showL
  addR := by
    intro a ha x hx
    have hh := (h.showL _ (valid_tr a ha) x hx).tr valid_tr
    simpa only [flipPiece,transpose_mul,transpose_transpose,(pin_proj flags x).symm.eq] using hh

theorem powers (v : States I K) (hv : singleSpin v = q) (n : ℕ) :
    ‖(single v v (1 : ℝ)) * (advance G t ε δ)^n‖ ≤ (1-δ*(margin T*|q|))^n := by
  let a := vertical G t ε δ T q ∅
  let l := List.replicate n a
  have hl : legal (valid G t ε δ T q) l := by
    intro b hb
    have he := (List.mem_replicate.mp hb).2
    subst b
    exact Or.inr ⟨_,rfl⟩
  have ha : Projection (single v v (1:ℝ)) :=
    ⟨by rw [IsSymm,transpose_single],by rw [single_mul_single_same,one_mul]⟩
  have hp (x) (hx : x ∈ flags v) : single v v (1:ℝ) * pin flags x = single v v 1 := by
    ext i j
    by_cases hj : j = v
    · simp [pin,hj,hx]
    simp [pin,Ne.symm hj]
  have hz (x) (hx : x ∉ flags v) : single v v (1:ℝ) * pin flags x = 0 := by
    ext i j
    by_cases hj : j = v
    · simp [pin,hj,hx]
    simp [pin,Ne.symm hj]
  have hh := product_bound h.rules (flags v) hv _ (short ha) hp hz l hl
  simpa [l,a,value,price,vertical,mask_empty,chargeCost] using hh

end Mesh
end HHM.Strand
