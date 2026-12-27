module

public import Mirror.Vertical
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Reveal a single mark at the left of a compressed Euler factor. At most one of the incident edges needs to be specified. -/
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
variable {E : Type} [Fintype E] (G : System I E K) {t T ε δ : ℝ}

variable {q : ℝ} {s : Finset (Spin I)} {x : Spin I}

def offPart (s : Finset (Spin I)) (x : Spin I) (M : Sq (States I K)) :=
  mask K (insert x s) * M * (1-mark K x) * mask K s

theorem off_entries {v u : States I K} {M : Sq (States I K)}
    (h : offPart s x M v u ≠ 0) :
    insert x s ⊆ flags v ∧ s ⊆ flags u ∧ M v u ≠ 0 := by
  rw [offPart,mask,mask,mul_diagonal,Matrix.mul_sub,Matrix.mul_one,
    Matrix.sub_apply,mark,pin,mul_diagonal,diagonal_mul] at h
  split_ifs at h <;> simp_all

theorem edge_fork (r : ℝ) {i j : I} {b : Bool} (hd : i ≠ j) (hf : Fresh s i) :
    Fork s i j b (offPart s (i,b) (bond K r i j)) := by
  refine ⟨hd,hf,?_⟩
  intro v u hvu
  obtain ⟨hl,hr,hm⟩ := off_entries hvu
  exact ⟨hl,hr,route hd hm (hl (mem_insert_self ..))⟩

theorem off_norm (s : Finset (Spin I)) (x : Spin I) (M : Sq (States I K)) :
    ‖offPart s x M‖ ≤ ‖M‖ := by
  exact (product_le (product_le (product_le (short (mask_proj ..)) le_rfl)
    (short (pin_proj flags x).compl)) (short (mask_proj ..))).trans_eq
    (by simp)

theorem off_zero {M : Sq (States I K)} (hc : Commute (mark K x) M) :
    offPart s x M = 0 := by
  have he := mask_mem (K:=K) (mem_insert_self x s)
  have he' := congrArg Matrix.transpose he
  rw [transpose_mul,(mask_proj ..).symm.eq,
    show (mark K x)ᵀ = mark K x from (pin_proj flags x).symm.eq] at he'
  rw [offPart,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc,hc.symm.eq,
    ← Matrix.mul_assoc,he',sub_self,zero_mul]

theorem reveal (s : Finset (Spin I)) (x : Spin I) :
    mark K x * (vertical G t ε δ T q s).op =
      (vertical G t ε δ T q (insert x s)).op -
      δ • ∑ e ∈ G.starAt x.1, offPart s x (t • G.T e) := by
  let U := advance G t ε δ
  let B := 1 - δ • (G.cut t x.1 - ε • 1)
  have hc : Commute (mark K x) B :=
    (Commute.one_right _).sub_right
      (((mark_cut G t x).sub_right ((Commute.one_right _).smul_right _)).smul_right _)
  have he : U = B - δ • G.incident t x.1 := by
    unfold U B advance System.cut
    module
  have ho : offPart s x U = -(δ • ∑ e ∈ G.starAt x.1, offPart s x (t • G.T e)) := by
    rw [he,show offPart s x (B - δ • G.incident t x.1) =
          offPart s x B - δ • offPart s x (G.incident t x.1) by
          simp only [offPart,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,smul_sub]; abel,
        off_zero hc,zero_sub]
    simp only [System.incident,Finset.smul_sum,offPart,Finset.mul_sum,Finset.sum_mul]
  change mark K x * (mask K s * U * mask K s) =
    mask K (insert x s) * U * mask K (insert x s) - _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← mask_insert,← sub_eq_zero,sub_sub_eq_add_sub]
  rw [offPart,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
    Matrix.mul_assoc (mask K (insert x s) * U),← mask_insert] at ho
  rw [show ∀ a b c : Sq (States I K), a+b-c = a-c+b from by intros; abel,ho,neg_add_cancel]

theorem reveal_cost {A D : Sq (States I K)} {u : ℝ} (hu : 0 ≤ u)
    (hf : Fresh s x.1)
    (hp : ∀ a, Passive flags polarity a →
      ‖A * a.op * D‖ ≤ u * a.cost)
    (h : Budget G t T) :
    ‖A * (∑ e ∈ G.starAt x.1, offPart s x (t • G.T e)) * D‖ ≤ u * (8*T) := by
  simp only [Finset.mul_sum,Finset.sum_mul]
  have he (e : E) (ha : e ∈ G.starAt x.1) :
      ‖A * offPart s x (t • G.T e) * D‖ ≤ u * (2 * (4*|t * G.weight e|)) := by
    have hn := (off_norm s x (t • G.T e)).trans (edge_price G t e)
    obtain ⟨i,b⟩ := x
    suffices ∃ j, Fork s i j b (offPart s (i,b) (t • G.T e)) by
      obtain ⟨j,hj⟩ := this
      exact hj.pay hn A D u hu (fun B l r h' => hp ⟨B,l,r,4*|t*G.weight e|,reserve l r⟩ h')
    have hh (y : I) (hy : i ≠ y) (a : ℝ) :
        Fork s i y b (offPart s (i,b) (a • bond K G.r i y)) := by
      refine ⟨hy,hf,?_⟩
      intro v w h'
      obtain ⟨hl,hr,hm⟩ := off_entries h'
      rw [Matrix.smul_apply,smul_eq_mul] at hm
      exact ⟨hl,hr,route hy (right_ne_zero_of_mul hm) (hl (mem_insert_self ..))⟩
    change e ∈ G.starAt i at ha
    rw [Net.in_star,Net.at_end] at ha
    rw [System.T,Net.T,smul_smul]
    rcases ha with rfl|rfl
    · exact ⟨_,hh _ (G.diff e) _⟩
    rw [bond_swap]; exact ⟨_,hh _ (G.diff e).symm _⟩
  refine (norm_sum_le _ _).trans ((sum_le_sum he).trans ?_)
  rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (by linarith only [h x.1]) hu

end HHM.Strand
