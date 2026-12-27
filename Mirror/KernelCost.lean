module

public import Mirror.KernelCar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! The second-order reflection inequality for time-smeared electron pairs. Its cost is that of the transmitted modes alone. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


variable {C α : Type} [Fintype C] [DecidableEq C]

variable {κ : Type} [Fintype κ] [DecidableEq κ]


variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
variable {B : Type} [DecidableEq B] [Fintype B] {x y : J → B}
open HHM

structure MatrixSignals (l : List α) (f : J → Bool → Signal C α)
    (x y : J → B) (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  unique : ∀ i j, x i = x j → y i = y j → i = j
  cross : ∀ i j, metric l (f i false) (f j true) = 0
  sameL : ∀ i j, metric l (f i false) (f j false) = hit x d i j
  sameR : ∀ i j, metric l (f i true) (f j true) = hit y d i j

variable {l : List α} {f : J → Bool → Signal C α} {d : ℝ}

omit [Fintype J] [Fintype B] [DecidableEq J] in
theorem MatrixSignals.algebra (h : MatrixSignals l f x y d) {n : ℕ} (hn : 0 < n) :
    Slots (fun i => linear l n (f i false)) (fun i => linear l n (f i true)) x y d := by
  refine ⟨h.nonneg,h.unique,?_,?_,?_⟩ <;> intros <;>
    simp only [linear_pair l hn,h.cross,h.sameL,h.sameR,zero_smul]

omit [DecidableEq J]
namespace Slice
variable {a : Slice C κ α} {P : Sq κ} {p : J → I} {u v h : I → ℝ} {w : J → ℝ}
    {D : I → Duo κ α}

theorem across_matrix_n (u v : I → ℝ) (hs : SameSum p h w)
    (hf : ∀ j, Coupled a (f j) (D (p j))) (hm : MatrixSignals l f x y d) {n : ℕ} (hn : 0 < n) :
    (a.fullGerm l D (u+h) n).gram (a.fullGerm l D (v-h) n) ≤
      ((a.fullGerm l D u n).gram (a.fullGerm l D u n) +
       (a.fullGerm l D v n).gram (a.fullGerm l D v n))/2 +
        (∑ j, w j ^ 2 * d^2) * (a.vacuum l n ⬝ᵥ a.vacuum l n) := by
  have hr := represents (v := a.vacuum l n) (X := fun i => a.singleV l (D i) n)
    (B := fun i j => a.doubleV l (D i) (D j) n) hs (fun j => pairOp l n (f j))
    (fun j => ((hf j).single l n).symm) (fun j i => ((hf j).first l n (D i)).symm)
  have hh := fun i j => a.doubleV_sym l (D i) (D j) n
  unfold fullGerm
  rw [sub_eq_add_neg,hr.shift hh,hr.neg.shift hh]
  exact Germ.reflect (a.fullGerm l D u n) (a.fullGerm l D v n) rfl _ ((hm.algebra hn).upper w)

theorem across_matrix [Nonempty κ] (u v : I → ℝ) (hg : Graded a P) (hd : ∀ i, OddD P (D i))
    (hs : SameSum p h w) (hf : ∀ j, Coupled a (f j) (D (p j))) (hm : MatrixSignals l f x y d) :
    a.responseForm l D (u+h) (v-h) P ≤
      (a.responseForm l D u u P + a.responseForm l D v v P)/2 +
      (∑ j, w j ^ 2 * d^2) * blank a.rate l := by
  have he (x y) := a.converge_gram l D x y P hg hd
  refine le_of_tendsto_of_tendsto (he _ _) ((((he u u).add (he v v)).div_const 2).add
    ((a.vacuum_limit l P hg).const_mul (∑ j, w j ^ 2 * d^2))) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact across_matrix_n u v hs hf hm hn

end Slice

end Surface
end Plaquette
