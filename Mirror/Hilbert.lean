module

public import Plaquette.TwoPoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The ambient real Hilbert space of square-summable kernels. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
namespace HHM.Full

abbrev Wave (Ω : Type) := lp (fun _ : Ω => ℝ) 2
abbrev HS (Ω : Type) := Wave (Ω × Ω)

section
variable {Ω : Type} [DecidableEq Ω] {I J : Type} [Fintype I] [Fintype J]

def put (e : I ↪ Ω) (A : Sq I) : HS Ω :=
  ∑ i, ∑ j, lp.single 2 (e i,e j) (A i j)

def clip (e : I ↪ Ω) (u : HS Ω) : Sq I := Matrix.of fun i j => u (e i,e j)

theorem real_dot (a b : ℝ) : inner ℝ a b = a*b := mul_comm b a

theorem against (e : I ↪ Ω) (A : Sq I) (u : HS Ω) :
    inner ℝ (put e A) u = (Aᵀ * clip e u).trace := by
  simp only [put,sum_inner,lp.inner_single_left,real_dot,trace,diag_apply,
    Matrix.mul_apply,transpose_apply,clip,Matrix.of_apply]
  rw [sum_comm]

theorem put_at (e : I ↪ Ω) (A : Sq I) (i j : I) :
    (put e A) (e i,e j) = A i j := by
  classical
  simp only [put,lp.coeFn_sum,Finset.sum_apply,lp.single_apply,Pi.single_apply,
    Prod.mk.injEq,EmbeddingLike.apply_eq_iff_eq]
  rw [sum_eq_single i]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  simp

theorem cut_put (e : I ↪ Ω) (A : Sq I) : clip e (put e A) = A := by
  ext i j
  exact put_at e A i j

theorem put_norm (e : I ↪ Ω) (A : Sq I) :
    ‖put e A‖^2 = (Aᵀ*A).trace := by rw [← real_inner_self_eq_norm_sq,against,cut_put]

theorem put_nested (e : I ↪ Ω) (f : J ↪ Ω) (a : I ↪ J) (he : ∀ i, f (a i) = e i)
    (A : Sq I) (B : Sq J) :
    inner ℝ (put e A) (put f B) = (Aᵀ * B.submatrix a a).trace := by
  rw [against]
  have ht : clip e (put f B) = B.submatrix a a := by
    ext i j
    simp only [clip,Matrix.of_apply,submatrix_apply,← he,put_at]
  rw [ht]

theorem put_sub (e : I ↪ Ω) (A B : Sq I) :
    put e (A-B) = put e A - put e B := by
  simp only [put,Matrix.sub_apply,lp.single_sub,sum_sub_distrib]

omit [DecidableEq Ω] in
theorem hs_sum (u : HS Ω) : HasSum (fun z => u z ^ 2) (‖u‖^2) := by
  simpa only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs] using
    lp.hasSum_inner (𝕜:=ℝ) u u

end
end HHM.Full
