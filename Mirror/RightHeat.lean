module

public import Mirror.Families
public import Mirror.LinearField
public import Mirror.Local
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The ambient Hilbert–Schmidt norm controls right multiplication by a fixed kernel. Transposition lets us use the strong left action already available. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
namespace HHM.Full.Tower
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {M : ℕ → Type} {Ω : Type} {T : Tower M Ω}
  [DecidableEq Ω] [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
    {A B H : ∀ k, Sq (M k)} {k l n : ℕ} {C : ℝ}

section
variable {I : Type} [Fintype I] [DecidableEq I] (e : I ↪ Ω)

omit [DecidableEq I] in
theorem put_inner_tr (X : Sq I) {J : Type} [Fintype J] (f : J ↪ Ω) (Y : Sq J) :
    inner ℝ (put e Xᵀ) (put f Yᵀ) = inner ℝ (put e X) (put f Y) := by
  have hf : clip e (put f Yᵀ) = (clip e (put f Y))ᵀ := by
    ext i j
    simp only [clip,put,Matrix.of_apply,transpose_apply,lp.coeFn_sum,Finset.sum_apply,
      lp.single_apply,Pi.single_apply,Prod.mk.injEq]
    rw [sum_comm]
    simp only [and_comm]
  rw [against,against,hf,transpose_transpose,← trace_transpose (X * _),transpose_mul,
    transpose_transpose,trace_mul_comm]

omit [DecidableEq I] in
theorem put_dist_tr (X : Sq I) {J : Type} [Fintype J] (f : J ↪ Ω) (Y : Sq J) :
    dist (put e Xᵀ) (put f Yᵀ) = dist (put e X) (put f Y) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm,← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,put_inner_tr]

theorem put_bound (X : Sq I) : ‖X‖ ≤ ‖put e X‖ := by
  apply matrix_cap _ (norm_nonneg _)
  intro v
  rw [put_norm,trace_mul_comm,trace,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  simp only [mulVec,dotProduct,diag_apply,Matrix.mul_apply,transpose_apply,← sq]
  exact sum_mul_sq_le_sq_mul_sq univ _ _

end

omit [DecidableEq Ω] [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)] in
theorem clip_field (T : Tower M Ω) (u : HS Ω) :
    T.MatrixField (fun k => clip (T.loc k) u) := by
  intro i j h; ext
  simp only [clip,submatrix_apply,Matrix.of_apply,T.agree]

theorem right_heat (h : T.Domain H) {t : ℝ} (ht : 0 < t) (u : HS Ω) :
    CauchySeq fun i => actHS (T.loc i) (heat (H i) t) u := by
  have ha : T.Observable (fun i => (clip (T.loc i) u)ᵀ) :=
    ⟨(clip_field T u).tr,‖u‖,fun i => (norm_tr _).le.trans
      ((put_bound (T.loc i) _).trans (clip_norm ..))⟩
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (ha.mark h ht).cauchySeq ε he
  refine ⟨N,fun i hi j hj => ?_⟩
  rw [actHS,actHS,← put_dist_tr]
  simp only [transpose_mul,heat_tr,(h.1 _).eq]
  exact hN i hi j hj

end HHM.Full.Tower
