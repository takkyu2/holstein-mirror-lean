module

public import Mirror.Entries
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Multiplication by the original infinite observable is an
unconditional sum in the whole Fock basis. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
namespace HHM.Full

theorem sum_product {Ω : Type} {a b : Ω → ℝ} (ha : Summable fun z => a z ^ 2)
    (hb : Summable fun z => b z ^ 2) : Summable fun z => a z * b z := by
  refine Summable.of_norm_bounded (ha.add hb) fun z => ?_
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith only [sq_nonneg (a z+b z),sq_nonneg (a z),sq_nonneg (b z)],
    by nlinarith only [sq_nonneg (a z-b z),sq_nonneg (a z),sq_nonneg (b z)]⟩

theorem sum_col {Ω : Type} (u : HS Ω) (y : Ω) :
    Summable fun z => u (z,y)^2 :=
  (hs_sum u).summable.comp_injective (i:=fun z => (z,y)) (fun _ _ he => congrArg Prod.fst he)

namespace Tower
variable {M : ℕ → Type} {Ω : Type} (T : Tower M Ω)
variable [DecidableEq Ω] [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
    {A B : ∀ k, Sq (M k)} {k l n : ℕ} {C : ℝ}


theorem sum_row (ha : T.MatrixField A) (hb : ∀ k, ‖A k‖ ≤ C) (x : Ω) :
    Summable fun z => T.entry A x z ^ 2 := by
  let δ : HS Ω := lp.single 2 (x,x) 1
  obtain ⟨u,hu⟩ := T.action ha.tr (fun k => (norm_tr _).le.trans (hb k)) δ
  have hh (z : Ω) : u (z,x) = T.entry A x z := by
    apply tendsto_nhds_unique (atLimit hu z x)
    apply tendsto_const_nhds.congr'
    filter_upwards [T.enclosed x,T.enclosed z] with k hx hz
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hz
    simp only [T.entry_loc ha,actHS,put_at,Matrix.mul_apply,transpose_apply,clip,
      of_apply,δ,lp.single_apply,Pi.single_apply,Prod.mk.injEq,EmbeddingLike.apply_eq_iff_eq,
      and_true,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  simpa only [hh] using sum_col u x

theorem product (ha : T.MatrixField A) (hb : ∀ k, ‖A k‖ ≤ C) {u v : HS Ω}
    (hv : Tendsto (fun k => actHS (T.loc k) (A k) u) atTop (𝓝 v)) (x y : Ω) :
    HasSum (fun z => T.entry A x z * u (z,y)) (v (x,y)) := by
  have hs := sum_product (T.sum_row ha hb x) (sum_col u y)
  have ht := hs.hasSum.comp T.allPoints
  have he : (∑' z, T.entry A x z * u (z,y)) = v (x,y) := by
    apply tendsto_nhds_unique ht
    apply (atLimit hv x y).congr'
    filter_upwards [T.enclosed x,T.enclosed y] with k hx hy
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    simp only [Function.comp_def,sum_map,T.entry_loc ha,actHS,put_at,Matrix.mul_apply,
      clip,of_apply]
  rw [← he]
  exact hs.hasSum

end Tower
end HHM.Full
