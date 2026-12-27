module

public import Mirror.Doubled
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Compression on the real double, with a fixed two-dimensional
factor. Compatibility never uses a product of two compressed kernels. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
open scoped Kronecker
namespace HHM.Full
set_option synthInstance.maxSize 8192

namespace Tower
variable {M : ℕ → Type} {Ω : Type} (T : Tower M Ω)

def double : Tower (fun k => M k × Bool) (Ω × Bool) where
  loc k := (T.loc k).prodMap (Function.Embedding.refl _)
  more h := (T.more h).prodMap (Function.Embedding.refl _)
  agree := by
    rintro k l h ⟨i,j⟩
    exact Prod.ext (T.agree h i) rfl
  cover := by
    rintro ⟨x,b⟩
    obtain ⟨k,j,rfl⟩ := T.cover x
    exact ⟨k,(j,b),rfl⟩

variable {T} {A : ∀ k, Sq (M k)}

theorem MatrixField.doubled (ha : T.MatrixField A) (z : ℂ) :
    T.double.MatrixField (fun k => dbl (z • liftR (A k))) := by
  intro k l h
  ext ⟨i,u⟩ ⟨j,v⟩
  change dbl (z • liftR (A l)) (T.more h i,u) (T.more h j,v) = dbl (z • liftR (A k)) (i,u) (j,v)
  simp only [dbl_scalar,kronecker_apply,T.entries ha h]

theorem MatrixField.dbl (ha : T.MatrixField A) :
    T.double.MatrixField (fun k => Plaquette.dbl (liftR (A k))) := by
  simpa only [one_smul] using ha.doubled 1

theorem MatrixField.minus {B : ∀ k, Sq (M k)} (ha : T.MatrixField A) (hb : T.MatrixField B) :
    T.MatrixField (fun k => A k - B k) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using ha.plus (hb.scale (-1))

end Tower

open scoped ComplexConjugate

theorem tilt_star {I : Type} (M : Sq I) (x : ℝ) :
    (Wind.tilt M x)ᴴ = Wind.tilt M x := by
  ext i j
  simp [Wind.tilt,Mirror.phase,← Complex.exp_conj,neg_mul,add_comm]
  rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]

theorem symmetric {n d : ℕ} (m K : ℕ) (ω r t γ ξ : ℝ) (A : Fin n → Plaquette.Crystal.Grid n d → ℝ) :
    (dbl (peierls m K ω r t γ ξ A)).IsSymm := by
  rw [IsSymm,dbl_star]
  congr 1
  apply neg_injective
  rw [← conjTranspose_neg,Wind.adjust,conjTranspose_add,conjTranspose_neg]
  have he : (liftR (ham n d m K ω r t γ ξ))ᴴ = liftR (ham n d m K ω r t γ ξ) := by
    ext i j
    simpa using congrArg Complex.ofReal (congrFun (congrFun (hermitian n d m K ω r t γ ξ).eq i) j)
  simp only [conjTranspose_sum,tilt_star,he]

end HHM.Full
