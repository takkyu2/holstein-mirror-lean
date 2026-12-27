module

public import Mirror.Transform
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The first (near) face transfers an electron from b−1 to b
when p = false. The opposite charge gives the transpose. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Surface Plaquette.Surface.Phase
open scoped Kronecker
namespace HHM.Wind
set_option synthInstance.maxSize 8192

open Test Plaquette.Crystal.Layer
open Flow (length length_pos)
variable {n d : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (a : Fin n) (b : Cycle d) (m K : ℕ) (ω r t γ ξ : ℝ)
    (l : List T) (β δ : ℝ) (w : T → T → ℝ) (j : ℕ)

open Plaquette.Mirror
open Axis (launch endRow foldBox)
set_option maxHeartbeats 650000

def layerHop := ∑ y, directed m K r t ξ a (faceR a b 0 y)

def flow (d : ℕ) (p : Bool) :=
  ∑ y, ∑ q, ∑ i, let A := launch a d m K r t ξ (false,y,q,p,i)
    A ⊗ₖ A

theorem outward (ht : 0 ≤ t) (hx : 0 ≤ ξ) :
    (foldBox a b m K).push (flow a m K r t ξ d false) = layerHop a b m K r t ξ := by
  simp only [flow,layerHop,launch,jet_square ht hx,endRow,Bool.false_eq_true,ite_false,
    map_sum,directed,leg,foldBox,map_smul,moveLR,Axis.sign_at,Axis.left_at,Axis.right_at]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  rw [sum_comm (f:=fun i j => link t ξ a (faceR a b 0 y) i j •
    move K r (faceR a b 0 y,i) (step a (faceR a b 0 y),j))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [(first_cut a b y t ξ i j).1,(first_cut a b y t ξ i j).2]
  simp only [move,Finset.smul_sum,smul_smul,mul_comm]

theorem returning (ht : 0 ≤ t) (hx : 0 ≤ ξ) :
    (foldBox a b m K).push (flow a m K r t ξ d true) = (layerHop a b m K r t ξ)ᵀ := by
  rw [← outward a b m K r t ξ ht hx,← Signed.push_transpose]
  have he (y : Crystal.Slice a d) (q i) :
      (launch a d m K r t ξ (false,y,q,false,i))ᵀ =
      launch a d m K r t ξ (false,y,q,true,i) := by
    cases i <;> simp [launch,jet,leg,transpose_sum]
  simp only [flow,transpose_sum,← kroneckerMap_transpose,he]

theorem split_flow (d : ℕ) (x : ℝ) :
    cross a m K r t ξ (front (d:=d) a m) x - cross a m K r t ξ (front (d:=d) a m) 0 =
      (phase (1/2) x-1) • liftR (flow a m K r t ξ d false) +
      (phase (-(1/2)) x-1) • liftR (flow a m K r t ξ d true) := by
  simp only [cross,Finset.sum_apply,Fintype.sum_prod_type,Fintype.sum_bool,front,ite_true,
    Bool.false_eq_true,ite_false,wave,phase_zero,phase_at_zero,one_smul,
    flow,liftR_add,liftR_sum,smul_add,Finset.smul_sum,sub_smul,flux,electron,sum_add_distrib,sum_sub_distrib]
  abel

end HHM.Wind
