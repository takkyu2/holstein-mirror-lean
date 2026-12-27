module

public import Mirror.Join
import Mathlib.Tactic.Module

/-! Split the Gibbs generator into the two interiors and two seams.
A cut has arbitrary axial origin and any normal. -/
@[expose] public section
noncomputable section
open Finset Matrix Plaquette Plaquette.Tensor Plaquette.Mirror Plaquette.Crystal
open scoped Kronecker
namespace HHM
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
variable {n d m : ℕ}

namespace Axis
variable (i : Fin n)

abbrev Half (d m : ℕ) := Row d (Slice i d × Fin m)

def signs (d m : ℕ) : Signs (Half i d m) :=
  ⟨fun p => faceSign i p.1 p.2.1,fun p => face_square i p.1 p.2.1⟩

variable (o : Cycle d) (m K : ℕ) (ω r t γ ξ : ℝ)
abbrev leftHalf := putL (layout i (Fin m) o) (signs i d m) K
abbrev rightHalf := putR (layout i (Fin m) o) (signs i d m) K
abbrev foldBox := assemble (layout i (Fin m) o) (signs i d m) K

theorem left_at (j : Fin (d+1)) (y : Slice i d) (a : Fin m) :
    L (layout i (Fin m) o) (j,y,a) = (faceL i o j y,a) := rfl
theorem right_at (j : Fin (d+1)) (y : Slice i d) (a : Fin m) :
    R (layout i (Fin m) o) (j,y,a) = (faceR i o j y,a) := rfl
theorem sign_at (j : Fin (d+1)) (y : Slice i d) (a : Fin m) :
    (signs i d m).val (j,y,a) = faceSign i j y := rfl

def room (j : Fin (d+1)) (y : Slice i d) : Sq (States (Half i d m) K) :=
  ∑ a, (siteHam K ω (j,y,a) -
    ∑ b, (inside t γ (faceL i o j y) a b / 2) • bond K r (j,y,a) (j,y,b))

def side (k : Trans i) (j : Fin (d+1)) (y : Slice i d) : Sq (States (Half i d m) K) :=
  ∑ a, ∑ b, link t ξ k.val (faceL i o j y) a b • bond K r (j,y,a) (j,step k y,b)

def forward (j : Fin d) (y : Slice i d) : Sq (States (Half i d m) K) :=
  ∑ a, ∑ b, link t ξ i (faceL i o j.castSucc y) a b • bond K r (j.castSucc,y,a) (j.succ,y,b)

/-- The minus of the Hamiltonian in the left half. -/
def interior : Sq (States (Half i d m) K) :=
  (∑ k, ∑ j, ∑ y, side i o m K r t ξ k j y) +
    (∑ j, ∑ y, forward i o m K r t ξ j y) -
    ∑ j, ∑ y, room i o m K ω r t γ j y

theorem faceL_side (k : Trans i) (j : Fin (d+1)) (y : Slice i d) :
    step k.val (faceL i o j y) = faceL i o j (step k y) := across _ _ _ _
theorem faceR_side (k : Trans i) (j : Fin (d+1)) (y : Slice i d) :
    step k.val (faceR i o j y) = faceR i o j (step k y) := across _ _ _ _
theorem faceL_along (j : Fin d) (y : Slice i d) :
    step i (faceL i o j.castSucc y) = faceL i o j.succ y := by rw [faceL,along,next_ahead,faceL]
theorem faceR_along (j : Fin d) (y : Slice i d) :
    step i (faceR i o j.succ y) = faceR i o j.castSucc y := by rw [faceR,along,next_back,faceR]

theorem left_room (j : Fin (d+1)) (y : Slice i d) :
    leftHalf i o m K (room i o m K ω r t γ j y) = localSum m K ω r t γ (faceL i o j y) := by
  simp only [room,leftHalf,map_sum,map_sub,map_smul,putL_ham,putL_bond,left_at,localSum]

theorem right_room (j : Fin (d+1)) (y : Slice i d) :
    rightHalf i o m K (room i o m K ω r t γ j y) = localSum m K ω r t γ (faceR i o j y) := by
  simp only [room,rightHalf,map_sum,map_sub,map_smul,putR_ham,right_at,localSum]
  refine sum_congr rfl fun a _ => congrArg (_ - ·) (sum_congr rfl fun b _ => ?_)
  by_cases ha : a = b
  · simp [inside,ha]
  have hn : (j,y,a) ≠ (j,y,b) := by simp [ha]
  rw [putR_bond _ _ _ _ hn,sign_at,sign_at,right_at,right_at,smul_smul]
  congr 1
  have hf := intra_reflect i o j y t γ a b
  rw [show inside t γ (faceR i o j y) b a = inside t γ (faceR i o j y) a b by
    simp [inside,eq_comm]] at hf
  rw [← hf]; ring

theorem left_side (k : Trans i) (j : Fin (d+1)) (y : Slice i d) :
    leftHalf i o m K (side i o m K r t ξ k j y) = links m K r t ξ k.val (faceL i o j y) := by
  simp only [side,leftHalf,map_sum,map_smul,putL_bond,left_at,links,faceL_side]

theorem right_side (k : Trans i) (j : Fin (d+1)) (y : Slice i d) :
    rightHalf i o m K (side i o m K r t ξ k j y) = links m K r t ξ k.val (faceR i o j y) := by
  simp only [side,rightHalf,map_sum,map_smul,links,faceR_side]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have hn : (j,y,a) ≠ (j,step k y,b) := by simp [(step_ne k y).symm]
  rw [putR_bond _ _ _ _ hn,sign_at,sign_at,right_at,right_at,smul_smul,mul_comm,
    lateral_reflect]

theorem left_forward (j : Fin d) (y : Slice i d) :
    leftHalf i o m K (forward i o m K r t ξ j y) = links m K r t ξ i (faceL i o j.castSucc y) := by
  simp only [forward,leftHalf,map_sum,map_smul,putL_bond,left_at,links,faceL_along]

theorem right_forward (j : Fin d) (y : Slice i d) :
    rightHalf i o m K (forward i o m K r t ξ j y) = links m K r t ξ i (faceR i o j.succ y) := by
  simp only [forward,rightHalf,map_sum,map_smul,links,faceR_along]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  have hn : (j.castSucc,y,a) ≠ (j.succ,y,b) := fun h => by
    have hh := congrArg (fun z => z.1.val) h; simp at hh
  rw [putR_bond _ _ _ _ hn,sign_at,sign_at,right_at,right_at,smul_smul,mul_comm,
    axial_reflect,bond_swap]


def seam (z : Bool) (y : Slice i d) : Sq (States (Site n d m) K) :=
  links m K r t ξ i (if z then faceL i o (Fin.last d) y else faceR i o 0 y)

theorem separate_box :
    leftHalf i o m K (interior i o m K ω r t γ ξ) +
    rightHalf i o m K (interior i o m K ω r t γ ξ) +
      (∑ z, ∑ y, seam i o m K r t ξ z y) = -ham n d m K ω r t γ ξ := by
  simp only [interior,map_sub,map_add,map_sum,left_room,right_room,left_side,right_side,
    left_forward,right_forward,ham]
  rw [split_axis i (fun k => ∑ x, links m K r t ξ k x),split_grid i o (localSum m K ω r t γ),
    split_grid i o (links m K r t ξ i)]
  have ht (k : Trans i) := split_grid i o (links m K r t ξ k.val)
  simp only [fun k => ht k,Finset.sum_add_distrib]
  rw [Fin.sum_univ_castSucc (fun j => ∑ y, links m K r t ξ i (cell i (ahead o j) y)),
    Fin.sum_univ_succ (fun j => ∑ y, links m K r t ξ i (cell i (back o j) y))]
  simp only [Fintype.sum_bool,seam,faceL,faceR,ite_true,Bool.false_eq_true,ite_false]
  abel

end Axis
end HHM
