module

public import Mirror.KernelSum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Continuous evaluation of rows and columns and the infinite dot product. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
namespace HHM.Full

variable {Ω : Type} (e : Ω ↪ Ω × Ω)

def sliceL : HS Ω →ₗ[ℝ] Wave Ω where
  toFun u := ⟨fun z => u (e z), (memℓp_gen_iff (by norm_num)).mpr
    (((memℓp_gen_iff (by norm_num)).mp u.property).comp_injective e.injective)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem slice_short (u : HS Ω) : ‖sliceL e u‖ ≤ ‖u‖ := by
  refine lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _) fun s => ?_
  have he := lp.sum_rpow_le_norm_rpow (by norm_num) u (s.map e)
  rw [sum_map] at he
  exact he

def extract : HS Ω →L[ℝ] Wave Ω :=
  (sliceL e).mkContinuous 1 (fun u => by rw [one_mul]; exact slice_short e u)

def rowVec (x : Ω) := extract (Ω:=Ω) ⟨fun z => (x,z),fun _ _ he => congrArg Prod.snd he⟩
def colVec (x : Ω) := extract (Ω:=Ω) ⟨fun z => (z,x),fun _ _ he => congrArg Prod.fst he⟩

theorem dot_eq (x y : Ω) (u v : HS Ω) :
    HasSum (fun z => u (x,z) * v (z,y))
      (inner ℝ (rowVec x u) (colVec y v)) := by
  have hs := lp.hasSum_inner (𝕜:=ℝ) (rowVec x u) (colVec y v)
  simp only [real_dot] at hs
  exact hs

theorem finite_dot [DecidableEq Ω] {I : Type} [Fintype I] (f : I ↪ Ω)
    (i j : I) (A B : Sq I) :
    inner ℝ (rowVec (f i) (put f A)) (colVec (f j) (put f B)) = (A * B) i j := by
  have hh := (dot_eq (f i) (f j) (put f A) (put f B)).tsum_eq.symm
  rw [hh,tsum_eq_sum (s:=univ.map f)]
  · rw [sum_map,Matrix.mul_apply]
    simp only [put_at]
  intro x hx
  rw [put_zero_row f B (x:=x) (fun a he => hx (mem_map.mpr ⟨a,mem_univ _,he.symm⟩)),mul_zero]

end HHM.Full
