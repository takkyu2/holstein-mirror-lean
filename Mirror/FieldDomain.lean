module

public import Mirror.TwinTower
public import Mirror.Deform
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Compatibility and trace-class domain of the Peierls Hamiltonian
for every fixed real bond field. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
open scoped Kronecker
namespace HHM.Full
set_option synthInstance.maxSize 8192

open Plaquette.Crystal Tower
variable {n d m : ℕ} {ω r t γ ξ : ℝ}

theorem forward (m : ℕ) (r t ξ : ℝ) (i : Fin n) (x : Grid n d) :
    (tower n d m).MatrixField (fun K => directed m K r t ξ i x) := by
  unfold directed
  refine MatrixField.sum _ _ (fun a _ => MatrixField.sum _ _ (fun b _ =>
    MatrixField.scale _ (moveField r ?_)))
  exact fun h => step_ne i x (congrArg Prod.fst h).symm

def charged (m K : ℕ) (ω r t γ ξ : ℝ) (A : Field n d) :=
  dbl (peierls m K ω r t γ ξ A)

theorem compress_charge (sh : Shape n d m γ ξ) (hw : 0 < ω)
    (r t : ℝ) (A : Field n d) :
    (tower n d m).double.MatrixField (fun K => charged m K ω r t γ ξ A) := by
  have hh (K) : peierls m K ω r t γ ξ A = deformed m K ω r t γ ξ A 1 := by
    simpa only [Complex.ofReal_one,one_smul] using (real_form m K ω r t γ ξ A 1).symm
  simp only [charged,hh,deformed,dbl_sub,dbl_sum,phaseTerm,dbl_add]
  refine (domain sh hw r t).2.1.dbl.minus (MatrixField.sum _ _ fun i _ =>
    MatrixField.sum _ _ fun x _ => ?_)
  have he := forward m r t ξ i x
  exact (he.doubled _).plus (he.tr.doubled _)

theorem field_domain (sh : Shape n d m γ ξ) (hw : 0 < ω)
    (r t : ℝ) (A : Field n d) :
    (tower n d m).double.Domain (fun K => charged m K ω r t γ ξ A) := by
  refine ⟨fun _ => symmetric ..,compress_charge sh hw r t A,fun β hb => ?_⟩
  obtain ⟨B,hB⟩ := (domain sh hw r t).2.2 β hb
  refine ⟨Real.exp (|β| * price m t ξ A 1) * (2*B),fun K => ?_⟩
  have hc := budget m K ω r t γ ξ A (z:=1) norm_one.le
  have he : peierls m K ω r t γ ξ A = deformed m K ω r t γ ξ A 1 := by
    simpa only [Complex.ofReal_one,one_smul] using (real_form m K ω r t γ ξ A 1).symm
  rw [dbl_sub,← he,norm_sub_rev] at hc
  refine (dominate (symmetric ..) (dbl_symm (hermitian ..)) hc β).trans ?_
  rw [dbl_partition_real]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB K) (by norm_num))
    (Real.exp_pos _).le

end HHM.Full
