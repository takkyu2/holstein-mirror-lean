module

public import Mirror.ColumnLimit
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The spin ladder changes only the electronic column, so each restriction of a singlet is a singlet. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open scoped Kronecker
open Filter Topology HHM.Full Plaquette.Lattice.Time
namespace HHM.Strand.Cut
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


variable {I : Type} [Fintype I] [DecidableEq I] {k l : ℕ}

theorem ladder_field (b : Bool) :
    (fockTower I).MatrixField (fun k => ladder I k b) := by
  simp only [ladder,turn_hop]
  exact Tower.MatrixField.sum univ
    (fun k i => hop order (i,b) (i,!b) ⊗ₖ (1 : Sq (Baths I k))) (fun _ _ => Full.static _)

theorem ladder_zero (b : Bool) (i j : States I k) (h : i.2 ≠ j.2) :
    ladder I k b i j = 0 := by
  obtain ⟨s,z⟩ := i
  obtain ⟨t,w⟩ := j
  have hh : z ≠ w := h
  simp only [ladder,turn_hop,Matrix.sum_apply,kronecker_apply,Matrix.one_apply,ite_eq_right hh,
    mul_zero,sum_const_zero]

theorem restrict_spin (h : k ≤ l) {v : States I l → ℝ} (hv : Singlet v) :
    Singlet (v ∘ (fockTower I).more h) := by
  intro b
  have hd : ((ladder I l b) *ᵥ rest ((fockTower I).more h) v) ∘ (fockTower I).more h = 0 := by
    apply drop_rest
    intro i j hj
    apply ladder_zero
    intro he
    exact hj ⟨(j.1,i.2),Prod.ext rfl he⟩
  have hc := corner ((fockTower I).more h) (ladder_field b h)
    ((hv b).trans (zero_smul ℝ v).symm)
  rwa [hd,zero_smul,sub_zero,neg_zero] at hc

theorem selected_spin {U : Filter ℕ} [U.NeBot] (hu : U ≤ atTop)
    {v : ∀ l, States I l → ℝ} (hv : ∀ l, Singlet (v l)) {w : States I k → ℝ}
    (hw : Tendsto (projected (fockTower I) v k) U (𝓝 w)) : Singlet w := by
  intro b
  refine tendsto_nhds_unique (matrix_limit hw _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [(eventually_ge_atTop k).filter_mono hu] with l hl
  rw [projected_eq _ _ hl]
  exact (restrict_spin hl (hv l) b).symm

end HHM.Strand.Cut
