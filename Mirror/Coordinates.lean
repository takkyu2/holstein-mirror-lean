module

public import Mirror.Points
public import Mirror.Condensate
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Fock-space two-point functions at a prescribed lattice displacement. The sole normalization is the one-site oscillator overlap squared. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Mirror Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open Filter Topology
namespace HHM.Ground
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r g γ ξ β : ℝ}

open Full Tower

def physical (d : ℕ) (ω r g γ ξ β : ℝ) (a b : Fin m) (z : Point n) : ℝ :=
  let U := boltz n d m ω r g γ ξ (β/2)
  let T := tower n d m
  inner ℝ (T.times (fun k => HHM.pair k r (0,a)) U)
    (T.times (fun k => HHM.pair k r (red d z,b)) U) / ‖U‖^2

def quadrature (d : ℕ) (ω r g γ ξ β : ℝ) (a b : Fin m) (z : Point n) : ℝ :=
  let U := boltz n d m ω r g γ ξ (β/2)
  let T := tower n d m
  inner ℝ (T.times (fun k => Atom.bare k r (0,a)) U)
    (T.times (fun k => Atom.bare k r (red d z,b)) U) / ‖U‖^2 / Atom.franck r ^ 2

abbrev sectionCorr (d K : ℕ) (ω r g γ ξ β : ℝ) (a b : Fin m) (z : Point n) :=
  Cells.obs n d m K ω r g γ ξ β a b 0 (red d z)

theorem mark_pair (r : ℝ) (i : Site n d m) :
    (tower n d m).Observable (fun k => HHM.pair k r i) :=
  ⟨pairField r i,1,fun _ => pair_short ..⟩

theorem mark_real (r : ℝ) (i : Site n d m) :
    (tower n d m).Observable (fun k => Atom.bare k r i) :=
  ⟨MatrixField.scale _ (((pairField r i).tr).plus (pairField r i)),1,fun _ => Atom.bare_norm ..⟩

theorem to_full (sh : Shape n d m γ ξ) (hw : 0 < ω) (hb : 0 < β) (r g : ℝ)
    (a b : Fin m) (z : Point n) :
    Tendsto (fun k => sectionCorr d k ω r g γ ξ β a b z)
      atTop (𝓝 (quadrature d ω r g γ ξ β a b z)) := by
  have he := (domain sh hw r g).pairing hb (mark_real r (0,a)) (mark_real r (red d z,b))
  simp only [Atom.bare_sym] at he
  exact he.div_const _

theorem true_pair (sh : Shape n d m γ ξ) (hw : 1 ≤ ω) (hb : 0 < β) (r g : ℝ)
    (a b : Fin m) {z : Point n} (hz : red d z ≠ 0) :
    physical d ω r g γ ξ β a b z =
    2*Atom.franck r ^ 2 * quadrature d ω r g γ ξ β a b z := by
  have hp : 0 < ω := by linarith
  refine tendsto_nhds_unique ((domain sh hp r g).pairing hb
    (mark_pair r (0,a)) (mark_pair r (red d z,b))) ?_
  refine ((to_full sh hp hb r g a b z).const_mul (2*Atom.franck r ^ 2)).congr' ?_
  refine Eventually.of_forall fun k => ?_
  have he : (0,a) ≠ (red d z,b) := fun h => hz (congrArg Prod.fst h.symm)
  have hh := Atom.pair_corr (Cells.crystal sh k r hw) g β r he
  rw [HHM.System.avg,Cells.crystal_ham] at hh
  change 2*Atom.franck r ^ 2 * sectionCorr d k ω r g γ ξ β a b z = _
  rw [sectionCorr,Cells.obs,mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _
    (Atom.franck_pos r).ne')]
  exact hh.symm

theorem quadrature_cap (sh : Shape n d m γ ξ) (hw : 0 < ω) (hb : 0 < β) (r g : ℝ)
    (a b : Fin m) (z : Point n) :
    |quadrature d ω r g γ ξ β a b z| ≤ 1 / Atom.franck r ^ 2 := by
  apply le_of_tendsto (to_full sh hw hb r g a b z).abs
  refine Eventually.of_forall fun k => ?_
  rw [sectionCorr,Cells.obs,abs_div,abs_of_nonneg (sq_nonneg (Atom.franck r))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact ((Time.law (hermitian n d m k ω r g γ ξ) β).bound _).trans
    ((product_le (Atom.bare_norm ..) (Atom.bare_norm ..)).trans (by norm_num))

end HHM.Ground
