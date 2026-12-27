module

public import Mirror.Waves
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An elementary Abel transform of the commutator frequencies, with absolute integrability. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped ComplexConjugate
open MeasureTheory
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {H : Sq I} {A B : CM I} {s : ℝ}

def response (η d : ℝ) := d / (d^2+η^2)

variable {η : ℝ}

theorem along_im (η d t : ℝ) :
    (Complex.exp ((-↑η+↑d*Complex.I)*↑t)).im = Real.exp (-η*t)*Real.sin (t*d) := by
  rw [show (-↑η+↑d*Complex.I)*↑t = ↑(-η*t)+↑(t*d)*Complex.I by push_cast; ring,
    Complex.exp_add,← Complex.ofReal_exp,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,Complex.exp_ofReal_mul_I_im]

theorem sine_laplace (hη : 0 < η) (d : ℝ) :
    IntegrableOn (fun t => Real.exp (-η*t)*Real.sin (t*d)) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0:ℝ), Real.exp (-η*t)*Real.sin (t*d)) = response η d := by
  have hh : (-↑η+↑d*Complex.I).re < 0 := by simpa using hη
  have hc := integrableOn_exp_mul_complex_Ioi hh 0
  simp_rw [← along_im]
  refine ⟨hc.integrable.im,?_⟩
  rw [show (∫ t in Set.Ioi (0:ℝ), (Complex.exp ((-↑η+↑d*Complex.I)*↑t)).im) =
       (∫ t in Set.Ioi (0:ℝ), Complex.exp ((-↑η+↑d*Complex.I)*↑t)).im
       from integral_im hc.integrable,integral_exp_mul_complex_Ioi hh]
  simp [Complex.normSq_apply,response,sq,add_comm,neg_div]

end HHM.RT
