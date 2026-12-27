module

public import Mirror.Duplex
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Reflection of the full complex exponential by three simultaneous
product limits. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator ComplexConjugate
namespace HHM.Transverse
set_option synthInstance.maxSize 8192

variable {I : Type} [DecidableEq I] (A B : CM I) (C : Double I)

def joint := A ⊗ₖ (1 : CM I) + (1 : CM I) ⊗ₖ bar B + C

def factor (t : ℝ) := (1 + t • A) ⊗ₖ bar (1 + t • B) + t • C

theorem expand (s : ℝ) :
    factor A B C s = 1 + s • joint A B C + (s*s) • (A ⊗ₖ bar B) := by
  simp only [factor,bar_add,bar_one,bar_smul,joint,add_kronecker,kronecker_add,
    one_kronecker_one,smul_kronecker,kronecker_smul,smul_add,smul_smul]
  abel

variable [Fintype I] [Nonempty I]
def value (β : ℝ) := (exp (β • joint A B C)).trace.re

theorem convergence (β : ℝ) :
    Tendsto (fun j => ((factor A B C (dt j * β))^j).trace.re) atTop (𝓝 (value A B C β)) := by
  have hd := (hasDerivAt_id' (0:ℝ)).mul_const β
  have hg : HasDerivAt (fun s : ℝ => factor A B C (s*β)) (β • joint A B C) 0 := by
    simp_rw [expand]
    simpa only [one_mul,zero_mul,mul_zero,add_zero,zero_add,zero_smul]
      using! ((hd.smul_const (joint A B C)).const_add (1 : Double I)).add
        ((hd.mul hd).smul_const (A ⊗ₖ bar B))
  exact (Complex.continuous_re.comp (continuous_id (X := Double I)).matrix_trace).continuousAt.tendsto.comp
    (product_limit hg (by simp [expand]))

theorem reflect (hc : Triple I C C C) {β : ℝ} (hb : 0 ≤ β) :
    2*value A B C β ≤ value A A C β + value B B C β := by
  refine le_of_tendsto_of_tendsto' ((convergence A B C β).const_mul 2)
    ((convergence A A C β).add (convergence B B C β)) fun j => ?_
  have ht := hc.scale (show 0 ≤ dt j * β by unfold dt; positivity)
  exact (((Triple.base (1 + (dt j * β) • A) (1 + (dt j * β) • B)).add ht).pow j).bound

omit [DecidableEq I] [Fintype I] [Nonempty I] in
theorem real_kron (A B : Sq I) :
    liftR (A ⊗ₖ B) = liftR A ⊗ₖ liftR B := by
  ext; simp

omit [DecidableEq I] [Fintype I] [Nonempty I] in
theorem real_cross {J : Type} [Fintype J] (f : J → Sq I) :
    Triple I (liftR (∑ i, f i ⊗ₖ f i)) (liftR (∑ i, f i ⊗ₖ f i))
      (liftR (∑ i, f i ⊗ₖ f i)) := by
  rw [liftR_sum]
  exact Triple.sum _ (fun i _ => by
    simpa only [real_kron,bar_real] using (Triple.base (liftR (f i)) (liftR (f i))))

end HHM.Transverse
