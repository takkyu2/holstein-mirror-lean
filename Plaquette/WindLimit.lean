module

public import Plaquette.WindGate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Continuum limit of the finite Fourier transform for any fixed positive Trotter time. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror
open scoped Kronecker Matrix.Norms.Operator
open NormedSpace Filter Topology


variable {d : ℕ} {W P E : Type} [Fintype W] [DecidableEq W]
  [Fintype P] [Fintype E] {α : Type}
set_option synthInstance.maxSize 4096


namespace Phase


theorem gate_limit {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (A : Sq κ)
    (B : Mirror.Field κ) (t x : ℝ) :
    Tendsto (fun m => (gate A B (dt m*t) x)^m) atTop (𝓝 (run A B t x)) := by
  have hd := (hasDerivAt_id' (0:ℝ)).mul_const t
  have hg : HasDerivAt (fun s : ℝ => gate A B (s*t) x)
      (t • (twin A x+B x)) 0 := by
    simp_rw [gate_eq]
    simpa only [one_mul,zero_mul,mul_zero,add_zero,zero_add,zero_smul]
      using! ((hd.smul_const (twin A x+B x)).const_add (1 : CM (κ × κ))).add
        ((hd.mul hd).smul_const (wave A 0 x))
  exact product_limit hg (by simp [gate_eq])

theorem run_add {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (A : Sq κ)
    (B : Mirror.Field κ) (t u x : ℝ) :
    run A B (t+u) x = run A B t x * run A B u x := by
  rw [run,run,run,add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _)

end Phase
end Surface
end Plaquette
