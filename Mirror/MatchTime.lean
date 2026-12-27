module

public import Mirror.Specification
public import Mirror.MatchModel
public import Mirror.Uncut
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The physical current is i times the real skew matrix. The two factors i are exactly the transpose on the unevolved current. -/
@[expose] public section
noncomputable section
open Matrix Finset Filter Topology
open scoped Kronecker
open scoped Matrix.Norms.L2Operator

namespace Mirror
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]

theorem real_line (H A B : Sq I) (h : Bᵀ = -B) (β s : ℝ) :
    commutator H β s (Complex.I • liftR A) (Complex.I • liftR B) =
      HHM.RT.line H β s A B := by
  have he : evolve H s (Complex.I • liftR A) = Complex.I • evolve H s (liftR A) := by
    rw [evolve,evolve,Matrix.mul_smul,Matrix.smul_mul]
  dsimp only [commutator]
  rw [he]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,neg_smul,one_smul]
  rw [← neg_smul,HHM.RT.line,h,HHM.RT.lift_neg,HHM.RT.comm,Matrix.neg_mul,Matrix.mul_neg]
  rfl

theorem time_id (d m K : ℕ) (ω r t γ ξ β : ℝ) (i j : Fin n) (z : Point n) (s : ℝ) :
    cutTime d m K ω r t γ ξ β i j z s =
      HHM.RT.traceLine m K ω r t γ ξ β i j (HHM.Ground.red d z) 0 s := by
  rw [cutTime,ham_id]
  have hc (k : Fin n) (x : Grid n d) :
      current m K r t ξ k x = Complex.I • liftR (HHM.RT.current m K r t ξ k x) := by
    simp only [current,directed_id,HHM.RT.current]
  rw [hc,hc,real_line _ _ _ (HHM.RT.current_tr ..)]
  rfl

theorem time_limit_id (d m : ℕ) (ω r t γ ξ β : ℝ) (i j : Fin n) (z : Point n) (s : ℝ) :
    localTime d m ω r t γ ξ β i j z s =
      HHM.RT.fullLine m ω r t γ ξ β i j (HHM.Ground.red d z) 0 s := by
  simp only [localTime,time_id,HHM.RT.fullLine]

theorem stress_id (d m : ℕ) (ω r t γ ξ β : ℝ) (j : Fin n) :
    localStress d m ω r t γ ξ β j = HHM.RT.fullStress d m ω r t γ ξ β j := by
  simp only [localStress,cutStress,stress,ham_id,links_id]
  rfl

theorem dynamics (sh : HHM.Shape n d m γ ξ) (hw : 0 < ω)
    (ht : |t| ≤ 10^(-50:ℤ)) (r : ℝ) : Dynamics n d m ω r t γ ξ := by
  intro β hb
  constructor
  · intro j
    simp only [stress_id,cutStress,stress,ham_id,links_id]
    exact HHM.RT.stress_limit sh hw ht hb r j
  intro i j z s
  simp only [time_id,time_limit_id]
  exact HHM.RT.line_limit sh hw ht hb r i j _ 0 s

end Mirror
