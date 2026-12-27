module

public import Mirror.ChargeReach
public import Mirror.Pulse
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A commutator acting across two imaginary times, with the transported charge subtracted on the right. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped ComplexConjugate
open HHM.Word Plaquette.Local
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {H : Sq I} {A B : CM I} {s : ℝ}

variable {X Y M Z : Sq I} {l k r u v w c d a b : ℝ}

def slip (H Z M : Sq I) (u v c : ℝ) : Sq I →ₗ[ℝ] Sq I where
  toFun X := evolve H u Z * X - X * evolve H v Z - c • (X * evolve H v M)
  map_add' X Y := by simp only [Matrix.mul_add,Matrix.add_mul,smul_add]; abel
  map_smul' a X := by
    simp only [Matrix.mul_smul,Matrix.smul_mul,smul_sub,RingHom.id_apply]; rw [smul_comm c]

theorem slip_eq (H Z M : Sq I) (u v c : ℝ) (X : Sq I) :
    slip H Z M u v c X =
      evolve H u Z * X - X * evolve H v Z - c • (X * evolve H v M) := rfl

theorem slip_at (H Z M : Sq I) (u c : ℝ) (X : Sq I) :
    slip H Z M u u c X = lie (evolve H u Z) X - (c • X) * evolve H u M := by
  rw [slip_eq,lie,Matrix.smul_mul]

theorem slip_zero (H M : Sq I) (u : ℝ) (X : Sq I) :
    slip H M M u u 0 X = lie (evolve H u M) X := by
  rw [slip_at,zero_smul,Matrix.zero_mul,sub_zero]

theorem move_heat (H Z : Sq I) {u v w : ℝ} (he : u-w = v) :
    evolve H u Z * heat H w = heat H w * evolve H v Z := by
  rw [evolve,evolve,Matrix.mul_assoc _ _ (heat H w),← heat_add,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← heat_add,show w+v=u by linarith only [he],
    show -u+w = -v by linarith only [he]]

theorem slip_left (H Z M X : Sq I) (v c : ℝ) {u k w : ℝ} (he : u-w = k) :
    slip H Z M u v c (heat H w * X) = heat H w * slip H Z M k v c X := by
  rw [slip_eq,slip_eq,← Matrix.mul_assoc,move_heat H Z he]
  simp only [Matrix.mul_sub,Matrix.mul_assoc,Matrix.mul_smul]

theorem slip_right (H Z M X : Sq I) (u c : ℝ) {k v w : ℝ} (he : k-w = v) :
    slip H Z M u v c (X * heat H w) = slip H Z M u k c X * heat H w := by
  rw [slip_eq,slip_eq]
  simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,move_heat H Z he,move_heat H M he]

theorem slip_mul (H Z M X Y : Sq I) (u k v c d : ℝ) :
    slip H Z M u v (c+d) (X*Y) =
      slip H Z M u k c X * Y + X * slip H Z M k v d Y +
        c • (X * slip H M M k v 0 Y) := by
  simp only [slip_eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_assoc,smul_sub,zero_smul,sub_zero,add_smul]
  abel

theorem slip_wrap (H Z M X : Sq I) (c : ℝ) :
    slip H Z M span (-span) c (wrap H span X) =
      wrap H span (lie Z X - c • (X*M)) := by
  rw [wrap,slip_right H Z M _ _ _ (show 0-span = -span by ring),
    slip_left H Z M _ _ _ (show span-span = 0 by ring),slip_at]
  simp only [wrap,Matrix.smul_mul,evolve,neg_zero,heat_zero,one_mul,mul_one]

end HHM.RT
