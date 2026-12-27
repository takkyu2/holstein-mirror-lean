module

public import Mirror.Reset
public import Mirror.CenteredPair
public import Mirror.PairCharge
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The recovered field for the signed source. Opposite charges convert the symmetric orbital mean into its skew partner. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open Plaquette.Local HHM.Word HHM.Test
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I X : Type} [Fintype I] [DecidableEq I] {m K N P : ℕ}
    {ω r w β : ℝ} {H Z M : Sq (States I K)} {σ : X → Fin m → I} {x : X}

def probeY (K : ℕ) (σ : X → Fin m → I) (x : X) :=
  (2*(m:ℝ))⁻¹ • ∑ i, Atom.axisY (σ x i) K

theorem twice_electron (v : ℝ) (p : Bool) :
    v * Wind.electron p + v * Wind.electron p = v * polarity p := by
  cases p <;> norm_num [Wind.electron,polarity] <;> ring

theorem electron_le (v : ℝ) (p : Bool) : |v*Wind.electron p| ≤ |v| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (by cases p <;> norm_num [Wind.electron])

theorem recovered_Y (H : Sq (States I K)) (σ : X → Fin m → I) (x : X)
    (hm : 0 < m) (hs : Sampled ω r P w) :
    (∑ a : Ink P, ink m ω r w a • (polarity a.1 • desired H σ x ω r w a)) =
      wrap H span (probeY K σ x) := by
  have he (p : Bool) :
      (∑ i : Fin P, ∑ j : Fin P, ink m ω r w (p,i,j) • desired H σ x ω r w (p,i,j)) =
        (2*(m:ℝ))⁻¹ • arm H σ x p := by
    have eq (i j : Fin P) :
        ink m ω r w (p,i,j) * (polarity p * sample ω r w i j) =
          sample ω r w i j ^ 2 / scale m P ω r w := by
      simp only [ink,div_mul_eq_mul_div,mul_mul_mul_comm (polarity p) _ (polarity p),
        Atom.sign_sq,one_mul,sq]
    have h := hs.mass_pos
    simp only [desired,smul_smul,eq,← Finset.sum_smul,← Finset.sum_div]
    change (mass P ω r w / scale m P ω r w) • arm H σ x p = _
    rw [scale,show mass P ω r w / (2*(m:ℝ)*mass P ω r w) = (2*(m:ℝ))⁻¹ by field_simp]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,polarity,ite_true,Bool.false_eq_true,
    ite_false,neg_one_smul,one_smul,smul_neg,sum_neg_distrib,he,probeY,Atom.axisY,sum_sub_distrib,
    wrap_smul,arm,← wrap_sum]
  simp only [wrap,Matrix.sub_mul,Matrix.mul_sub,smul_sub]
  abel

end HHM.RT
