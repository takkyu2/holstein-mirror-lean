module

public import Mirror.Batches
public import Mirror.Sharp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! The equal-time Pauli component is extended by zero on singly
occupied states and acts trivially on the displaced oscillator. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Local Plaquette.Lattice Plaquette.Lattice.Time
open scoped Matrix.Norms.L2Operator
namespace HHM
variable {I X : Type} [Fintype I] [DecidableEq I] {K m N P : ℕ}

namespace Atom

def axisX (x : I) (K : ℕ) := τ x K false + τ x K true

theorem axis_sym (x : I) (K : ℕ) : (axisX x K)ᵀ = axisX x K := by
  rw [axisX,transpose_add,tau_tr,tau_tr,add_comm]; rfl

theorem axis_2 (x : I) (K : ℕ) : axisX x K * axisX x K = 1 - oddSite K x := by
  rw [axisX,τ,τ,odd_eq,← whole x K]
  norm_num [Matrix.add_mul,Matrix.mul_add,tile_mul]
  abel

theorem axis_norm (x : I) (K : ℕ) : ‖axisX x K‖ ≤ 1 := by
  have ho : Projection (oddSite K x) := by
    refine ⟨odd_sym ..,?_⟩
    norm_num [odd_eq,Matrix.add_mul,Matrix.mul_add,tile_mul]
  have he := short ho.compl
  rw [← axis_2,← show (axisX x K)ᵀ * axisX x K = axisX x K * axisX x K by rw [axis_sym],
    gram_norm] at he
  nlinarith

end Atom
namespace Test
open Word
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 500000

def probe (K : ℕ) (σ : X → Fin m → I) (x : X) :=
  (2*(m:ℝ))⁻¹ • ∑ a, Atom.axisX (σ x a) K

theorem probe_sym (K : ℕ) (σ : X → Fin m → I) (x : X) : (probe K σ x)ᵀ = probe K σ x := by
  simp only [probe,transpose_sum,transpose_smul,Atom.axis_sym]

theorem probe_norm (hm : 0 < m) (K : ℕ) (σ : X → Fin m → I) (x : X) :
    ‖probe K σ x‖ ≤ 1/2 := by
  rw [probe,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have h := sum_norm (fun a => Atom.axis_norm (σ x a) K)
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  simp only [Fintype.card_fin,mul_one]
  exact le_of_eq (by field_simp)

variable (H : Sq (States I K)) (σ : X → Fin m → I) (x : X)
    {ω r δ : ℝ}

def arm (p : Bool) := ∑ a, wrap H span (Atom.τ (σ x a) K p)

def desired (ω r δ : ℝ) (a : Ink P) :=
  (polarity a.1 * sample ω r δ a.2.1 a.2.2) • arm H σ x a.1

theorem collapse (h : Function.Injective (σ x)) (q p : Bool) (s : ℝ) :
    polarity q • (∑ i, ∑ j, Atom.aim H (σ x i) (σ x j) q p s) =
      (polarity p * s) • arm H σ x p := by
  have he (i : Fin m) : ∑ j, Atom.aim H (σ x i) (σ x j) q p s =
      (polarity q * polarity p * s) • wrap H span (Atom.τ (σ x i) K p) := by
    simp [Atom.aim,h.eq_iff]
  simp only [he,← Finset.smul_sum,smul_smul,← mul_assoc,Atom.sign_sq,one_mul,arm]

theorem recovered (hm : 0 < m) (hs : Sampled ω r P δ) :
    (∑ a : Ink P, ink m ω r δ a • desired H σ x ω r δ a) = wrap H span (probe K σ x) := by
  have he (p : Bool) :
      (∑ i : Fin P, ∑ j : Fin P, ink m ω r δ (p,i,j) • desired H σ x ω r δ (p,i,j)) =
        (2*(m:ℝ))⁻¹ • arm H σ x p := by
    have eq (i j : Fin P) :
        ink m ω r δ (p,i,j) * (polarity p * sample ω r δ i j) =
          sample ω r δ i j ^ 2 / scale m P ω r δ := by
      simp only [ink,div_mul_eq_mul_div,mul_mul_mul_comm (polarity p) _ (polarity p),
        Atom.sign_sq,one_mul,sq]
    have h := hs.mass_pos
    simp only [desired,smul_smul,eq,← Finset.sum_smul,← Finset.sum_div]
    change (mass P ω r δ / scale m P ω r δ) • arm H σ x p = _
    rw [scale,show mass P ω r δ / (2*(m:ℝ)*mass P ω r δ) = (2*(m:ℝ))⁻¹ by field_simp]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,he,Fintype.sum_bool,probe,Atom.axisX,sum_add_distrib,
    wrap_smul,arm,← wrap_sum,← smul_add]
  simp only [wrap,Matrix.add_mul,Matrix.mul_add,add_comm]

end Test
end HHM
