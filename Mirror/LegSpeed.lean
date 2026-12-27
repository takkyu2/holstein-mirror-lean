module

public import Mirror.GibbsRoot
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform control of a differentiated electron insertion with an independent right factor. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped ComplexConjugate
open scoped Kronecker
open HHM.Atom
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {H : Sq I} {A B : CM I} {s : ℝ}

variable {K : ℕ} {μ : Sq (States I K) →ₗ[ℝ] ℝ}

theorem mul_unit {X Y : Sq I} (ha : ‖X‖ ≤ 1) (hb : ‖Y‖ ≤ 1) : ‖X * Y‖ ≤ 1 :=
  (product_le ha hb).trans_eq (one_mul _)

def Beside (x : I) (B : Sq (States I K)) :=
  ∀ T : Sq (Ph K), Commute (dress x 1 T) B

theorem left_speed {A B : Sq (States I K)} {ω r : ℝ} (h : Law μ) (hw : 1 ≤ ω)
    (hr : r^2 ≤ 1) (x : I) (hx : μ (siteHam K ω x) ≤ 1)
    {E : Op (Spin I)} (he : ‖E‖ ≤ 1) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hc : Beside x B) :
    |μ (A * lie (oscillator K x) (dress x E (displacement K r)) * B)| ≤ 5 := by
  have hv (f : Ph K → ℕ) (hf : Function.Injective f) (d : ℕ) (hd : d ≤ 1) :
      |μ (A * dress x E (shifted K r f * rootLevel K d) * B)| ≤ 2 := by
    rw [show dress x E (shifted K r f * rootLevel K d) =
        dress x E (shifted K r f) * dress x 1 (rootLevel K d) by rw [dress_mul,mul_one],
        Matrix.mul_assoc,Matrix.mul_assoc,(hc _).eq,← Matrix.mul_assoc,← Matrix.mul_assoc]
    exact with_root h (mul_unit (mul_unit ha (dress_norm x he (shifted_norm hf r))) hb)
      (root_moment h hw x hx hd)
  have hu := (h.bound _).trans (mul_unit (mul_unit ha (dress_norm x he (disp_short K r))) hb)
  change |μ (A * lie (dress x 1 (levelOp K)) _ * B)| ≤ 5
  rw [lie,dress_mul,dress_mul,one_mul,mul_one,← map_sub,← lie,level_lie]
  simp only [map_add,map_smul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    smul_eq_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg r)]
  refine (add_le_add (mul_le_mul hr hu (abs_nonneg _) zero_le_one)
    (mul_le_mul (show |r| ≤ 1 by nlinarith only [sq_abs r,hr])
      ((abs_add_le ..).trans (add_le_add (hv _ (fun a b h => Fin.ext (Nat.succ.inj h)) 1 le_rfl)
        (hv _ lower_inj 0 (by decide)))) (abs_nonneg _) zero_le_one)).trans (by norm_num)

end HHM.RT
