module

public import Mirror.LegSpeed
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The incident bonds contribute a bounded derivative, independent of the number of other sites. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open HHM.Atom HHM.System
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K) {A B : Sq (States I K)} {s u : Finset I} {g : ℝ}

variable {x y : I} {A B : Sq (States I K)} {r : ℝ}

theorem leg_unit (K : ℕ) (r : ℝ) (x : I) (a p : Bool) : ‖leg K r x a p‖ ≤ 1 := by
  cases p
  · exact createW_short ..
  exact (norm_tr _).le.trans (createW_short ..)

theorem leg_beside (K : ℕ) (r : ℝ) (a p : Bool) (h : x ≠ y) :
    Beside x (leg K r y a p) := fun T => (off_ph h.symm T).mark r p a

theorem sandwich {μ : Sq (States I K) →ₗ[ℝ] ℝ} (h : Law μ) (ha : ‖A‖ ≤ 1)
    (hb : ‖B‖ ≤ 1) {X Y : Sq (States I K)} {c : ℝ} (hx : ‖X‖ ≤ c) (hy : ‖Y‖ ≤ 1) :
    |μ (A * lie X Y * B)| ≤ 2*c := by
  apply (h.bound _).trans
  apply (product_le (product_le ha (lie_norm ..)) hb).trans
  rw [one_mul,mul_one]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num)) hy (norm_nonneg _)
    (by have := (norm_nonneg _).trans hx; positivity)).trans_eq (mul_one _)

theorem leg_speed {μ : Sq (States I K) →ₗ[ℝ] ℝ} (h : Law μ) (hw : 1 ≤ G.ω)
    (hr : r^2 ≤ 1) (hg : |g| ≤ 1) (x : I) (hx : μ (siteHam K G.ω x) ≤ 1)
    (a p : Bool) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hc : Beside x B) :
    |μ (A * lie (G.ham g) (leg K r x a p) * B)| ≤ 10000 + 5*G.ω := by
  have hu : |μ (A * lie (oscillator K x) (leg K r x a p) * B)| ≤ 5 := by
    cases p
    · exact left_speed h hw hr x hx (create_short _) ha hb hc
    change |μ (A * lie _ (dress x (create order (x,a)) (displacement K r))ᵀ * B)| ≤ 5
    rw [dress_tr,disp_T]
    exact left_speed h hw (by rw [neg_sq]; exact hr) x hx ((norm_tr _).le.trans
      (create_short _)) ha hb hc
  have he : ‖G.incident g x‖ ≤ 4096 :=
    (G.toNet.slit_norm K G.r g x).trans <| mul_le_of_le_one_left (by norm_num) hg
  have hi := sandwich h ha hb he (leg_unit K r x a p)
  have ho := sandwich h ha hb (odd_norm K x) (leg_unit K r x a p)
  rw [show G.ham g = G.incident g x + (G.rest g x + siteHam K G.ω x) by
      rw [← G.cut_eq,cut,add_sub_cancel],lie_both,lie_both,
    lie_eq_zero ((G.cut_skip g x).mark r p a),zero_add,siteHam,lie_both,lie_scale,lie_scale]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,map_add,map_smul,
    smul_eq_mul]
  apply (abs_add_le ..).trans
  apply (add_le_add hi (abs_add_le ..)).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by linarith only [hw] : 0 ≤ G.ω),
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith only [ho,mul_le_mul_of_nonneg_left hu (by linarith only [hw] : 0 ≤ G.ω)]

theorem move_speed {μ : Sq (States I K) →ₗ[ℝ] ℝ} (h : Law μ) (hw : 1 ≤ G.ω)
    (hr : r^2 ≤ 1) (hg : |g| ≤ 1) (hx : ∀ x, μ (siteHam K G.ω x) ≤ 1)
    (ha : ‖A‖ ≤ 1) (hne : x ≠ y) :
    |μ (A * lie (G.ham g) (move K r x y))| ≤ 4*(10000 + 5*G.ω) := by
  have hv (a : Bool) :
      |μ (A * lie (G.ham g) (createW K r y a * (createW K r x a)ᵀ))| ≤ 2*(10000 + 5*G.ω) := by
    have hl := leg_speed G h hw hr hg y (hx y) a false ha (leg_unit K r x a true)
      (leg_beside _ _ _ _ hne.symm)
    have hh := leg_speed G h hw hr hg x (hx x) a true (mul_unit ha (createW_short K r y a))
      (norm_one.le : ‖(1 : Sq (States I K))‖ ≤ 1) (fun _ => Commute.one_right _)
    rw [mul_one] at hh
    rw [lie_mul,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,map_add,two_mul]
    exact (abs_add_le ..).trans (add_le_add hl hh)
  rw [move,Fintype.sum_bool,lie_add,Matrix.mul_add,map_add]
  exact ((abs_add_le ..).trans (add_le_add (hv true) (hv false))).trans_eq (by ring)

end HHM.RT
