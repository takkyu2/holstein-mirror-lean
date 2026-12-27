module

public import Mirror.Chain
public import Plaquette.TimeCost
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Transfer of the scalar recurrence to any finite Gibbs state.
The free scalar a gives all supporting discrete time-average inequalities. -/
@[expose] public section
noncomputable section
open Finset Matrix Plaquette Plaquette.Tensor Plaquette.Lattice Plaquette.Lattice.Time
namespace HHM.Lag
variable {n : ℕ} {s β : ℝ} {I : Type} [Fintype I] [DecidableEq I]

theorem mean_mono {f g : Fin n → Fin n → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    mean n f ≤ mean n g := div_le_div_of_nonneg_right
  (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j) (sq_nonneg _)

theorem mean_const (hn : 0 < n) (c : ℝ) : mean n (fun _ _ => c) = c := by
  simp only [mean,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  field_simp

theorem mean_add (f g : Fin n → Fin n → ℝ) :
    mean n (fun i j => f i j + g i j) = mean n f + mean n g := by
  simp only [mean,sum_add_distrib,add_div]

theorem mean_times (f : Fin n → Fin n → ℝ) (c : ℝ) :
    mean n (fun i j => f i j * c) = mean n f * c := by
  simp only [mean,← Finset.sum_mul,div_mul_eq_mul_div]

theorem mean_sum {X : Type} [Fintype X] (f : Fin n → Fin n → X → ℝ) :
    mean n (fun i j => ∑ x, f i j x) = ∑ x, mean n (fun i j => f i j x) := by
  simp only [mean,← Finset.sum_div]
  rw [sum_comm (s := (univ : Finset X))]
  congr 1
  exact sum_congr rfl fun _ _ => sum_comm

theorem touch (a b : ℝ) : Real.exp a * (1+b-a) ≤ Real.exp b := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
  rw [← Real.exp_add,show a+(b-a)=b by ring] at h
  linarith only [h]

theorem tilt {p q z : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (e t : ℝ)
    (he : z*(p+q) = e*(p-q)) :
    Real.exp (-t*z)*(p+q) ≤ p*Real.exp (-t*e) + q*Real.exp (t*e) := by
  have h₁ := mul_le_mul_of_nonneg_left (touch (-t*z) (-t*e)) hp
  have h₂ := mul_le_mul_of_nonneg_left (touch (-t*z) (t*e)) hq
  have h₃ := congrArg (fun x => t*Real.exp (-t*z)*x) he
  linarith only [h₁,h₂,h₃]

def low (β s : ℝ) (n : ℕ) (a x y : ℝ) :=
  (2*a-a^2)*Real.exp (-β*x) - (a^2*n*s/4)*(Real.exp (-β*x)*(2*(y-x)))

def ratioMean (β s : ℝ) (n : ℕ) (x y : ℝ) :=
  mean n fun i j => coeff β (delay s i j) x y

theorem tilt_mean {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {e : ℝ} (he : 0 ≤ e*(p-q))
    (hn : 0 < n) (hs : 0 ≤ s) (a : ℝ) :
    (2*a-a^2)*(p+q) - (a^2*n*s/2)*(e*(p-q)) ≤
    mean n (fun i j => p*Real.exp (-delay s i j*e) + q*Real.exp (delay s i j*e)) := by
  let z := e*(p-q)/(p+q)
  have hz : 0 ≤ z := div_nonneg he (by positivity)
  have hze : z*(p+q) = e*(p-q) := div_mul_cancel₀ _ (by positivity)
  have h := mul_le_mul_of_nonneg_right (lower hz hs a hn) (by positivity : 0 ≤ p+q)
  rw [← mean_times] at h
  refine le_trans ?_ (h.trans (mean_mono fun i j => tilt hp.le hq.le e (delay s i j) hze))
  rw [← hze]; exact le_of_eq (by ring)

theorem twin (hb : 0 ≤ β) (hn : 0 < n) (hs : 0 ≤ s) (a x y : ℝ) :
    low β s n a x y + low β s n a y x ≤ ratioMean β s n x y + ratioMean β s n y x := by
  have he : 0 ≤ (y-x)*(Real.exp (-β*x) - Real.exp (-β*y)) := by
    rcases le_total x y with h|h
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hb))))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hb))))
  have h := tilt_mean (Real.exp_pos _) (Real.exp_pos _) he hn hs a
  refine le_trans ?_ (h.trans_eq ?_)
  · unfold low; exact le_of_eq (by ring)
  unfold ratioMean
  rw [← mean_add]
  congr 1
  funext i j
  simp only [coeff,← Real.exp_add]
  ring_nf

end HHM.Lag
