module

public import Mirror.Moving
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A commutator estimate in the interaction picture. The derivative involves no free oscillator energy. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped ComplexConjugate
open NormedSpace
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I : Type} [Fintype I] [DecidableEq I] {H : Sq I} {A B : CM I} {s : ℝ}

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : ℝ → V} {c : ℝ}

theorem grow_to (hd : ∀ u, HasDerivAt f (g u) u) (h : ∀ u, ‖g u‖ ≤ c * Real.exp |u|)
    (hz : f 0 = 0) (hs : 0 ≤ s) : ‖f s‖ ≤ c * Real.exp s := by
  have hc : 0 ≤ c := by simpa only [abs_zero,Real.exp_zero,mul_one] using
    (norm_nonneg _).trans (h 0)
  have hh (x : ℝ) : HasDerivAt (fun y => c * Real.exp y) (c * Real.exp x) x :=
    (Real.hasDerivAt_exp x).const_mul c
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary (a:=0) (b:=s)
    (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).continuousOn
    (fun x _ => (hd x).hasDerivWithinAt) (by simp [hz,hc]) hh
    (fun x hx => by simpa only [abs_of_nonneg hx.1] using h x) ⟨hs,le_rfl⟩

theorem grow (hd : ∀ u, HasDerivAt f (g u) u) (h : ∀ u, ‖g u‖ ≤ c * Real.exp |u|)
    (hz : f 0 = 0) (s : ℝ) : ‖f s‖ ≤ c * Real.exp |s| := by
  rcases le_total 0 s with hs|hs
  · rw [abs_of_nonneg hs]; exact grow_to hd h hz hs
  have he (t : ℝ) : HasDerivAt (fun u => f (-u)) (-(g (-t))) t := by
    simpa only [Function.comp_def,neg_smul,one_smul] using (hd (-t)).scomp t (hasDerivAt_id' t).neg
  simpa only [neg_neg,abs_of_nonpos hs] using
    grow_to he (fun x => by simpa only [norm_neg,abs_neg] using h (-x))
      (by simpa only [neg_zero] using hz) (neg_nonneg.mpr hs)

end

theorem travel [Nonempty I] {J : Sq I} {c : ℝ} (h : H.IsSymm) (hj : J.IsSymm)
    (A B : CM I) (t : ℝ) (ha : Commute (tau J t A) B)
    (hb : ∀ u : ℝ, ‖comm (tau H u (liftR (J-H))) B‖ ≤ c * Real.exp |u|) :
    ‖comm (tau H t A) B‖ ≤ (2*‖A‖*c) * Real.exp |t| := by
  rw [← final_rot h hj]
  apply grow (fun u => comm_der (speed_der H J B u) (tau J t A))
  · intro u
    refine (comm_bound ..).trans ?_
    rw [tau_norm hj,speed_norm h hj,mul_assoc (2*‖A‖) c]
    exact mul_le_mul_of_nonneg_left (hb u) (by positivity)
  rw [tau_zero,neg_zero,tau_zero,comm,ha.eq,sub_self]

omit [DecidableEq I] in
theorem lifted {X Y : Sq I} (h : Commute X Y) : Commute (liftR X) (liftR Y) := by
  rw [Commute,SemiconjBy,← liftR_mul,← liftR_mul,h.eq]

theorem wave_comm {X Y : Sq I} (h : Commute X Y) (t : ℝ) :
    Commute (wave X t) (liftR Y) :=
  (((lifted h).smul_left Complex.I).smul_left t).exp_left

theorem split_tau {X Y Z : Sq I} (hc : Commute X Y) (hz : Commute Y Z) (t : ℝ) :
    tau (X+Y) t (liftR Z) = tau X t (liftR Z) := by
  have he (u : ℝ) : wave (X+Y) u = wave X u * wave Y u := by
    rw [wave,wave,wave,gen,gen,gen,liftR_add,smul_add,smul_add]
    exact Matrix.exp_add_of_commute _ _ (((((lifted hc).smul_left _).smul_right _).smul_left _).smul_right _)
  have he' : wave (X+Y) (-t) = wave Y (-t) * wave X (-t) := by
    rw [he]
    exact (((((lifted hc).smul_left Complex.I).smul_right Complex.I).smul_left (-t)).smul_right (-t)).exp.eq
  rw [tau,tau,he t,he',Matrix.mul_assoc _ _ (liftR Z),(wave_comm hz t).eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (wave Y t),inverseR,one_mul]

end HHM.RT
