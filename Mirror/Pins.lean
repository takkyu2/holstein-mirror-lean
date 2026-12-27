module

public import Mirror.Carry
import Mathlib.Tactic.Positivity

/-! Each odd leg of a symmetric-channel pair is a single contraction.
Its exact metric includes both the interval length and the hopping. -/
@[expose] public section
noncomputable section
open Finset Matrix Plaquette Plaquette.Tensor Plaquette.Mirror Plaquette.Crystal
open Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
namespace HHM.Test
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
variable {n d : ℕ} {T X Y : Type} [Fintype T] [DecidableEq T] [Fintype X] [Fintype Y]

abbrev Edge (i : Fin n) (d : ℕ) := Bool × Crystal.Slice i d
abbrev Pin (i : Fin n) (d : ℕ) (T : Type) := Mark (Edge i d) T

def locate (s : Bool) (j : Mark X T) := (j.1,j.2.1,slot j s)

def lifted (p : X → Y) (j : Mark X T) : Mark Y T := (p j.1,j.2)

def intensity (m : ℕ) (t δ : ℝ) := (Real.sqrt δ * Real.sqrt (branch m t))⁻¹

variable (i : Fin n) (o : Cycle d) (m K : ℕ) (ω r t γ ξ : ℝ)
    (l : List T) (β δ : ℝ) (w : T → T → ℝ)

def portAt (j : Pin i d T) (s : Bool) : Axis.Beam i d m := (j.1.1,j.1.2,s,j.2.1,none)

def pin (j : Pin i d T) (s : Bool) : Signal (Axis.Beam i d m) (Tag T) :=
  fun u => if u = some (slot j s) then spur (intensity m t δ) (portAt i m j s) else 0

omit [Fintype T] in
theorem pin_inner (hl : l.Nodup) (ha : ∀ v, v ∈ l) (j k : Pin i d T) (a b : Bool) :
    metric (ribbon l) (pin i m t δ j a) (pin i m t δ k b) =
    if a = b ∧ locate a j = locate b k then intensity m t δ ^ 2 else 0 := by
  have hv : some (slot j a) ∈ ribbon l := by simp [ribbon,ha]
  unfold pin
  rw [metric_at (ticks l hl) hv]
  by_cases h : slot j a = slot k b
  · rw [ite_eq_left (congrArg some h),spur_dot]
    apply if_congr _ rfl rfl
    simp only [portAt,locate,Prod.mk.injEq,h]
    exact ⟨fun ⟨u,v,w,z,_⟩ => ⟨w,Prod.ext u v,z,trivial⟩,
      fun ⟨w,g,z,_⟩ => ⟨congrArg Prod.fst g,congrArg Prod.snd g,w,z,trivial⟩⟩
  rw [ite_eq_right (mt Option.some.inj h),dotProduct_zero,ite_eq_right]
  exact fun e => h (congrArg (fun x => x.2.2) e.2)

omit [Fintype T] in
theorem matrix_pins (hl : l.Nodup) (ha : ∀ v, v ∈ l) :
    MatrixSignals (ribbon l) (pin (d := d) i m (T := T) t δ)
      (locate false) (locate true) (intensity m t δ ^ 2) := by
  refine ⟨sq_nonneg _,?_,?_,?_,?_⟩
  · rintro ⟨x,p,s,u⟩ ⟨y,q,b,v⟩ h k
    simp only [locate,slot,Bool.false_eq_true,ite_false,ite_true,Prod.mk.injEq] at *
    exact ⟨h.1,h.2.1,h.2.2,k.2.2⟩
  all_goals intro j k; simp only [pin_inner i m t l δ hl ha,hit,Bool.false_eq_true,
    false_and,true_and,ite_false]

omit [Fintype T] in
theorem coupling (hm : 0 < m) (ht : 0 < t) (hd : 0 < δ) (j : Pin i d T) :
    Coupled (board i o m K ω r t γ ξ l β δ) (pin i m t δ j)
      (code (seat (m := m)) K r (lifted (rim d) j)) := by
  intro s u
  change (∑ c, (if u = some (slot j s) then spur (intensity m t δ) (portAt i m j s)
      else 0) c • (board i o m K ω r t γ ξ l β δ).pass u c) =
    (if u = some (slot j s) then ∑ a, leg K r (seat (m := m) (rim d j.1) a) s j.2.1 else 0)
  by_cases he : u = some (slot j s)
  · subst u
    simp only [ite_true,spur_insert]
    simp only [board,Axis.sheet,width,Axis.launch,portAt,jet,smul_smul]
    have hh : 0 < branch m t := by unfold branch; positivity
    rw [intensity,inv_mul_cancel₀ (by positivity : Real.sqrt δ * Real.sqrt (branch m t) ≠ 0),one_smul]
    rfl
  simp [he]

omit [DecidableEq T] in
theorem spread {p : Y → X} {h : X → ℝ} {v : Y → ℝ} (hs : SameSum p h v) :
    SameSum (lifted p) (weight w h) (weight w v) := by
  intro F
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [weight,lifted,mul_assoc,← Finset.mul_sum]
  exact hs _

def cost (m : ℕ) (t δ : ℝ) (w : T → T → ℝ) :=
  (2 * ∑ a, ∑ b, w a b ^ 2) * (intensity m t δ ^ 2)^2

omit [DecidableEq T] in
theorem pin_cost (v : X → ℝ) :
    (∑ i, weight w v i ^ 2 * (intensity m t δ ^ 2)^2) =
      cost m t δ w * ∑ j, v j ^ 2 := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,weight,polarity,ite_true,
    Bool.false_eq_true,ite_false,one_mul,neg_one_mul,mul_neg,neg_sq,cost]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [← Finset.sum_mul,mul_pow,← Finset.mul_sum]
  ring

end HHM.Test
