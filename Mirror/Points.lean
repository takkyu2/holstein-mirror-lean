module

public import Mirror.Offsite
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Integer lattice probes and their reductions on each periodic box. Finite configurations do not wrap for all sufficiently large periods. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Mirror Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open Filter Topology
namespace HHM.Ground
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r g γ ξ β : ℝ}

abbrev Point (n : ℕ) := Fin n → ℤ
def red (d : ℕ) : Point n →+ Grid n d where
  toFun x := fun i => x i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

def unit (i : Fin n) : Point n := Pi.single i 1

theorem to_step (i : Fin n) (x : Grid n d) :
    x + red d (unit i) = step i x := by
  funext j
  by_cases h : j = i <;> simp [step,red,unit,Pi.single_apply,h]

theorem to_prev (i : Fin n) (x : Grid n d) :
    x - red d (unit i) = previous i x := by
  funext j
  by_cases h : j = i <;> simp [previous,red,unit,Pi.single_apply,h]

theorem red_onto (d : ℕ) : Function.Surjective (red (n:=n) d) := by
  intro y
  refine ⟨fun i => ((y i).val:ℤ),?_⟩
  funext i
  exact (Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)

theorem red_faithful {x y : Point n} (h : x ≠ y) :
    ∀ᶠ d in atTop, red d x ≠ red d y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  filter_upwards [eventually_ge_atTop (y i - x i).natAbs] with d hd
  intro he
  have hh := (ZMod.intCast_eq_intCast_iff_dvd_sub (x i) (y i) (2*(d+1))).mp (congrFun he i)
  exact hi (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh
    (by rw [Int.natAbs_natCast]; omega))).symm

theorem grid_induct (P : Point n → Prop) (hz : P 0)
    (hp : ∀ x i, P x → P (x+unit i)) (hm : ∀ x i, P x → P (x-unit i))
    (x : Point n) : P x := by
  have he (y : Point n) (hy : P y) (i : Fin n) (k : ℤ) : P (y + Pi.single i k) := by
    induction k using Int.induction_on with
    | zero => simpa using hy
    | succ k ih =>
      convert hp _ i ih using 1
      funext j
      by_cases h : j = i <;> simp [unit,h,add_assoc]
    | pred k ih =>
      convert hm _ i ih using 1
      funext j
      by_cases h : j = i <;> simp [unit,h,sub_eq_add_neg,add_assoc]
  rw [show x = ∑ i, (Pi.single i (x i) : Point n) by
    funext j; rw [Fintype.sum_apply,Fintype.sum_pi_single]]
  suffices ∀ s : Finset (Fin n), P (∑ i ∈ s, (Pi.single i (x i) : Point n)) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hz
  | @insert i s h ih => rw [sum_insert h,add_comm]; exact he _ ih i (x i)

theorem obs_add (a b : Fin m) (x y z : Grid n d) :
    Cells.obs n d m K ω r g γ ξ β a b (x+z) (y+z) =
      Cells.obs n d m K ω r g γ ξ β a b x y := by
  obtain ⟨z,rfl⟩ := red_onto d z
  unfold Cells.obs
  induction z using grid_induct with
  | hz => simp
  | hp u i ih =>
    rw [map_add,← add_assoc,← add_assoc,to_step,to_step,shift_corr]
    exact ih
  | hm u i ih =>
    rw [map_sub,← add_sub_assoc,← add_sub_assoc,to_prev,to_prev,
      ← shift_corr n d m K ω r g γ ξ β a b i,step_previous,step_previous]
    exact ih

theorem obs_step (a b : Fin m) (x : Grid n d) (z : Point n) :
    Cells.obs n d m K ω r g γ ξ β a b x (x+red d z) =
      Cells.obs n d m K ω r g γ ξ β a b 0 (red d z) := by
  simpa only [zero_add,add_comm (red d z)] using
    obs_add (K:=K) (ω:=ω) (r:=r) (g:=g) (γ:=γ) (ξ:=ξ) (β:=β) a b 0 (red d z) x

end HHM.Ground
