module

public import Mirror.Dipole
public import Mirror.MaskCenter
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Microscopic infrared estimate for the orbital difference of any balanced pair of pulses. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Mirror Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open Filter Topology
namespace HHM.Label
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000
open HHM.Test

open Word
variable {n d m K P N : ℕ} {W : Fin P → Fin P → ℝ} {δ ω r t γ ξ β : ℝ}

theorem time_cancel (W : Fin P → Fin P → ℝ) (m : ℕ) (t δ : ℝ) (hn : 0 < N) :
    N * Test.cost m t δ (repeated (N:=N) W) = Test.cost m t δ W := by
  rw [Test.cost,Test.cost,repeat_sq,sqsize]
  field_simp

def diagonal (W : Fin P → Fin P → ℝ) := length W ^ 2 * Real.exp (4*(1:ℕ))
def expense (m : ℕ) (t ξ δ : ℝ) (W : Fin P → Fin P → ℝ) :=
  65536 * Test.cost m (ξ*t) δ W + 65536 * (4 * diagonal W)

theorem cost_pos {T : Type} [Fintype T] (W : T → T → ℝ) (m : ℕ) (t δ : ℝ) : 0 ≤ Test.cost m t δ W := by
  rw [Test.cost]
  exact mul_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)

theorem cost_row (hs : Balanced W δ) (a : Fin m) (he : Even d) (ht : 0 < t) (hx : 0 < ξ)
    (hb : N*span ≤ β) (hn : 0 < N) (i : Fin n) (x : Grid n d) :
    let H := ham n d m K ω r t γ ξ
    let B := segment N W r δ H β (point a)
    N * form (dipole x (step i x)) (fun y z => Lag.mean N (B y z)) ≤ Test.cost m (ξ*t) δ W := by
  intro H B
  obtain ⟨f,hf,hg⟩ := dipole_dir i x
  have hh := infrared m K a ω r t γ ξ (train N P) β δ (repeated W) n d he a.pos ht hx
    (repeat_time hs.covers hb) hs.pos (train_unique ..) train_at f
  rw [experiment,expand,hf] at hh
  have hl := hh.trans (mul_le_of_le_one_right (cost_pos ..) hg)
  exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) N)).trans_eq
    (time_cancel W m (ξ*t) δ hn)

theorem single_row (hs : Balanced W δ) (a : Fin m) (he : Even d)
    (ht : 0 < t) (hx : 0 < ξ) (hb : 20000000 ≤ β) (i : Fin n) (x : Grid n d) :
    let H := ham n d m K ω r t γ ξ
    let A := middle W δ r H (point a)
    Priced H β (A x - A (step i x)) (expense m t ξ δ W) := by
  intro H A
  have hH : H.IsSymm := hermitian ..
  obtain ⟨l,hl⟩ := fits hb
  have hlb : ((l+1:ℕ):ℝ)*span ≤ β := by rw [span,mul_comm,Nat.cast_add,Nat.cast_one]; exact hl.left
  rw [← dipole_mix]
  refine ⟨mix_sym (middle_tr hs hH) _,l,hl,?_⟩
  obtain ⟨u,hu⟩ := cheap (segment (l+1) W r δ H β (point a))
    (fun x y i => contact _ _ _ _ _ _ _ hs.covers hs.pos.le hH hlb x y i i)
    (fun x y _ _ hij => off_segment hH hs x y hij) (dipole x (step i x))
  refine ⟨u,hu.trans ?_⟩
  rw [expense,mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (cost_row hs a he ht hx hlb (Nat.succ_pos l) i x) (by norm_num)) ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (pow_le_pow_left₀ (sum_nonneg (fun _ _ => abs_nonneg _)) (dipole_cap ..) 2).trans
    (by norm_num)

end HHM.Label
