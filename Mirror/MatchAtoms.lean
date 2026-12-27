module

public import Mirror.Specification
public import Mirror.Coefficients
public import Plaquette.CAR
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The one-site eigenvalue equation uses the original Hubbard and oscillator parameters. -/
@[expose] public section
noncomputable section
open Matrix Finset Filter Topology
open scoped Kronecker
open scoped Matrix.Norms.L2Operator

namespace Mirror
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

theorem car_law : CAR := fun _ _ _ i j =>
  ⟨Plaquette.occupancy Plaquette.order i,
   Plaquette.car_pp Plaquette.order Plaquette.order_injective i j,
   Plaquette.car_mp Plaquette.order Plaquette.order_injective i j⟩

theorem shift_zero (j k : ℕ) : HHM.shift 0 j k = if j = k then 1 else 0 := by
  by_cases he : j = k
  · subst k
    rw [ite_eq_left rfl]
    induction j with
    | zero => norm_num [HHM.shift,HHM.pol]
    | succ j ih =>
      have hh := HHM.shift_lower 0 (j+1) j
      rw [Nat.add_sub_cancel,ih,zero_mul,zero_add] at hh
      exact mul_left_cancel₀ (by positivity : Real.sqrt (↑(j+1):ℝ) ≠ 0) hh
  rw [ite_eq_right he]
  have hh := HHM.shifted_level 0 j k
  have hn : (k:ℝ) ≠ j := by exact_mod_cast Ne.symm he
  exact (mul_eq_zero.mp (show ((k:ℝ)-j) * HHM.shift 0 j k = 0 by
    simpa only [zero_pow (by decide : 2 ≠ 0),add_zero,zero_mul,sub_zero,sub_mul,
      sub_eq_zero] using hh)).resolve_left (sub_ne_zero.mpr hn)

theorem shift_id : shift = HHM.shift := by
  have hp : ∀ r j k, pol r j k = HHM.pol r j k := by
    intro r j k
    induction j generalizing k with
    | zero => rfl
    | succ j ih => rw [pol,HHM.pol,ih,ih]
  funext r j n
  rw [shift,HHM.shift,hp]

theorem atomic_equation {g u v : ℝ} (hr : r^2 * ω = 1) (hg : g = ω*r)
    (hu : u^2 = u) (hv : v^2 = v) (j n : ℕ) :
    let q := u + v - 1
    let w := HHM.shift (-r*q) j
    ((u-1/2)*(v-1/2) + ω*n + 3/4)*w n +
      g*q*(Real.sqrt (↑(n+1):ℝ)*w (n+1) + Real.sqrt (n:ℝ)*w (n-1)) =
      (ω*j + (u+v-2*u*v)/2)*w n := by
  subst g
  dsimp only
  linear_combination ω * HHM.shifted_level (-r*(u+v-1)) j n -
    (HHM.shift (-r*(u+v-1)) j n) * hu - (HHM.shift (-r*(u+v-1)) j n) * hv -
    ((u+v-1)^2*HHM.shift (-r*(u+v-1)) j n) * hr

theorem transfer_id : transfer = HHM.transfer := by
  funext ω r
  unfold transfer HHM.transfer propagation HHM.propagation amp HHM.amp
  simp only [shift_id]

theorem back_id : backtrack = HHM.backtrack := by
  funext ω r
  unfold backtrack HHM.backtrack propagation HHM.propagation amp HHM.amp
  simp only [shift_id]

theorem ratio_id : ratio = HHM.ratio := by
  funext ω r
  unfold ratio HHM.ratio
  rw [transfer_id,back_id]

theorem atomic {g : ℝ} (hw : 0 < ω) (hg : 0 < g)
    (h : g^2 = ω) (he : r = g/ω) : Atomic ω g r := by
  have hr : r^2 * ω = 1 := by rw [he,div_pow,h]; field_simp
  have hh : g = ω*r := by rw [he,mul_div_cancel₀ _ hw.ne']
  have hn : r ≠ 0 := by rw [he]; positivity
  rw [Atomic]
  simp only [ratio_id,transfer_id,undress,propagation,amp,shift_id]
  exact ⟨hw,hg,h,he,fun _ _ hu hv => atomic_equation hr hh hu hv, HHM.bare_sum r,
    HHM.bare_vacuum r, fun s => ⟨HHM.prop_summable ω r s hw.le,
      HHM.spectral_integral ω r s hw.le⟩,HHM.transfer_pos hw.le r,HHM.ratio_gt hw.le hn⟩

theorem oscillators : Oscillators := by
  obtain ⟨h₁,_,_,h₂⟩ := HHM.fast_oscillator
  obtain ⟨h₃,h₄,h₅,_,h₆⟩ := HHM.unit_oscillator
  rw [Oscillators]
  simp only [ratio_id,transfer_id,back_id,shift_id]
  exact ⟨fun r j k => ⟨HHM.shift_swap r j k,shift_zero j k,HHM.shift_orth r j k,
    HHM.shift_column r j k⟩,atomic (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    atomic (by norm_num) (by norm_num) (by norm_num) (by norm_num),h₁,h₂,h₃,h₄,h₅,h₆⟩

end Mirror
