module

public import Mirror.LongWave
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Rounding the wave number and the Abel rate on the spatial and thermal circles. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open Plaquette.Crystal HHM.Ground
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

variable {ι : Type} {f : Filter ι} {D : ι → ℕ} {b : ι → ℝ}
    {F : Filter Box} {q : Params n m} {C : Data n m} {R : Record n}

open Real
def index (L p : ℝ) : ℤ := ⌊p*L/(2*π)⌋
def roundWave (L p : ℝ) := (index L p:ℝ) * (2*π) / L

theorem round_eq {L : ℝ} (hl : 0 < L) (p : ℝ) :
    roundWave L p * L = (index L p:ℝ) * (2*π) :=
  div_mul_cancel₀ _ hl.ne'

theorem round_close {L : ℝ} (hl : 0 < L) (p : ℝ) :
    p - 2*π/L ≤ roundWave L p ∧ roundWave L p ≤ p := by
  have hp : 0 < 2*π := by positivity
  have hi := (le_div_iff₀ hp).mp (Int.floor_le (p*L/(2*π)))
  have hu := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (p*L/(2*π)))
  unfold roundWave index
  rw [le_div_iff₀ hl,sub_mul,div_mul_cancel₀ _ hl.ne',div_le_iff₀ hl]
  constructor <;> linarith only [hi,hu]

theorem round_limit {v : ι → ℝ} (hv : Tendsto v f atTop) (p : ℝ) :
    Tendsto (fun u => roundWave (v u) p) f (𝓝 p) := by
  have ha : Tendsto (fun u => p - 2*π/v u) f (𝓝 p) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x:=p)).sub ((tendsto_const_nhds (x:=2*π)).div_atTop hv)
  have hh := (hv.eventually (eventually_gt_atTop 0)).mono fun _ h => round_close h p
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ha tendsto_const_nhds (hh.mono fun _ h => h.1)
    (hh.mono fun _ h => h.2)

def period (d : ℕ) : ℝ := ((2*(d+1):ℕ):ℝ)
theorem period_pos (d : ℕ) : 0 < period d := by unfold period; positivity

theorem period_limit : Tendsto period atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  exact tendsto_atTop_mono (fun d => show d ≤ 2*(d+1) by omega) tendsto_id

def angle (i : Fin n) (p : ℝ) (x : Grid n d) := roundWave (period d) p * (x i).val
def cosWave (i : Fin n) (p : ℝ) (x : Grid n d) := cos (angle i p x)
def sinWave (i : Fin n) (p : ℝ) (x : Grid n d) := sin (angle i p x)

theorem periodic_cos (p : ℝ) {a b : ℤ} (h : (a : Cycle d) = b) :
    cos (roundWave (period d) p * a) = cos (roundWave (period d) p * b) := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  have hh : (b:ℝ) - a = period d * k := by
    unfold period
    exact_mod_cast hk
  have hu := round_eq (period_pos d) p
  rw [show roundWave (period d) p * b = roundWave (period d) p * a +
      ↑(index (period d) p * k) * (2*π) by
        rw [Int.cast_mul]; linarith only [congrArg (roundWave (period d) p * ·) hh,
          congrArg (· * (k:ℝ)) hu],cos_add_int_mul_two_pi]

theorem cos_red (i : Fin n) (p : ℝ) (z : Point n) :
    cosWave i p (red d z) = cosine i (roundWave (period d) p) z := by
  have hh : (((((red d z) i).val:ℕ):ℤ) : Cycle d) = (z i : Cycle d) := by
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]; rfl
  simpa only [cosWave,angle,cosine,Int.cast_natCast] using periodic_cos p hh

theorem wave_sub (i : Fin n) (p : ℝ) (x y : Grid n d) :
    cosWave i p (x-y) = cosWave i p x * cosWave i p y + sinWave i p x * sinWave i p y := by
  have hh : (((((x-y) i).val:ℕ):ℤ) : Cycle d) =
      (((x i).val:ℤ) - ((y i).val:ℤ) : ℤ) := by
    simp only [Int.cast_natCast,Int.cast_sub,ZMod.natCast_zmod_val]; rfl
  simpa only [cosWave,sinWave,angle,Int.cast_natCast,Int.cast_sub,mul_sub,cos_sub] using
    periodic_cos p hh

end HHM.RT
