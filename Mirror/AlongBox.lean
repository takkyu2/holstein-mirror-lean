module

public import Mirror.TrialLower
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The outer length tends to infinity only after the joint thermodynamic and cold limit. The latter already includes removal of the phonon cutoff. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open Plaquette.Crystal HHM.Ground
namespace HHM.RT.Rod
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d R W : ℕ}

variable {F : Filter Box} {m : ℕ} {q : Params n m} {C : Data n m}

abbrev Run := ℕ × Box
def sequence (F : Filter Box) : Filter Run := (atTop : Filter ℕ).curry F
def width (R : ℕ) : ℕ := 2^(R^3)
def test (j : Fin n) (s : Run) := trial j s.2.d s.1 (width s.1)

theorem wide_width (R : ℕ) : R^3 ≤ width R := Nat.lt_two_pow_self.le

theorem good (h : Limit q F C) :
    ∀ᶠ s in sequence F, Wide s.2.d s.1 (width s.1) := by
  rw [sequence,eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 1] with R hR
  filter_upwards [h.large.eventually (eventually_ge_atTop (4*R+width R))] with u hu
  exact ⟨hR,by omega,wide_width _,by omega⟩

theorem ordinary (F : Filter Box) : Tendsto (Prod.snd : Run → Box) (sequence F) F := by
  refine tendsto_def.mpr fun s hs => ?_
  change ∀ᶠ u in sequence F, u.2 ∈ s
  rw [sequence,eventually_curry_iff]
  exact Eventually.of_forall fun _ => hs

theorem distance (F : Filter Box) : Tendsto (fun s : Run => 2/(s.1:ℝ)) (sequence F) (𝓝 0) := by
  have hh : Tendsto (Prod.fst : Run → ℕ) (sequence F) atTop := by
    rw [tendsto_atTop]
    intro N
    rw [sequence,eventually_curry_iff]
    exact (eventually_ge_atTop N).mono fun _ h => Eventually.of_forall fun _ => h
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hh)

theorem exists_run (h : Limit q F C) : (sequence F).NeBot := by
  have := h.proper
  refine ⟨fun he => ?_⟩
  have ht : ∀ᶠ _ in sequence F, False := by rw [he]; simp
  exact (eventually_curry_iff.mp ht).exists.choose_spec.exists.choose_spec

theorem lower_run (h : Limit q F C) {η : ℝ} (he : 0 < η) (j : Fin n) :
    ∀ᶠ s in sequence F, 10^(-8:ℤ) * (m*q.J) ≤
      work q s.2 (test j s) η / scale n s.1 (width s.1) := by
  let a := max 131072 (1/η)
  have ha : 131072 ≤ a := le_max_left ..
  have hu : 1 ≤ a*η := (div_le_iff₀ he).mp (le_max_right ..)
  rw [sequence,eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (threshold n a))] with R hp ht
  change ∀ᶠ u in F, 10^(-8:ℤ)*(m*q.J) ≤ work q u (trial j u.d R (width R)) η / scale n R (width R)
  exact fixed_lower (k:=R^3) (R:=R) h he ha hu j hp ht (wide_width R)

end HHM.RT.Rod
