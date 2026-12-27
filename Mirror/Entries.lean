module

public import Mirror.Strong
public import Mirror.LinearField
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Entries of the full infinite matrix and of the strong operator limit. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
namespace HHM.Full

theorem atLimit {Ω : Type} {u : ℕ → HS Ω} {v : HS Ω}
    (hv : Tendsto u atTop (𝓝 v)) (x y : Ω) :
    Tendsto (fun k => u k (x,y)) atTop (𝓝 (v (x,y))) :=
  ((lp.lipschitzWith_one_eval (E:=fun _ : Ω×Ω => ℝ) 2 (x,y)).continuous.tendsto _).comp hv

namespace Tower
variable {M : ℕ → Type} {Ω : Type} (T : Tower M Ω)
variable [DecidableEq Ω] [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
    {A B : ∀ k, Sq (M k)} {k l n : ℕ} {C : ℝ}


omit [DecidableEq Ω] [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)] in
theorem enclosed (x : Ω) : ∀ᶠ k in atTop, ∃ i, T.loc k i = x := by
  obtain ⟨n,a,rfl⟩ := T.cover x
  filter_upwards [eventually_ge_atTop n] with k h
  exact ⟨T.more h a,T.agree h a⟩

omit [DecidableEq Ω] [∀ k, DecidableEq (M k)] in
theorem allPoints : Tendsto (fun k => univ.map (T.loc k)) atTop atTop := by
  refine tendsto_atTop.mpr fun b => (Finset.eventually_all b).mpr ?_
  intro x _
  filter_upwards [T.enclosed x] with k h
  obtain ⟨a,rfl⟩ := h
  exact mem_map.mpr ⟨a,mem_univ _,rfl⟩

def entry (A : ∀ k, Sq (M k)) (x y : Ω) :=
  limUnder atTop (fun k => T.vector A k (x,y))

omit [∀ k, DecidableEq (M k)] in
theorem entry_loc (ha : T.MatrixField A) (n : ℕ) (i j : M n) :
    T.entry A (T.loc n i) (T.loc n j) = A n i j := by
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with k h
  simp only [vector,← T.agree h,put_at,T.entries ha h]

end Tower
end HHM.Full
