module

public import Mirror.Slices
public import Mirror.GibbsLimit
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The limiting heat kernel is symmetric and satisfies the heat
semigroup identity as an unconditional sum over the entire basis. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
namespace HHM.Full

namespace Tower
variable {M : ℕ → Type} {Ω : Type} (T : Tower M Ω)
variable [DecidableEq Ω] [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
    {A B : ∀ k, Sq (M k)} {k l n : ℕ} {C : ℝ}

variable {H : ∀ k, Sq (M k)} {t s : ℝ} {u v w : HS Ω}

theorem limit_sym (hh : ∀ k, (H k).IsSymm) (hu : Tendsto (T.lifted H t) atTop (𝓝 u))
    (x y : Ω) : u (x,y) = u (y,x) := by
  apply tendsto_nhds_unique (atLimit hu x y)
  apply (atLimit hu y x).congr'
  filter_upwards [T.enclosed x,T.enclosed y] with k hx hy
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  simp only [lifted,put_at]
  change (heat (H k) t)ᵀ i j = _
  rw [heat_tr,(hh k).eq]

omit [∀ k, DecidableEq (M k)] in
theorem compose (hu : Tendsto (T.vector A) atTop (𝓝 u))
    (hv : Tendsto (T.vector B) atTop (𝓝 v))
    (hw : Tendsto (T.vector (fun k => A k * B k)) atTop (𝓝 w)) (x y : Ω) :
    HasSum (fun z => u (x,z) * v (z,y)) (w (x,y)) := by
  have hh := (((rowVec x).continuous.tendsto _).comp hu).inner (𝕜:=ℝ)
    (((colVec y).continuous.tendsto _).comp hv)
  have he : inner ℝ (rowVec x u) (colVec y v) = w (x,y) := by
    apply tendsto_nhds_unique hh
    apply (atLimit hw x y).congr'
    filter_upwards [T.enclosed x,T.enclosed y] with k hx hy
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    simp only [Function.comp_def,vector,put_at,finite_dot]
  rw [← he]
  exact dot_eq x y u v

theorem semigroup (hu : Tendsto (T.lifted H t) atTop (𝓝 u))
    (hv : Tendsto (T.lifted H s) atTop (𝓝 v))
    (hw : Tendsto (T.lifted H (t+s)) atTop (𝓝 w)) (x y : Ω) :
    HasSum (fun z => u (x,z) * v (z,y)) (w (x,y)) :=
  T.compose (A:=fun k => heat (H k) t) (B:=fun k => heat (H k) s) hu hv
    (by simp only [← heat_add]; exact hw) x y

theorem diagonal_sum (hh : ∀ k, (H k).IsSymm)
    (hu : Tendsto (T.lifted H t) atTop (𝓝 u))
    (hw : Tendsto (T.lifted H (t+t)) atTop (𝓝 w)) :
    HasSum (fun x => w (x,x)) (‖u‖^2) := by
  have he (x : Ω) : HasSum (fun y => u (x,y)^2) (w (x,x)) := by
    have h := T.semigroup hu hu hw x x
    simp_rw [fun y => T.limit_sym hh hu y x,← sq] at h
    exact h
  exact (hs_sum u).prod_fiberwise he

end Tower
end HHM.Full
