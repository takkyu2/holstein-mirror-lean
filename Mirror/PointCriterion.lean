module

public import Mirror.Signal
public import Mirror.Flat
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! From decay of lattice differences to a unique limit in all directions. The argument works directly with the possibly nonsymmetric cross-correlation between two labels. -/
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

variable {q : Params n m} {F : Filter Box} {C : Data n m}
    {a b : Fin m} {u : Point n → ℝ}

def Vanish (u : Point n → ℝ) (v : Point n) :=
  Tendsto (fun z => u z - u (z-v)) cofinite (𝓝 0)

theorem Vanish.compose {x y : Point n} (h : Vanish u x) (g : Vanish u y) :
    Vanish u (x+y) := by
  have ht : Tendsto (fun z => z-x) cofinite cofinite :=
    Function.Injective.tendsto_cofinite (fun _ _ hh => sub_left_inj.mp hh)
  unfold Vanish at *
  simpa only [Function.comp_def,sub_add_sub_cancel,sub_sub,zero_add] using h.add (g.comp ht)

theorem Vanish.reverse {x : Point n} (h : Vanish u x) : Vanish u (-x) := by
  have ht : Tendsto (fun z => z+x) cofinite cofinite :=
    Function.Injective.tendsto_cofinite (fun _ _ hh => add_right_cancel hh)
  unfold Vanish at *
  simpa only [Function.comp_def,sub_neg_eq_add,add_sub_cancel_right,neg_sub,neg_zero] using
    (h.comp ht).neg

def Gradients (u : Point n → ℝ) := ∀ i : Fin n, Vanish u (unit i)

theorem Gradients.all (h : Gradients u) : ∀ v, Vanish u v := by
  refine grid_induct (Vanish u) ?_ (fun _ i he => he.compose (h i)) ?_
  · simp [Vanish]; exact tendsto_const_nhds
  intro _ i he
  rw [sub_eq_add_neg]
  exact he.compose (h i).reverse

theorem smooth_away (h : Gradients (C a b)) {R : Type} [Fintype R] [Nonempty R]
    (p : R → Point n) :
    Tendsto (fun z => C a b z - smooth C a b p z) cofinite (𝓝 0) := by
  have he : Tendsto (fun z => avg fun i => C a b z - C a b (z - p i))
      cofinite (𝓝 (avg fun _ : R => (0:ℝ))) :=
    avg_limit fun i => h.all (p i)
  simpa only [smooth,avg_sub,avg_const] using he

theorem Params.dim (q : Params n m) : 0 < n := by
  obtain ⟨ω,r,g,γ,ξ,row,_⟩ := q
  cases row <;> decide

theorem Limit.unique (h : Limit q F C) (hg : Gradients (C a b)) :
    ∃ c, 0.003 ≤ c ∧ Tendsto (C a b) cofinite (𝓝 c) := by
  have : Nonempty (Fin n) := ⟨⟨0,q.dim⟩⟩
  have hca : Cauchy (Filter.map (C a b) cofinite) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε he
    have hp : 0 < ε/4 := by positivity
    obtain ⟨R,fr,hr,p,hp'⟩ := h.flat a b hp
    let S : Set (Point n) := {z | |C a b z - smooth C a b p z| < ε/4}
    have hh : S ∈ (cofinite : Filter (Point n)) := by
      have hu := Metric.tendsto_nhds.mp (smooth_away hg p) _ hp
      simp only [Real.dist_eq,sub_zero] at hu
      exact hu
    refine ⟨C a b '' S,image_mem_map hh,?_⟩
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
    rw [Real.dist_eq]
    change |C a b z - smooth C a b p z| < ε/4 at hz
    change |C a b w - smooth C a b p w| < ε/4 at hw
    rw [abs_sub_comm] at hw
    exact (abs_sub_le _ (smooth C a b p z) _).trans_lt
      ((add_lt_add_of_lt_of_le hz ((abs_sub_le _ (smooth C a b p w) _).trans
        (add_le_add (hp' z w) hw.le))).trans_le (by linarith))
  obtain ⟨c,hc⟩ := cauchy_iff_exists_le_nhds.mp hca
  change Tendsto (C a b) cofinite (𝓝 c) at hc
  refine ⟨c,?_,hc⟩
  by_contra! ho
  exact h.signal a b ((hc.eventually (gt_mem_nhds ho)).mono fun _ ht => not_le.mpr ht)

end HHM.Ground
