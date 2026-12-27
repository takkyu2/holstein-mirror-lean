module

public import Mirror.Lists
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! True pointwise order in every direction of the square or cubic lattice. Only one off-site pair function needs to converge locally for the implication to apply. -/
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

theorem extract {P : Point n → Prop} (i : Fin n) (N : ℕ)
    (h : ∃ᶠ z in cofinite, P z) :
    ∃ p : Fin (N+1) → Point n, Function.Injective p ∧
      (∀ j, p j ≠ 0) ∧ (∀ j, p j ≠ unit i) ∧ ∀ j, P (p j) := by
  let S := {z | P z ∧ z ≠ 0 ∧ z ≠ unit i}
  have hu : S.Infinite := by
    intro hf
    apply (h.and_eventually ((eventually_cofinite_ne 0).and (eventually_cofinite_ne (unit i))))
    exact eventually_cofinite.mpr (hf.subset fun _ hh => not_not.mp hh)
  let e := Set.Infinite.natEmbedding S hu
  refine ⟨fun j => (e j.val).val,?_,fun j => (e j.val).property.2.1,
    fun j => (e j.val).property.2.2,fun j => (e j.val).property.1⟩
  exact fun _ _ h' => Fin.ext (e.injective (Subtype.ext h'))

variable {q : Params n m} {F : Filter Box} {C : Data n m}

theorem Limit.gradients (h : Limit q F C) (a b : Fin m) : Gradients (C a b) := by
  intro i
  rw [Vanish,Metric.tendsto_nhds]
  intro ε he
  simp only [Real.dist_eq,sub_zero]
  obtain ⟨N,hN⟩ := h.lists a b i he
  by_contra hh
  have hn : ∃ᶠ z in cofinite, diff C a b i z ≤ -ε ∨ ε ≤ diff C a b i z := by
    apply (show ∃ᶠ z in cofinite, ¬|diff C a b i z| < ε from
      fun h' => hh (h'.mono fun _ hx => not_not.mp hx)).mono
    intro z hz
    rw [abs_lt,not_and_or,not_lt,not_lt] at hz
    exact hz
  rcases frequently_or_distrib.mp hn with lo|hi
  · obtain ⟨p,hp,hz,hi,hv⟩ := extract i N lo
    exact (not_lt.mpr (avg_le (A:=diff C a b i ∘ p) hv)) (abs_lt.mp (hN p hp hz hi)).1
  obtain ⟨p,hp,hz,hu,hv⟩ := extract i N hi
  have hh' : ε ≤ avg (diff C a b i ∘ p) :=
    (avg_const (X:=Fin (N+1)) ε).symm.le.trans (avg_mono hv)
  exact not_lt.mpr hh' (abs_lt.mp (hN p hp hz hu)).2

theorem Limit.order (h : Limit q F C) (a b : Fin m) :
    ∃ c, 0.003 ≤ c ∧ Tendsto (C a b) cofinite (𝓝 c) :=
  h.unique (h.gradients a b)

variable {ι : Type} {f : Filter ι} {D : ι → ℕ} {β : ι → ℝ}

def Converges (q : Params n m) (f : Filter ι) (D : ι → ℕ) (β : ι → ℝ)
    (a b : Fin m) (u : Point n → ℝ) :=
  ∀ z, z ≠ 0 →
    Tendsto (fun j => physical (D j) q.ω q.r q.t q.γ q.ξ (β j) a b z) f (𝓝 (u z))

theorem Joint.order (h : Joint f D β) {a b : Fin m} {u : Point n → ℝ}
    (hu : Converges q f D β a b u) :
    ∃ c, 0.006 * Atom.franck q.r ^ 2 ≤ c ∧ Tendsto u cofinite (𝓝 c) := by
  obtain ⟨g,hg,h',C,hC⟩ := h.cluster q
  obtain ⟨c,hc,ht⟩ := (h'.limit hC).order a b
  have := h'.proper
  refine ⟨2*Atom.franck q.r ^ 2*c,?_,(ht.const_mul _).congr' ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (Atom.franck q.r))]
  filter_upwards [eventually_cofinite_ne 0] with z hz
  exact tendsto_nhds_unique (h'.physical_limit hC a b hz) ((hu z hz).mono_left hg)

theorem Joint.off_site (h : Joint f D β) (q : Params n m) :
    ∃ g ≤ f, Joint g D β ∧ ∃ u : Data n m, ∀ a b, Converges q g D β a b (u a b) := by
  obtain ⟨g,hg,h',C,hC⟩ := h.cluster q
  exact ⟨g,hg,h',fun a b z => 2*Atom.franck q.r ^ 2*C a b z,
    fun a b _ hz => h'.physical_limit hC a b hz⟩

end HHM.Ground
