module

public import Mirror.Monotone
public import Mirror.Arithmetic
public import Mirror.Tangential
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The constant profile maximizes the normalized Abel response at nonzero thermal harmonics. -/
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

open Transverse (Flat totals maximum)
variable {u : Box} {ν : ℝ} (h : q.Fits u) (hv : 0 < ν) (hh : Harmonic u.β ν)
include h hv hh

theorem step_bound (a : Fin n) (b : Cycle u.d) (k : Trans a) (f : Grid n u.d → ℝ) :
    2*profile q k.val u ν f ≤ profile q k.val u ν (duplicate a b f false) +
      profile q k.val u ν (duplicate a b f true) := by
  obtain ⟨hp,hs⟩ := geometry a b m u.k q.r q.t q.ξ h.he q.ht.le q.hx.le q.ω q.γ
  simp only [profile,flow,full_tangent a b m u.k q.r q.t q.ξ k,duplicate,graft_left,graft_right]
  exact comparison (q.symm u) hp hs (by linarith only [h.late]) hv hh
    (parallel_skew ..) (parallel_skew ..)

theorem peak (j : Fin n) (f : Grid n u.d → ℝ) (hf : Flat j f) :
    profile q j u ν f ≤ (∑ x, f x ^ 2) * ∑ z, localR q j j u z ν := by
  let M := ∑ z, localR q j j u z ν
  let G := fun g : Grid n u.d → ℝ => profile q j u ν g - (∑ x, g x ^ 2)*M
  apply sub_nonpos.mp
  refine maximum j G (fun v => ?_) ?_ f hf
  · unfold G M
    rw [uniform_sum q j u hv,sum_const,card_univ,nsmul_eq_mul,cellsCount]
    exact le_of_eq (by ring)
  intro g a b _ hne
  have hz := step_bound h hv hh a b ⟨j,hne⟩ g
  have hu := congrArg (· * M) (totals a b g (fun v => v ^ 2))
  unfold G
  change 2*profile q j u ν g ≤ profile q j u ν _ + profile q j u ν _ at hz
  linarith only [hz,hu]

theorem box_minimum (i j : Fin n) (hne : i ≠ j) (p : ℝ) :
    boxKernel q j u (fun _ => 1) ν ≤ boxKernel q j u (cosWave i p) ν := by
  have hc : Flat j (cosWave (d:=u.d) i p) := fun x => by
    simp only [cosWave,angle,step,ite_eq_right hne]
  have hs : Flat j (sinWave (d:=u.d) i p) := fun x => by
    simp only [sinWave,angle,step,ite_eq_right hne]
  have he := add_le_add (peak h hv hh j _ hc) (peak h hv hh j _ hs)
  rw [modes_sum q j u hv,← add_mul,← sum_add_distrib] at he
  have hu (x : Grid n u.d) : cosWave i p x ^ 2 + sinWave i p x ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  simp only [hu,sum_const,nsmul_eq_mul,card_univ,mul_one] at he
  simp only [boxKernel,one_mul]
  exact sub_le_sub_left (le_of_mul_le_mul_left he (volume_pos ..)) _

end HHM.RT
