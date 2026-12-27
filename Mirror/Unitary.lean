module

public import Mirror.Differentiate
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The limits form a strongly continuous unitary group on the complexification of the full kernel Hilbert space. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
namespace HHM.Full.Tower
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {M : ℕ → Type} {Ω : Type} {T : Tower M Ω}
  [DecidableEq Ω] [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
    {A B H : ∀ k, Sq (M k)} {k l n : ℕ} {R : ℝ}

open HHM.RT
variable {X Y : End Ω}

variable {C S : ℝ → End Ω} (h : T.Oscillation H C S)
include h

theorem Oscillation.zero (u : HS Ω) : C 0 u = u ∧ S 0 u = 0 := by
  have hc := view_at_zero (f:=Real.cos) h.domain h.cos u
  have hs := view_at_zero (f:=Real.sin) h.domain h.sin u
  simpa using And.intro hc hs

theorem Oscillation.add (s t : ℝ) (u : HS Ω) :
    C (s+t) u = C s (C t u) - S s (S t u) ∧
    S (s+t) u = S s (C t u) + C s (S t u) := by
  have hc := h.cos (s+t)
  have hs := h.sin (s+t)
  simp only [ct_add] at hc
  simp only [st_add] at hs
  constructor
  · rw [hc.unique (((h.cos s).mul (h.cos t)).sub ((h.sin s).mul (h.sin t)))]
    rfl
  rw [hs.unique (((h.sin s).mul (h.cos t)).add ((h.cos s).mul (h.sin t)))]
  rfl

theorem Oscillation.neg (s : ℝ) (u : HS Ω) :
    C (-s) u = C s u ∧ S (-s) u = -S s u := by
  have hc := h.cos (-s)
  have hs := h.sin (-s)
  simp only [ct_neg] at hc
  simp only [st_neg] at hs
  have he : T.Realizes (fun k => -sinOp (h.domain.1 k) s) (-(S s)) := by
    intro B v hv
    have hh (k) (D : Sq (M k)) : put (T.loc k) (-D) = -put (T.loc k) D := by
      simp only [put,Matrix.neg_apply,lp.single_neg,sum_neg_distrib]
    unfold vector
    simpa only [Matrix.neg_mul,hh,vector,_root_.neg_apply] using ((h.sin s) hv).neg
  rw [hc.unique (h.cos s),hs.unique he]
  exact ⟨rfl,rfl⟩

theorem Oscillation.symm (s : ℝ) (u v : HS Ω) :
    inner ℝ (C s u) v = inner ℝ u (C s v) ∧
    inner ℝ (S s u) v = inner ℝ u (S s v) := by
  constructor
  · apply (h.cos s).adj
    simpa only [cosOp,func_tr] using h.cos s
  apply (h.sin s).adj
  simpa only [sinOp,func_tr] using h.sin s

theorem Oscillation.norm (s : ℝ) (u v : HS Ω) :
    ‖C s u - S s v‖^2 + ‖S s u + C s v‖^2 = ‖u‖^2 + ‖v‖^2 := by
  have hm (w : HS Ω) :
      C s (C s w) + S s (S s w) = w ∧ C s (S s w) = S s (C s w) := by
    obtain ⟨hc,hs⟩ := h.add s (-s) w
    rw [add_neg_cancel,(h.zero w).1,(h.neg s w).1,(h.neg s w).2,map_neg,sub_neg_eq_add] at hc
    rw [add_neg_cancel,(h.zero w).2,(h.neg s w).1,(h.neg s w).2,map_neg,← sub_eq_add_neg] at hs
    exact ⟨hc.symm,(sub_eq_zero.mp hs.symm).symm⟩
  have hh (w : HS Ω) : ‖C s w‖^2 + ‖S s w‖^2 = ‖w‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
      (h.symm s w _).1,(h.symm s w _).2,← inner_add_right,(hm w).1,real_inner_self_eq_norm_sq]
  rw [norm_sub_sq_real,norm_add_sq_real,(h.symm s u _).1,(h.symm s u _).2,(hm v).2]
  linarith only [hh u,hh v]

variable [∀ k, Nonempty (M k)]
theorem Oscillation.continuous (u : HS Ω) :
    Continuous (fun s => C s u) ∧ Continuous (fun s => S s u) := by
  have hc := view_zero h.domain Real.continuous_cos Real.abs_cos_le_one h.cos u
  have hs := view_zero h.domain Real.continuous_sin Real.abs_sin_le_one h.sin u
  rw [(h.zero u).1] at hc
  rw [(h.zero u).2] at hs
  have he (t : ℝ) : Tendsto (fun s => s-t) (𝓝 t) (𝓝 0) := by
    simpa only [id_eq,sub_self] using (tendsto_id (x:=𝓝 t)).sub_const t
  constructor
  · rw [continuous_iff_continuousAt]
    intro t
    have hw := (((C t).continuous.tendsto _).comp (hc.comp (he t))).sub
      (((S t).continuous.tendsto _).comp (hs.comp (he t)))
    rw [map_zero,sub_zero] at hw
    refine hw.congr fun s => ?_
    simpa only [Function.comp_apply,add_comm t,sub_add_cancel] using (h.add t (s-t) u).1.symm
  rw [continuous_iff_continuousAt]
  intro t
  have hw := (((S t).continuous.tendsto _).comp (hc.comp (he t))).add
    (((C t).continuous.tendsto _).comp (hs.comp (he t)))
  rw [map_zero,add_zero] at hw
  refine hw.congr fun s => ?_
  simpa only [Function.comp_apply,add_comm t,sub_add_cancel] using (h.add t (s-t) u).2.symm

end HHM.Full.Tower
