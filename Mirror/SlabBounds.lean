module

public import Mirror.Slab
public import Mirror.Cubic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Bounds for the measured quadratic form. At each fixed β a
constant contact bound suffices after transverse averaging. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Crystal.Layer
open Plaquette.Lattice.Time
namespace HHM.Slab
set_option synthInstance.maxSize 8192
variable {n d m K N P : ℕ} {ω r t γ ξ β δ : ℝ}

open Test

theorem delay_range {s : ℝ} (hs : 0 ≤ s) (hb : N*s ≤ β) (i j : Fin N) :
    0 ≤ Lag.delay s i j ∧ Lag.delay s i j ≤ β := by
  rw [Lag.delay]
  exact ⟨by positivity,(mul_le_mul_of_nonneg_right
    (show (gapBins i.val j.val : ℝ) ≤ (N:ℝ) by
      exact_mod_cast (show gapBins i.val j.val ≤ N by unfold gapBins; omega)) hs).trans hb⟩

theorem lower_upper {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {H A : Sq I} {s : ℝ} (hh : H.IsSymm) (ha : Aᵀ = A)
    (hs : 0 ≤ s) (hb : N*s ≤ β) (hn : 0 < N) :
    0 ≤ Lag.average H β s N A A ∧ Lag.average H β s N A A ≤ ‖A‖^2 := by
  unfold Lag.average
  constructor
  · exact (Lag.mean_const hn 0).symm.le.trans (Lag.mean_mono fun i j => time_lower hh ha _ _)
  have hu := (le_abs_self _).trans (((law hh β).bound (A*A)).trans (norm_mul_le A A))
  rw [← sq ‖A‖] at hu
  refine le_trans ?_ (Lag.mean_const hn _).le
  exact Lag.mean_mono fun i j => (time_upper hh (delay_range hs hb i j).1
    (delay_range hs hb i j).2 ha).trans hu

theorem plain (K : ℕ) :
    Adjusted K site (probe (X:=Grid n d) (m:=m) K site) :=
  ⟨probe_sym K _,fun _ => by norm_num⟩

theorem small_mass (sh : Shape n d m γ ξ)
    (hw : 1 ≤ ω) (hr : r^2*ω = 1) (hk : Atom.Accurate K ω r)
    (ht : |t| ≤ 10^(-50:ℤ)) (hs : Sampled ω r P δ)
    (hb : N*span ≤ β) (hn : (10:ℝ)^95 ≤ N)
    (f : Profile n d) (hf : ∑ x, |f x| ≤ 2) :
    -1 ≤ Test.Q n d m K N P ω r t γ ξ β δ f ∧
    Test.Q n d m K N P ω r t γ ξ β δ f ≤ 2 := by
  have hi := sh.ready hw hr hk ht
  have he := weighted hi hs (plain K) (hermitian ..) hb hn f
  have hn' : 0 < N := by exact_mod_cast (show (0:ℝ) < N by linarith)
  have ht' := lower_upper (hermitian n d m K ω r t γ ξ)
    (mix_sym (probe_sym K (m:=m) site) f) span_pos.le hb hn'
  have hh := (mix_bound (probe_norm (m:=m) sh.pos K site) f).trans
    (show (∑ x, |f x|)*(1/2:ℝ) ≤ 1 by linarith)
  have hc := pow_le_pow_left₀ (by positivity) hf 2
  unfold Test.Q experiment
  norm_num at he
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,ht'.1,ht'.2,
    pow_le_pow_left₀ (norm_nonneg _) hh 2,hc]

theorem two_sites {X : Type} [Fintype X] [DecidableEq X] (x y : X) :
    ∑ z, |(atomAt x - atomAt y) z| ≤ 2 := by
  refine (sum_le_sum (fun i _ => abs_sub (atomAt x i) (atomAt y i))).trans ?_
  have he (a : X) : ∑ z, |atomAt a z| = 1 := by
    simp [atomAt,apply_ite abs]
  rw [sum_add_distrib,he,he]
  norm_num

end HHM.Slab
