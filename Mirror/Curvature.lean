module

public import Mirror.Partition
public import Mirror.Witness
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Second derivatives at zero for the physical free energy,
including the sign of the curvature at a maximum of the trace. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
open scoped Kronecker
namespace HHM.Full
set_option synthInstance.maxSize 8192

def curvature (f : ℝ → ℝ) := deriv (deriv f) 0

structure Twice (f : ℝ → ℝ) (c : ℝ) : Prop where
  first : Differentiable ℝ f
  second : HasDerivAt (deriv f) c 0

variable {f g : ℝ → ℝ} {a b β : ℝ}
namespace Twice

theorem of_smooth (h : ContDiff ℝ ⊤ f) : Twice f (curvature f) := by
  obtain ⟨h₁,_,h₂⟩ := contDiff_succ_iff_deriv (n:=1) |>.mp (h.of_le le_top)
  exact ⟨h₁,((h₂.differentiable one_ne_zero) 0).hasDerivAt⟩

theorem scale (h : Twice f a) (c : ℝ) : Twice (fun x => c*f x) (c*a) := by
  have he : deriv (fun x => c*f x) = fun x => c * deriv f x :=
    funext fun x => ((h.first x).hasDerivAt.const_mul c).deriv
  exact ⟨fun x => ((h.first x).hasDerivAt.const_mul c).differentiableAt,by
    rw [he]; exact h.second.const_mul c⟩

theorem sub (h : Twice f a) (k : Twice g b) : Twice (fun x => f x - g x) (a-b) := by
  have he : deriv (fun x => f x - g x) = deriv f - deriv g :=
    funext fun x => ((h.first x).hasDerivAt.sub (k.first x).hasDerivAt).deriv
  exact ⟨h.first.sub k.first,he.symm ▸ h.second.sub k.second⟩

theorem compose (h : Twice f a) (c : ℝ) : Twice (fun x => f (c*x)) (c^2*a) := by
  have he : deriv (fun x => f (c*x)) = fun x => c * deriv f (c*x) :=
    funext fun x => deriv_comp_mul_left c f x
  refine ⟨fun x => (h.first _).comp x ((hasDerivAt_id' x).const_mul c).differentiableAt,?_⟩
  rw [he,show c^2*a = c*(a*(c*1)) by ring]
  have ha : HasDerivAt (deriv f) a ((fun x => c*x) 0) := by simpa using h.second
  exact (ha.comp (0:ℝ) ((hasDerivAt_id' _).const_mul c)).const_mul c

theorem sum {I : Type} [Fintype I] {F : I → ℝ → ℝ} {q : I → ℝ} (h : ∀ i, Twice (F i) (q i)) :
    Twice (fun x => ∑ i, F i x) (∑ i, q i) := by
  have he : deriv (fun x => ∑ i, F i x) = fun x => ∑ i, deriv (F i) x :=
    funext fun x => (HasDerivAt.fun_sum (A:=F) (A':=fun i => deriv (F i) x)
      (fun i _ => ((h i).first x).hasDerivAt)).deriv
  refine ⟨Differentiable.fun_sum (fun i _ => (h i).first),?_⟩
  rw [he]
  exact HasDerivAt.fun_sum (fun i _ => (h i).second)

theorem positive (h : Twice f a) (hz : f 0 = 0) (hp : ∀ x, 0 ≤ f x) : 0 ≤ a := by
  by_contra! hneg
  have hm : IsLocalMin f 0 := Eventually.of_forall (fun x => hz.le.trans (hp x))
  obtain ⟨u,hu,hh⟩ := Mirror.near_zero h.first hz hm.deriv_eq_zero h.second
    (by simpa using hneg : a < 2*0)
  have hh' := hh (u/2) ⟨by linarith,by linarith⟩
  linarith only [hh',hp (u/2)]

end Twice

def free (β : ℝ) (Z : ℝ → ℝ) (s : ℝ) := -Real.log (Z s)/β

theorem free_twice (h : Twice f a) (hz : ∀ x, 0 < f x) (h₀ : deriv f 0 = 0) (β : ℝ) :
    Twice (free β f) (-a/f 0/β) := by
  have he (x) := ((((h.first x).hasDerivAt.log (hz _).ne').fun_neg).div_const β)
  have hh : deriv (free β f) = fun x => -(deriv f x/f x)/β := funext fun x => (he x).deriv
  refine ⟨fun x => (he x).differentiableAt,?_⟩
  rw [hh]
  have hu := (h.second.fun_div (h.first 0).hasDerivAt (hz _).ne').fun_neg.div_const β
  convert hu using 1
  rw [h₀]
  have hp := (hz 0).ne'
  congr 1
  field_simp
  ring

end HHM.Full
