module

public import Mirror.Specification
public import Mirror.MatchModel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The current has one factor of the electronic charge, the stress two. These are actual derivatives of the signed hopping. -/
@[expose] public section
noncomputable section
open Matrix Finset Filter Topology
open scoped Kronecker
open scoped Matrix.Norms.L2Operator

namespace Mirror
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]

def harmonic (a : ℂ) (s : ℝ) := Complex.exp ((s:ℂ)*a)

theorem harmonic_der (a : ℂ) (s : ℝ) :
    HasDerivAt (harmonic a) (harmonic a s * a) s := by
  simpa only [harmonic,Complex.ofReal_one,one_mul] using!
    (((hasDerivAt_id' s).ofReal_comp.mul_const a).cexp)

def slope (M : Sq I) (s : ℝ) : CM I :=
  -((harmonic (Complex.I/2) s * (Complex.I/2)) • liftR M +
    (harmonic (-(Complex.I/2)) s * (-(Complex.I/2))) • liftR Mᵀ)

theorem velocity (M : Sq I) (s : ℝ) :
    HasDerivAt (fun u => -chargedHop M u) (slope M s) s := by
  have h : (fun u => -chargedHop M u) =
      fun u => -(harmonic (Complex.I/2) u • liftR M + harmonic (-(Complex.I/2)) u • liftR Mᵀ) := by
    funext u
    simp only [chargedHop,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_neg,harmonic]
    ring_nf
  rw [h]
  exact (((harmonic_der (Complex.I/2) s).smul_const (liftR M)).add
    ((harmonic_der (-(Complex.I/2)) s).smul_const (liftR Mᵀ))).neg

omit [Fintype I] [DecidableEq I] in
theorem slope_zero (M : Sq I) : slope M 0 = Complex.I • liftR ((1/2:ℝ) • (Mᵀ-M)) := by
  ext i j
  simp [slope,harmonic,liftR]
  ring

theorem acceleration (M : Sq I) : HasDerivAt (slope M) (liftR ((1/4:ℝ) • (M+Mᵀ))) 0 := by
  let a := Complex.I/2
  have hh := ((((harmonic_der a 0).mul_const a).smul_const (liftR M)).add
    (((harmonic_der (-a) 0).mul_const (-a)).smul_const (liftR Mᵀ))).neg
  have hs : a*a = -(1/4:ℂ) := by
    rw [show a*a = Complex.I*Complex.I/4 by unfold a; ring,
      Complex.I_mul_I,neg_div]
  have he : -((harmonic a 0*a*a) • liftR M + (harmonic (-a) 0*(-a)*(-a)) • liftR Mᵀ) =
      liftR ((1/4:ℝ) • (M+Mᵀ)) := by
    ext i j
    simp [harmonic,hs,liftR]
    ring
  rw [he] at hh
  exact hh

theorem normalization (n d m : ℕ) (r t ξ : ℝ) : Normalization n d m r t ξ := by
  intro K j x
  dsimp only [current,stress]
  rw [directed_id,links_id,← HHM.sum_directions]
  constructor
  · rw [← slope_zero]
    exact velocity _ _
  have he (M : Sq (States (Site n d m) K)) :
      deriv (fun u => -chargedHop M u) = slope M := funext fun s => (velocity M s).deriv
  rw [he]
  exact acceleration _

end Mirror
