module

public import Mirror.Basic
public import Plaquette.MirrorExp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Peierls fields on one coordinate direction. A line of sources at
b−1 twists precisely the bonds entering the b plane. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor
open Plaquette.Crystal Plaquette.Mirror
open scoped Kronecker
namespace HHM.Wind
set_option synthInstance.maxSize 8192

variable {I : Type} {n d m : ℕ}

def tilt (A : Sq I) (x : ℝ) :=
  (phase (1/2) x - 1) • liftR A + (phase (-(1/2)) x - 1) • liftR Aᵀ

theorem tilt_zero (A : Sq I) : tilt A 0 = 0 := by simp [tilt,phase_at_zero]

theorem charged (A : Sq I) (x : ℝ) : chargedHop A x = chargedHop A 0 + tilt A x := by
  simp only [chargedHop,tilt,sub_smul,one_smul,neg_zero,zero_div,Complex.ofReal_zero,
    zero_mul,Complex.exp_zero,phase,show (1:ℝ)/2*x=x/2 by ring,
    show -((1:ℝ)/2)*x= -x/2 by ring]
  abel

theorem tilt_sum {J : Type} [Fintype J] (f : J → Sq I) (x : ℝ) :
    tilt (∑ i, f i) x = ∑ i, tilt (f i) x := by
  simp only [tilt,liftR_sum,transpose_sum,Finset.smul_sum,sum_add_distrib]

variable (a : Fin n) (b : Cycle d) (m K : ℕ) (ω r t γ ξ : ℝ)

def alongAxis (a : Fin n) (f : Grid n d → ℝ) (i : Fin n) (x : Grid n d) : ℝ :=
  if i = a then f x else 0

def thread (a : Fin n) (b : Cycle d) (x : ℝ) :=
  alongAxis a (fun y : Grid n d => if y a = b-1 then x else 0)

theorem adjust (A : Fin n → Grid n d → ℝ) :
    -peierls m K ω r t γ ξ A =
      -liftR (ham n d m K ω r t γ ξ) +
        ∑ i, ∑ x, tilt (directed m K r t ξ i x) (A i x) := by
  rw [← zero_field]
  simp only [peierls,Pi.zero_apply]
  have he (i : Fin n) (x : Grid n d) :=
    charged (directed m K r t ξ i x) (A i x)
  simp only [he,sum_add_distrib]
  abel

theorem adjust_axis (f : Grid n d → ℝ) :
    -peierls m K ω r t γ ξ (alongAxis a f) =
      -liftR (ham n d m K ω r t γ ξ) +
        ∑ x, tilt (directed m K r t ξ a x) (f x) := by
  rw [adjust,sum_eq_single_of_mem a (mem_univ _)]
  · simp [alongAxis]
  intro i _ ha
  simp [alongAxis,ha,tilt_zero]

theorem adjust_thread (x : ℝ) :
    -peierls m K ω r t γ ξ (thread a b x) =
      -liftR (ham n d m K ω r t γ ξ) +
        tilt (∑ y, directed m K r t ξ a (faceR a b 0 y)) x := by
  rw [thread,adjust_axis,tilt_sum,← Equiv.sum_comp (flat a d).symm,Fintype.sum_prod_type]
  change _ + (∑ z, ∑ y, tilt (directed m K r t ξ a (cell a z y))
    (if cell a z y a = b-1 then x else 0)) = _
  rw [sum_eq_single_of_mem (b-1) (mem_univ _)]
  · simp [cell_ax,faceR,Crystal.back]
  intro z _ hz
  simp [cell_ax,hz,tilt_zero]

end HHM.Wind
