module

public import Mirror.ExchangeRT
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Arithmetic reflection comparison for an arbitrary pair of real skew half currents. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open scoped Kronecker
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] {u : Signed (I × I) J} {P Q : X → X → Sq J} {H : Sq J}

variable {β ν : ℝ}
theorem abel_add (h : H.IsSymm) (β : ℝ) (hv : 0 < ν) (A B C : Sq J) :
    abel H β ν (A+B) C = abel H β ν A C + abel H β ν B C := by
  simp only [abel_modes h β hv,spectral,fourier,act,
    Matrix.add_apply,mul_add,add_mul,sum_add_distrib,add_div]

theorem abel_add' (h : H.IsSymm) (β : ℝ) (hv : 0 < ν) (A B C : Sq J) :
    abel H β ν A (B+C) = abel H β ν A B + abel H β ν A C := by
  rw [abel_symm h β hv,abel_add h β hv,abel_symm h β hv B,abel_symm h β hv C]

theorem abel_sub (h : H.IsSymm) (β : ℝ) (hv : 0 < ν) (A B C : Sq J) :
    abel H β ν (A-B) C = abel H β ν A C - abel H β ν B C := by
  simp only [abel_modes h β hv,spectral,fourier_sub,Matrix.sub_apply,mul_sub,sub_mul,
    sum_sub_distrib,sub_div]

theorem abel_sub' (h : H.IsSymm) (β : ℝ) (hv : 0 < ν) (A B C : Sq J) :
    abel H β ν A (B-C) = abel H β ν A B - abel H β ν A C := by
  rw [abel_symm h β hv,abel_sub h β hv,abel_symm h β hv B,abel_symm h β hv C]

theorem compare_cross (h : H.IsSymm) (hv : 0 < ν) (A B C D : Sq J)
    (hp : 0 ≤ abel H β ν (A-B) (C-D)) :
    abel H β ν (A+D) (A+D) + abel H β ν (B+C) (B+C) ≤
    abel H β ν (A+C) (A+C) + abel H β ν (B+D) (B+D) := by
  have hp' := hp
  rw [abel_symm h β hv] at hp'
  simp only [abel_add h β hv,abel_add' h β hv,abel_sub h β hv,abel_sub' h β hv] at *
  linarith only [hp,hp']

theorem comparison [Nonempty J] (h : H.IsSymm) (hp : Reflects u H) (hs : Exchange u H)
    (hb : 0 < β) (hv : 0 < ν) (hh : Harmonic β ν) {A B : Sq I}
    (ha : Aᵀ = -A) (hb' : Bᵀ = -B) :
    2 * abel H β ν (duet u A B) (duet u A B) ≤
      abel H β ν (duet u A A) (duet u A A) + abel H β ν (duet u B B) (duet u B B) := by
  have he := cross_pos h hp hb hv hh (A-B)
  have hl : twin u (A-B) 1 = twin u A 1 - twin u B 1 := by
    rw [twin,twin,twin,← map_sub]; congr 1; ext; simp [sub_mul]
  have hr : twin u 1 (A-B) = twin u 1 A - twin u 1 B := by
    rw [twin,twin,twin,← map_sub]; congr 1; ext; simp [mul_sub]
  rw [hl,hr,transpose_sub] at he
  have ht := compare_cross h hv _ _ _ _ he
  rw [two_mul,duet_exchange hs ha hb' β ν]
  exact (add_le_add (duet_exchange hs ha hb' β ν).symm.le le_rfl).trans ht

end HHM.RT
