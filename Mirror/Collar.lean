module

public import Mirror.Fine
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The environment factors out of the two leg product. The price of each external matrix element follows from sandwiching the heat curve by two rank one local transitions. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y z : I}

open Plaquette.Local Plaquette.Lattice.Time Word

def token (K : ℕ) (r : ℝ) (x : I) (p : Bool) :=
  if p then HHM.pair K r x else (HHM.pair K r x)ᵀ

theorem token_norm (K : ℕ) (r : ℝ) (x : I) (p : Bool) :
    ‖token K r x p‖ ≤ 1 := by
  unfold token
  split
  · exact pair_short ..
  rw [norm_tr]; exact pair_short ..

theorem Skip.token_comm {R : Sq (States I K)} (h : Skip x R) (r : ℝ) (p : Bool) :
    Commute R (token K r x p) := by
  unfold token
  rw [bare_eq,tile_tr]
  split <;> exact h _ _ _

namespace Detached
variable {ω : ℝ} {S R : Sq (States I K)} (h : Detached x ω S R)
include h

theorem one_token (r l : ℝ) (p : Bool) :
    wrap S l (token K r x p) =
      heat R (2*l) * wrap (siteHam K ω x) l (token K r x p) := by
  have hm := ((h.env.warm l).free ω l).mul_right ((h.env.warm l).token_comm r p)
  rw [wrap,wrap,two_mul,heat_add,h.travel]
  simp only [Matrix.mul_assoc]
  congr 1
  simp only [← Matrix.mul_assoc,hm.symm.eq]

theorem legs (r l t u : ℝ) (p q : Bool) :
    fixed S l t u (leg K r x q p) (leg K r x (!q) p) =
      heat R (l+t+u) * fixed (siteHam K ω x) l t u (leg K r x q p) (leg K r x (!q) p) := by
  have ht := ((h.env.warm t).free ω l).mul_right ((h.env.warm t).mark r p q)
  have hu := ((((h.env.warm u).free ω l).mul_right ((h.env.warm u).mark r p q)).mul_right
    ((h.env.warm u).free ω t)).mul_right ((h.env.warm u).mark r p (!q))
  rw [fixed,fixed,h.travel,h.travel,h.travel,heat_add,heat_add]
  simp only [Matrix.mul_assoc]
  have he (Y : Sq (States I K)) :
      heat (siteHam K ω x) l * (leg K r x q p * (heat R t * Y)) =
      heat R t * (heat (siteHam K ω x) l * (leg K r x q p * Y)) := by
    simp only [← Matrix.mul_assoc,ht.symm.eq]
  rw [he]
  conv_lhs => arg 2; arg 2; simp only [← Matrix.mul_assoc,hu.symm.eq]
  simp only [Matrix.mul_assoc]

theorem lift_entry (t : ℝ) (i j : Fin 4) (n m : Ph K) :
    u x i 0 n 0 * heat S t * u x 0 j 0 m = heat R t * u x i j n m := by
  have hv : Commute (heat R t) (u x i 0 n 0) := h.env.warm t i 0 _
  have hu : heat (siteHam K ω x) t * u x 0 j 0 m = u x 0 j 0 m := by
    simp [heat_unit,energy,fee]
  rw [h.travel,← Matrix.mul_assoc,hv.symm.eq,Matrix.mul_assoc,Matrix.mul_assoc,hu,u_mul,
    ite_eq_left (by simp)]

omit h in
theorem pay_mass {H B : Sq (States I K)} (g : Detached x ω (H-B) R)
    (hb : ‖B‖ ≤ allowance) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 2*span)
    (i j : Fin 4) (A : Sq (Ph K)) :
    Estimate H s (mass A * 2) (heat R s * tile x i j A) := by
  have he := shifted (H:=H) hb hs ht
  simp only [tile_expand x K i j A,Finset.mul_sum,Matrix.mul_smul,← g.lift_entry,mass,Finset.sum_mul]
  exact Estimate.many fun n _ => Estimate.many fun m _ =>
    (mark_right (mark_left he (u_norm x i 0 n 0)) (u_norm x 0 j 0 m)).smul _

end Detached

end HHM.Atom
