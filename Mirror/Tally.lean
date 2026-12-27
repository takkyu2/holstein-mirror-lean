module

public import Mirror.Sheet
public import Mirror.StateBound
public import Plaquette.PathGrade
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The height grading on reflection histories counts the transported
electron number in pair units. Oscillators carry zero charge. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Surface Plaquette.Surface.Phase
open scoped Kronecker
namespace HHM.Wind
set_option synthInstance.maxSize 8192

variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}

def occupation (K : ℕ) (f : I → ℝ) : States I K → ℝ :=
  fun z => Plaquette.charge (fun i => f i.1) z.1

theorem creation (f : I → ℝ) (r : ℝ) (x : I) (q : Bool) :
    Shift (occupation K f) (createW K r x q) (f x) := by
  intro a b h
  exact create_shift order (fun i : Spin I => f i.1) (x,q) a.1 b.1 (left_ne_zero_of_mul h)

theorem transport (f : I → ℝ) (r : ℝ) (x y : I) :
    Shift (occupation K f) (move K r x y) (f y - f x) := by
  rw [sub_eq_add_neg]
  exact Shift.sum fun q _ => (creation _ _ _ _).mul (creation _ _ _ _).transpose

theorem site (f : I → ℝ) (ω : ℝ) (x : I) :
    Shift (occupation K f) (siteHam K ω x) 0 := by
  intro a b h
  obtain rfl : a = b := Classical.byContradiction fun e => h (Full.offdiag e ω x)
  exact sub_self _

def number (I : Type) [DecidableEq I] (K : ℕ) := occupation K (fun _ : I => 1/2)

theorem bond_charge (r : ℝ) (x y : I) : Shift (number I K) (bond K r x y) 0 := by
  have h (u v : I) : Shift (number I K) (move K r u v) 0 := by
    simpa only [number,sub_self] using transport (K:=K) (fun _ => 1/2) r u v
  exact (h _ _).add (h _ _)

def electron (p : Bool) : ℝ := if p then -(1/2) else 1/2

theorem passing (r : ℝ) (x : I) (q p : Bool) :
    Shift (number I K) (leg K r x q p) (electron p) := by
  have hh := creation (K:=K) (fun _ => 1/2) r x q
  cases p
  · exact hh
  exact hh.transpose

omit [Fintype I] [DecidableEq I] in
theorem minus {q : I → ℝ} {A B : Sq I} {p : ℝ} (h : Shift q A p) (k : Shift q B p) :
    Shift q (A-B) p := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ B]
  exact h.add (k.smul _)

variable {n d : ℕ} {T : Type} (i : Fin n) (o : Cycle d) (m K : ℕ) (ω r t γ ξ : ℝ)

def flux (c : Axis.Beam i d m) := electron c.2.2.2.1
def front (c : Axis.Beam i d m) := if c.1 then 0 else flux i m c

theorem tracker (w : T → ℝ) :
    Tracker (Axis.sheet i o m K ω r t γ ξ w) (number _ K) (flux i m) := by
  have he : Shift (number _ K) (Axis.interior i o m K ω r t γ ξ) 0 := by
    unfold Axis.interior Axis.side Axis.forward Axis.room
    refine minus (Shift.add ?_ ?_) ?_
    · exact Shift.sum fun _ _ => Shift.sum fun _ _ => Shift.sum fun _ _ =>
        Shift.sum fun _ _ => Shift.sum fun _ _ => (bond_charge _ _ _).smul _
    · exact Shift.sum fun _ _ => Shift.sum fun _ _ =>
        Shift.sum fun _ _ => Shift.sum fun _ _ => (bond_charge _ _ _).smul _
    exact Shift.sum fun _ _ => Shift.sum fun _ _ => Shift.sum fun _ _ =>
      minus (site _ _ _) (Shift.sum fun _ _ => (bond_charge _ _ _).smul _)
  refine ⟨fun _ => he.smul _,?_⟩
  rintro _ ⟨z,y,q,p,b⟩
  apply Shift.smul
  cases b
  · exact (Shift.sum fun _ _ => passing _ _ _ _).smul _
  exact (passing _ _ _ _).smul _

end HHM.Wind
