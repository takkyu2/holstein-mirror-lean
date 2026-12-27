module

public import Mirror.Gauge
public import Mirror.Arithmetic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A constant field of pair phase s per bond carries the total
angle Ls at the cut entering plane zero. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Mirror Filter Topology NormedSpace
open scoped Kronecker Matrix.Norms.Operator ComplexConjugate
namespace HHM.Gauge
set_option synthInstance.maxSize 8192

open Plaquette.Crystal
open Flow (length)
variable {n d : ℕ} (a : Fin n) (m K : ℕ) (ω r t γ ξ β : ℝ)

def cellsCharge (f : Grid n d → ℝ) := Wind.occupation K (fun i : Site n d m => f i.1)

theorem fixed (f : Grid n d → ℝ) (x : Grid n d) :
    Shift (cellsCharge m K f) (localSum m K ω r t γ x) 0 := by
  have he (i j : Fin m) :
      Shift (cellsCharge m K f) (move K r (x,i) (x,j)) 0 := by
    have hh := Wind.transport (K:=K) (fun i : Site n d m => f i.1) r (x,i) (x,j)
    rw [sub_self] at hh
    exact hh
  exact Shift.sum fun i _ => Wind.minus (Wind.site _ _ _)
    (Shift.sum fun j _ => ((he i j).add (he j i)).smul _)

theorem advance (f : Grid n d → ℝ) (x : Grid n d) :
    Shift (cellsCharge m K f) (directed m K r t ξ a x) (f (step a x)-f x) :=
  Shift.sum fun _ _ => Shift.sum fun _ _ => (Wind.transport _ _ _ _).smul _

def change (A : Fin n → Grid n d → ℝ) (f : Grid n d → ℝ) (i : Fin n) (x : Grid n d) :=
  A i x + 2*(f (step i x)-f x)

theorem equivalent (A : Fin n → Grid n d → ℝ) (f : Grid n d → ℝ) :
    Wind.traceZ (peierls m K ω r t γ ξ A) β =
      Wind.traceZ (peierls m K ω r t γ ξ (change A f)) β := by
  rw [← invariant (cellsCharge m K f)]
  have hh := Shift.sum (d:=univ) (fun x _ => fixed m K ω r t γ f x)
  simp only [peierls,map_sub,map_sum,spin_real _ hh,phase_zero,one_smul,
    fun i x => spin_hop _ (advance i m K r t ξ f x),change]

theorem wrap (z : Cycle d) :
    ((z+1).val:ℝ) = z.val+1 - if z = 0-1 then length d else 0 := by
  have hn : z.val < 2*(d+1) := z.val_lt
  have hh : z+1 = (↑(z.val+1 : ℕ) : Cycle d) := by simp
  rw [hh,ZMod.val_natCast]
  by_cases ht : z.val+1 = 2*(d+1)
  · have he : z = 0-1 := eq_sub_iff_add_eq.mpr (by rw [hh,ht,ZMod.natCast_self])
    rw [ht,Nat.mod_self,Nat.cast_zero,ite_eq_left he,length]
    have hx := congrArg (Nat.cast : ℕ → ℝ) ht
    push_cast at hx
    linarith
  have hp : z.val+1 < 2*(d+1) := by omega
  have he : z ≠ 0-1 := by
    intro h
    have hh' := eq_sub_iff_add_eq.mp h
    rw [hh] at hh'
    have hx := congrArg ZMod.val hh'
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt hp,ZMod.val_zero] at hx
    omega
  rw [Nat.mod_eq_of_lt hp,ite_eq_right he,Nat.cast_add,Nat.cast_one,sub_zero]

def ramp (a : Fin n) (s : ℝ) (x : Grid n d) := -((x a).val:ℝ)*s/2

theorem winding (s : ℝ) :
    Transverse.axialZ (d:=d) m K ω r t γ ξ β a (fun _ => s) =
      Wind.cutZ a (0 : Cycle d) m K ω r t γ ξ β (length d*s) := by
  have he : change (Wind.alongAxis a (fun _ => s)) (ramp (d:=d) a s) =
      Wind.thread a 0 (length d*s) := by
    funext i x
    by_cases h : i = a
    · subst i
      simp only [change,ramp,step,ite_true,Wind.thread,Wind.alongAxis,wrap]
      split <;> ring
    simp [change,ramp,step,Ne.symm h,h,Wind.thread,Wind.alongAxis]
  rw [Transverse.axialZ,equivalent m K ω r t γ ξ β _ (ramp a s),he]
  rfl

end HHM.Gauge
