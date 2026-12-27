module

public import Mirror.Rays
public import Plaquette.Placed
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact realization of one and two ordered pair insertions in the
left history, with the weight averaged over the plane. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Surface Plaquette.Surface.Phase
open scoped Kronecker
namespace HHM.Wind
set_option synthInstance.maxSize 8192

open Test Plaquette.Crystal.Layer
open Flow (length length_pos)
variable {n d : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (a : Fin n) (b : Cycle d) (m K : ℕ) (ω r t γ ξ : ℝ)
    (l : List T) (β δ : ℝ) (w : T → T → ℝ) (j : ℕ)

abbrev Arena (a : Fin n) (d m : ℕ) (l : List T) (j : ℕ) :=
  Paths (Axis.Beam a d m) (subdivide j (ribbon l))

def Active (f : Profile n d) (M : Sq (Arena a d m l j)) :=
  let A := board a b m K ω r t γ ξ l β δ
  let D := code (seat (m:=m) (i:=a) (d:=d)) K r (T:=T)
  Represents (base a b m K ω r t γ ξ l β δ j)
    (fun i => A.singleV (ribbon l) (D i) j)
    (fun i k => A.doubleV (ribbon l) (D i) (D k) j)
    (weight w (f ∘ cells a b false)) M

def lhs (b : Cycle d) (c : Bool) := ahead b (bank d c)
def rhs (b : Cycle d) (c : Bool) := Plaquette.Crystal.back b (bank d c)

theorem on_face (c : Bool) :
    SameSum (Surface.rim d) (plane a (lhs b c) ∘ cells a b false) (sideWeight a d c) := by
  have ha : Function.Injective (ahead b) := fun _ _ hi =>
    Sum.inl.inj (halves_inj b (a₁ := .inl _) (a₂ := .inl _) hi)
  intro f
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,sum_comm (s := (univ : Finset Bool))]
  simp only [plane,Pi.smul_apply,smul_eq_mul,Function.comp_apply,sheetAt,lhs,cells,cell_ax,
    Bool.false_eq_true,ite_false,ha.eq_iff,sideWeight,Surface.rim,
    mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

theorem active (c : Bool) (hm : 0 < m) (ht : 0 < t) (hd : 0 < δ) :
    Active a b m K ω r t γ ξ l β δ w j (plane a (lhs b c)) (beam a m t l δ w j d c) := by
  have hh := coupling a b m K ω r t γ ξ l β δ hm ht hd
  apply represents (Test.spread w (on_face a b c)) (fun i => pairOp (ribbon l) j (pin a m t δ i))
  · exact fun i => ((hh i).single _ j).symm
  · exact fun i k => ((hh i).first _ j _).symm

theorem commute (d : ℕ) :
    Commute (beam a m t l δ w j d false) (beam a m t l δ w j d true) :=
  assemble_comm _ (fun _ _ => pair_comm _ _ _ _) _ _

end HHM.Wind
