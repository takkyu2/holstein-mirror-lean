module

public import Mirror.Points
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Shortest periodic lifts in the maximum norm. Every fixed displacement is eventually its own lift. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open Plaquette.Crystal HHM.Ground
namespace HHM.RT
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

def rad (z : Point n) : ℕ := univ.sup fun i => (z i).natAbs

def block (n R : ℕ) := Fintype.piFinset (fun _ : Fin n => Icc (-(R:ℤ)) (R:ℤ))

theorem at_le (z : Point n) (i : Fin n) : (z i).natAbs ≤ rad z := le_sup (f:=fun i => (z i).natAbs) (mem_univ i)

theorem in_block (z : Point n) (R : ℕ) : z ∈ block n R ↔ rad z ≤ R := by
  simp only [block,Fintype.mem_piFinset,mem_Icc,rad,Finset.sup_le_iff,mem_univ,forall_true_left]
  exact forall_congr' fun i => by omega

theorem block_card (n R : ℕ) : (block n R).card = (2*R+1)^n := by
  simp only [block,Fintype.card_piFinset,Int.card_Icc,prod_const,card_univ,Fintype.card_fin]
  congr 1
  omega

theorem rad_add (x y : Point n) : rad (x+y) ≤ rad x + rad y := by
  apply Finset.sup_le
  intro i _
  exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (at_le x i) (at_le y i))

theorem rad_neg (x : Point n) : rad (-x) = rad x := by simp [rad]

theorem rad_zero : rad (0 : Point n) = 0 := by simp [rad]

theorem rad_unit (j : Fin n) : rad (unit j) ≤ 1 := by
  apply Finset.sup_le
  intro i _
  by_cases h : i = j <;> simp [unit,h]

theorem lift_min (x : Grid n d) : ∃ z, red d z = x ∧ ∀ y, red d y = x → rad z ≤ rad y := by
  classical
  have h : ∃ k, ∃ z, red d z = x ∧ rad z = k := by
    obtain ⟨y,rfl⟩ := red_onto d x; exact ⟨_,y,rfl,rfl⟩
  obtain ⟨z,hz,he⟩ := Nat.find_spec h
  exact ⟨z,hz,fun y hy => he.le.trans (Nat.find_min' h ⟨y,hy,rfl⟩)⟩

def rep (x : Grid n d) := (lift_min x).choose
def dist0 (x : Grid n d) := rad (rep x)
theorem reduce_rep (x : Grid n d) : red d (rep x) = x := (lift_min x).choose_spec.1
theorem rep_inj : Function.Injective (rep (n:=n) (d:=d)) :=
  Function.LeftInverse.injective (g:=red d) reduce_rep
theorem dist_le {z : Point n} {x : Grid n d} (h : red d z = x) :
    dist0 x ≤ rad z := (lift_min x).choose_spec.2 _ h

theorem dist_zero : dist0 (0 : Grid n d) = 0 :=
  Nat.eq_zero_of_le_zero ((dist_le (map_zero (red d))).trans rad_zero.le)

theorem dist_add (x y : Grid n d) : dist0 (x+y) ≤ dist0 x + dist0 y :=
  (dist_le (show red d (rep x + rep y) = x+y by rw [map_add,reduce_rep,reduce_rep])).trans
    (rad_add ..)

theorem dist_neg (x : Grid n d) : dist0 (-x) = dist0 x := by
  have hh (y : Grid n d) : dist0 (-y) ≤ dist0 y :=
    (dist_le (show red d (-rep y) = -y by rw [map_neg,reduce_rep])).trans (rad_neg _).le
  exact le_antisymm (hh x) (by simpa only [neg_neg] using hh (-x))

theorem dist_symm (x y : Grid n d) : dist0 (x-y) = dist0 (y-x) := by
  rw [← dist_neg,neg_sub]

theorem dist_tri (x y z : Grid n d) : dist0 (x-z) ≤ dist0 (x-y) + dist0 (y-z) := by
  simpa only [sub_add_sub_cancel] using dist_add (x-y) (y-z)

theorem dist_step (j : Fin n) (x : Grid n d) : dist0 (step j x - x) ≤ 1 := by
  rw [← to_step,add_sub_cancel_left]
  exact (dist_le rfl).trans (rad_unit j)

theorem rep_red (z : Point n) : ∀ᶠ d in atTop, rep (red d z) = z := by
  have he : ∀ᶠ d in atTop, ∀ y ∈ block n (rad z), y ≠ z → red d y ≠ red d z :=
    (eventually_all_finset _).mpr fun y _ => by
      by_cases h : y = z
      · exact Eventually.of_forall fun _ h' => (h' h).elim
      exact (red_faithful h).mono fun _ h' _ => h'
  filter_upwards [he] with d hd
  exact by_contra fun h => hd _ ((in_block ..).mpr (dist_le rfl)) h (reduce_rep _)

end HHM.RT
