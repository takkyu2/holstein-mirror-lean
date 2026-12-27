module

public import Mirror.Cold
public import Plaquette.ProbeCalc
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Local transverse observables: identity on all oscillator levels,
zero on single electrons. They commute with the unbounded atomic term. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

theorem site_X (x : I) (K : ℕ) (ω : ℝ) :
    Commute (siteHam K ω x) (axisX x K) := by
  rw [siteHam,axisX,τ,τ,odd_eq]
  apply Commute.add_left
  · apply Commute.smul_left
    rw [show oscillator K x = ∑ n : Ph K, (n.val:ℝ) • N x n from by
      conv_lhs => rw [← mul_one (oscillator K x),← u_sum x K]
      simp only [Finset.mul_sum,osc_unit,N_eq,smul_sum]
      rw [sum_comm]]
    apply Commute.sum_left
    intro n _
    apply Commute.smul_left
    rw [N_eq]
    norm_num [Commute,SemiconjBy,Fin.sum_univ_succ,u,Matrix.mul_add,Matrix.add_mul,tile_mul]
  · apply Commute.smul_left
    norm_num [Commute,SemiconjBy,Matrix.add_mul,Matrix.mul_add,tile_mul]


theorem X_enter (x : I) (n : Ph K) (r : ℝ) (q p : Bool) :
    axisX x K * enter x n r q p = 0 := by
  cases q <;> cases p <;> norm_num [axisX,τ,enter_a,enter_c,u,Atom.inner,Matrix.mul_smul,
    Matrix.add_mul,tile_mul]

theorem X_trip {x y : I} (h : x ≠ y) (n m : Ph K) (r : ℝ) (q : Bool) :
    axisX x K * trip x y n m r q = 0 ∧ axisX y K * trip x y n m r q = 0 := by
  have hc := enter_skip y m r (off_X (K:=K) h.symm) q false
  rw [trip,← Matrix.mul_assoc,hc.eq,Matrix.mul_assoc,X_enter,mul_zero,
    ← Matrix.mul_assoc,X_enter,zero_mul]
  exact ⟨rfl,rfl⟩

theorem X_both {x y : I} (h : x ≠ y) (n m : Ph K) (r : ℝ) :
    axisX x K * (both x y n m * bond K r x y * bed x y K) = 0 := by
  rw [trip_bond h,Matrix.mul_add]
  simp only [Finset.mul_sum,(X_trip h n m r _).1,(X_trip h.symm m n r _).2,
    sum_const_zero,add_zero]

theorem X_bridge {x y : I} (h : x ≠ y) (ω r : ℝ) (K : ℕ) :
    axisX x K * (resolvent x y K ω * bond K r x y * bed x y K) = 0 := by
  simp only [Atom.resolvent,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    X_both h,smul_zero,sum_const_zero]

def east (_G : System I E K) (x : I) := (1/2:ℝ) • axisX x K

theorem east_end {i : I} {e : E} (hi : i ∈ G.ends e) : G.east i * G.X e = 0 := by
  rw [east,X,T,Net.T,P,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul]
  rcases (G.at_end e i).mp hi with rfl|rfl
  · rw [X_bridge (G.diff e),smul_zero,smul_zero]
  rw [bond_swap,← bed_rev K (G.diff e),← res_swap (G.diff e) G.ω K,
    X_bridge (G.diff e).symm,smul_zero,smul_zero]

def pole (s : Finset I) := ∑ i ∈ s, G.east i

theorem pole_tr (s : Finset I) : (G.pole s)ᵀ = G.pole s := by
  simp only [pole,east,transpose_sum,transpose_smul,axis_sym]

theorem east_norm (i : I) : ‖G.east i‖ ≤ 1/2 := by
  rw [east,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact (mul_le_mul_of_nonneg_left (axis_norm i K) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
    (mul_one _)

theorem pole_norm (s : Finset I) : ‖G.pole s‖ ≤ s.card * (1/2:ℝ) := by
  rw [pole]
  refine (norm_sum_le _ _).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=s) (fun i _ => G.east_norm i)

theorem on_pole (s : Finset I) : G.On s (G.pole s) := by
  intro i hi
  exact Skip.many _ _ (fun j hj =>
    (off_X (x:=i) (y:=j) (fun he => hi (he.symm ▸ hj))).scale _)

theorem square_pole (i : I) (s : Finset I) : Commute (Atom.P i K) (G.pole s) := by
  apply Commute.sum_right
  intro j _
  apply Commute.smul_right
  by_cases h : i = j
  · subst j; exact X_vac ..
  exact (off_X h).vacuum.symm

theorem pair_pole (e : E) (s : Finset I) : Commute (G.P e) (G.pole s) :=
  (G.square_pole (G.left e) s).mul_left (G.square_pole (G.right e) s)

theorem initial_pole (s : Finset I) : Commute G.initial (G.pole s) := by
  apply Commute.sum_left
  intro i _
  apply Commute.sum_right
  intro j _
  apply Commute.smul_right
  by_cases h : i = j
  · subst j; exact site_X ..
  exact ((off_X h).site _).symm

variable {G} {t : Finset I} {B : Sq (States I K)}

theorem On.local_pole (hb : G.On t B) (s : Finset I) :
    lie B (G.pole s) = lie B (G.pole (s ∩ t)) := by
  rw [pole,pole,lie_last,lie_last]
  apply Eq.symm
  apply sum_subset inter_subset_left
  intro i hi h
  exact lie_eq_zero ((hb i (fun he => h (mem_inter.mpr ⟨hi,he⟩))).X.smul_right _)

theorem On.pole_local (hb : G.On t B) (s : Finset I) :
    lie (G.pole s) B = lie (G.pole (s ∩ t)) B := by
  rw [lie_flip,hb.local_pole,lie_flip B,neg_neg]

theorem On.inner_pole (hb : G.On t B) (s : Finset I) :
    G.On t (lie B (G.pole s)) := by
  rw [hb.local_pole]
  have hx := (G.on_pole (s ∩ t)).weaken inter_subset_right
  exact (hb.mul hx).minus (hx.mul hb)

theorem On.outer_pole (hb : G.On t B) (s : Finset I) :
    G.On t (lie (G.pole s) B) := by
  rw [hb.pole_local]
  have hx := (G.on_pole (s ∩ t)).weaken inter_subset_right
  exact (hx.mul hb).minus (hb.mul hx)

variable (G)

theorem shade_norm (s : Finset I) (e : E) : ‖G.pole (s ∩ G.ends e)‖ ≤ 1 := by
  have ht : ((s ∩ G.ends e).card:ℝ) ≤ 2 := by
    exact_mod_cast (card_le_card inter_subset_right).trans_eq (G.ends_card e)
  exact (G.pole_norm _).trans (by linarith only [ht])

theorem shade_X (s : Finset I) (e : E) : G.pole (s ∩ G.ends e) * G.X e = 0 := by
  rw [pole,Matrix.sum_mul]
  apply sum_eq_zero
  intro i hi
  exact G.east_end (mem_inter.mp hi).2

end HHM.System
