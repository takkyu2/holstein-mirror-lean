module

public import Mirror.GatherY
public import Mirror.ProductRT
public import Mirror.CarryCurrent
public import Mirror.Parameters
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Local odd tests and charge tests. An average over distinct cells has a small commutator with every one of them. -/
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

open Atom Cells
variable {q : Params n m} {u : Box} {δ a b : ℝ}

abbrev Op (n m : ℕ) (u : Box) := Sq (States (Site n u.d m) u.k)

def quiet (u : Box) (M : Op n m u) (δ : ℝ) : Prop :=
  ∀ y : Site n u.d m, ∀ B : Op n m u, Located {y} B → ‖B‖ ≤ 1 → Follows B M 1 δ

theorem quiet.legAt {M : Op n m u} (hm : quiet u M δ) (r : ℝ)
    (x : Site n u.d m) (s p : Bool) : Follows (leg u.k r x s p) M 1 δ :=
  hm x _ (fun _ hx => (hx _ (mem_singleton_self _)).mark r p s) (short_leg ..)

theorem quiet.Z {M : Op n m u} (hm : quiet u M δ) (x : Site n u.d m) :
    Follows (axisZ x u.k) M 1 δ :=
  hm x _ (fun _ hx => (hx _ (mem_singleton_self _)).Z) (Z_norm ..)

theorem single_space (x : Site n d m) : Within {x} x.1 := by
  intro i hi
  rw [mem_singleton] at hi
  subst i; rw [sub_self,dist_zero]; decide

def signalMap {I : Type} [Fintype I] [DecidableEq I] (H : Sq I) (s : ℝ) (B : Sq I) :
    Sq I →ₗ[ℝ] CM I where
  toFun X := comm (tau H s (liftR X)) (liftR B)
  map_add' X Y := by
    simp only [liftR_add,tau_add,comm,Matrix.add_mul,Matrix.mul_add]; abel
  map_smul' b X := by
    simp only [liftR_smul,comm,tau,Matrix.mul_smul,Matrix.smul_mul,smul_sub,RingHom.id_apply]

theorem y_decay (h : q.Fits u) (x y : Site n u.d m) {B : Op n m u}
    (hb : Located {y} B) (hn : ‖B‖ ≤ 1) (v : ℝ) :
    ‖signalMap (q.H u) v B (axisY x u.k)‖ ≤
      8 * (1/2)^dist0 (x.1-y.1) * Real.exp |v| := by
  have ht : |q.t| ≤ 10^(-50:ℤ) := by rw [abs_of_pos q.ht]; exact q.hi
  have hx : (crystal h.shape u.k q.r q.hw).On {x} (axisY x u.k) :=
    fun _ hh => off_Y (mt mem_singleton.mpr hh)
  refine (propagation h.shape q.hw ht hx hb (by simp) (single_space _) (single_space _) v).trans ?_
  have hc : 8 * ‖axisY x u.k‖ * ‖B‖ ≤ 8 := by
    have hy := Y_norm x u.k
    exact le_trans (by gcongr : _ ≤ 8*(1:ℝ)*1) (by norm_num)
  gcongr

variable {R : Type} [Fintype R] {p : R → Site n u.d m}

theorem gather_decay (h : q.Fits u) (hp : Function.Injective (fun i => (p i).1))
    (y : Site n u.d m) {B : Op n m u} (hb : Located {y} B) (hn : ‖B‖ ≤ 1) (v : ℝ) :
    ‖comm (tau (q.H u) v (liftR (gather u.k p))) (liftR B)‖ ≤
      (8 * area n / Fintype.card R) * Real.exp |v| := by
  change ‖signalMap (q.H u) v B (gather u.k p)‖ ≤ _
  rw [gather,avg,map_smul,map_sum,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    div_eq_inv_mul,mul_assoc _ (8 * area n)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le ..).trans
  refine (sum_le_sum fun i _ => y_decay h (p i) y hb hn v).trans ?_
  rw [← Finset.sum_mul,← Finset.mul_sum]
  have he := finite_row (fun i => (p i).1-y.1) (fun _ _ hh => hp (sub_left_inj.mp hh))
  gcongr

theorem gather_quiet (h : q.Fits u) (hp : Function.Injective (fun i => (p i).1))
    (hb : 0 < b) (hd : moment b * (8 * area n / Fintype.card R) ≤ δ) :
    quiet u (smooth (q.symm u) b (gather u.k p)) δ := by
  intro y B hy hn
  refine ⟨hn,?_⟩
  rw [lie_flip,norm_neg,one_mul]
  exact (smear_plain (q.symm u) hb _ B (gather_decay h hp y hy hn)).trans hd

end HHM.RT
