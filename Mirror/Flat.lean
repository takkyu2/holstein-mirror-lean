module

public import Mirror.Empirical
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Averages close to the minimum squared norm have almost constant correlations with every translated field. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Mirror Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open Filter Topology
namespace HHM.Ground
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r g γ ξ β : ℝ}

variable {R : Type} [Fintype R]

def shiftList (p : R → Point n) (w : Point n) : R → Point n := fun i => p i + w
def combine (p : R → Point n) (w : Point n) : R ⊕ R → Point n :=
  Sum.elim p (shiftList p w)

theorem energy_translate (C : Data n m) (a : Fin m) (p : R → Point n) (w : Point n) :
    energy C a (shiftList p w) = energy C a p := by
  simp only [energy,shiftList,add_sub_add_right_eq_sub]

theorem smooth_translate (C : Data n m) (a b : Fin m) (p : R → Point n) (z w : Point n) :
    smooth C a b (shiftList p (z-w)) z = smooth C a b p w := by
  simp only [smooth,shiftList,show ∀ x : Point n, z-(x+(z-w)) = w-x by intro; abel]

theorem mean_combine (q : Params n m) (s : Box) (a : Fin m) (p : R → Point n) (w : Point n) :
    mean q s a (combine p w) =
    (1/2:ℝ) • (mean q s a p + mean q s a (shiftList p w)) := by
  have he : (fun i => packet q s a (combine p w i)) =
      Sum.elim (fun i => packet q s a (p i)) (fun i => packet q s a (shiftList p w i)) := by
    funext i; cases i <;> rfl
  rw [mean,he,two_copies]; rfl

theorem parallelogram {I : Type} [Fintype I] [DecidableEq I]
    {μ : Sq I →ₗ[ℝ] ℝ} (h : Law μ) {A B D : Sq I}
    (ha : Aᵀ = A) (hb : Bᵀ = B) (he : μ (B*B) = μ (A*A)) (hd : ‖D‖ ≤ 10) :
    (μ (A*D)-μ (B*D))^2 ≤
      400*(μ (A*A)-μ (((1/2:ℝ) • (A+B))*((1/2:ℝ) • (A+B)))) := by
  have hu := h.cauchy_sq (A-B) D
  have ht := (le_abs_self _).trans ((h.bound (Dᵀ*D)).trans
    (product_le ((norm_tr _).le.trans hd) hd))
  have hh := hu.trans (mul_le_mul_of_nonneg_left ht (h.square _))
  simp only [transpose_sub,ha,hb,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.add_mul,Matrix.mul_add,map_add,map_sub,he,map_smul,smul_eq_mul] at hh ⊢
  linarith only [hh]

theorem relaxation (q : Params n m) (s : Box) (a b : Fin m)
    (p : R → Point n) (z w : Point n) :
    (smooth (q.atBox s) a b p z - smooth (q.atBox s) a b p w)^2 ≤
    400*(energy (q.atBox s) a p - energy (q.atBox s) a (combine p (z-w))) := by
  rw [← smooth_translate _ _ _ p z w,← q.mean_pair,← q.mean_pair,← q.mean_square,
    ← q.mean_square,mean_combine]
  refine parallelogram (q.law s) (q.mean_sym ..) (q.mean_sym ..) ?_ (q.packet_norm ..)
  rw [q.mean_square,q.mean_square,energy_translate]

variable {q : Params n m} {F : Filter Box} {C : Data n m}

theorem Limit.relax (h : Limit q F C) (a b : Fin m) (p : R → Point n) (z w : Point n) :
    (smooth C a b p z - smooth C a b p w)^2 ≤
    400*(energy C a p - energy C a (combine p (z-w))) := by
  let := h.proper
  exact le_of_tendsto_of_tendsto'
    (((h.smooth_limit a b p z).sub (h.smooth_limit a b p w)).pow _)
    (((h.energy_limit a p).sub (h.energy_limit a _)).const_mul _)
    (fun s => relaxation q s a b p z w)

def energies (C : Data n m) (a : Fin m) : Set ℝ :=
  {r | ∃ (R : Type) (_fr : Fintype R) (_ : Nonempty R) (p : R → Point n), r = energy C a p}

theorem Limit.flat (h : Limit q F C) (a b : Fin m) {ε : ℝ} (he : 0 < ε) :
    ∃ (R : Type) (_fr : Fintype R) (_ : Nonempty R) (p : R → Point n),
      ∀ z w, |smooth C a b p z - smooth C a b p w| ≤ ε := by
  have hn : (energies C a).Nonempty :=
    ⟨_,Unit,inferInstance,inferInstance,fun _ => 0,rfl⟩
  have hb : BddBelow (energies C a) := by
    refine ⟨0,?_⟩
    rintro _ ⟨R,_,_,p,rfl⟩
    exact h.energy_nonneg a p
  have ht : sInf (energies C a) < sInf (energies C a) + ε^2/400 := by
    exact lt_add_of_pos_right _ (by positivity)
  obtain ⟨_,⟨R,fr,hr,p,rfl⟩,hp⟩ := exists_lt_of_csInf_lt hn ht
  refine ⟨R,fr,hr,p,fun z w => ?_⟩
  have hs : sInf (energies C a) ≤ energy C a (combine p (z-w)) :=
    csInf_le hb ⟨R ⊕ R,inferInstance,inferInstance,combine p (z-w),rfl⟩
  apply le_of_sq_le_sq _ he.le
  rw [sq_abs]
  linarith only [h.relax a b p z w,hs,hp]

end HHM.Ground
