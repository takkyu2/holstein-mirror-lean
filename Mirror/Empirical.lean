module

public import Mirror.TranslateMean
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Empirical averages and their Gram matrices in the local limit. The translates are indexed by a finite type, with repetitions allowed. -/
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

theorem avg_limit {ι : Type} {F : Filter ι} {u : ι → R → ℝ} {v : R → ℝ}
    (h : ∀ i, Tendsto (fun s => u s i) F (𝓝 (v i))) :
    Tendsto (fun s => avg (u s)) F (𝓝 (avg v)) := by
  simp only [avg,smul_eq_mul]
  exact (tendsto_finsetSum univ (fun i _ => h i)).const_mul _

theorem two_copies {M : Type} [AddCommGroup M] [Module ℝ M] (f g : R → M) :
    avg (Sum.elim f g) = (1/2:ℝ) • (avg f + avg g) := by
  rw [avg,Fintype.sum_sum_type,Fintype.card_sum,avg,avg]
  simp only [Sum.elim_inl,Sum.elim_inr,← two_mul,← smul_add,smul_smul]
  congr 1
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_inv,one_div]

def energy (C : Data n m) (a : Fin m) (p : R → Point n) :=
  avg fun i => avg fun j => C a a (p j - p i)

def smooth (C : Data n m) (a b : Fin m) (p : R → Point n) (z : Point n) :=
  avg fun i => C a b (z - p i)

def packet (q : Params n m) (s : Box) (a : Fin m) (x : Point n) :=
  (Atom.franck q.r)⁻¹ • Atom.bare s.k q.r (red s.d x,a)

def mean (q : Params n m) (s : Box) (a : Fin m) (p : R → Point n) :=
  avg fun i => packet q s a (p i)

namespace Params
variable (q : Params n m) (s : Box) (a b : Fin m) (p : R → Point n) (x y : Point n)

theorem packet_norm : ‖packet q s a x‖ ≤ 10 := by
  have hp := Atom.franck_pos q.r
  rw [packet,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  exact (mul_le_mul ((inv_le_comm₀ hp (by norm_num : (0:ℝ) < 10)).mpr
    (by rw [← one_div]; exact Atom.franck_lo q.small)) (Atom.bare_norm ..) (norm_nonneg _)
    (by norm_num)).trans (by norm_num)

theorem mean_sym : (mean q s a p)ᵀ = mean q s a p :=
  avg_tr fun _ => by rw [packet,transpose_smul,Atom.bare_sym]

theorem measurement : q.μ s (packet q s a x * packet q s b y) = q.atBox s a b (y-x) := by
  have he : red s.d x + red s.d (y-x) = red s.d y := by rw [map_sub]; abel
  rw [atBox,← obs_step a b (red s.d x),he,Cells.obs,realCorr,packet,packet,Matrix.smul_mul,
    Matrix.mul_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,inv_pow,
    div_eq_inv_mul]
  rfl

theorem mean_square : q.μ s (mean q s a p * mean q s a p) = energy (q.atBox s) a p := by
  simp only [energy,mean,← avg_right,← avg_left,← avg_map,q.measurement]
  exact avg_exchange (fun i j => q.atBox s a a (p i-p j))

theorem mean_pair : q.μ s (mean q s a p * packet q s b y) = smooth (q.atBox s) a b p y := by
  simp only [smooth,mean,← avg_right,← avg_map,q.measurement]

end Params

variable {q : Params n m} {F : Filter Box} {C : Data n m}

namespace Limit
variable (h : Limit q F C)
include h
theorem energy_limit (a : Fin m) (p : R → Point n) :
    Tendsto (fun s => energy (q.atBox s) a p) F (𝓝 (energy C a p)) :=
  avg_limit fun _ => avg_limit fun _ => h.corr ..

theorem smooth_limit (a b : Fin m) (p : R → Point n) (z : Point n) :
    Tendsto (fun s => smooth (q.atBox s) a b p z) F (𝓝 (smooth C a b p z)) :=
  avg_limit fun _ => h.corr ..

theorem energy_nonneg (a : Fin m) (p : R → Point n) : 0 ≤ energy C a p := by
  let := h.proper
  apply ge_of_tendsto (h.energy_limit a p)
  refine Eventually.of_forall fun s => ?_
  rw [← q.mean_square]
  simpa only [q.mean_sym] using (q.law s).square (mean q s a p)

end Limit
end HHM.Ground
