module

public import Mirror.NormLimit
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Pass the translated gradient overlaps through the absolutely converging damped current sum. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Mirror Plaquette.Lattice.Time
open Plaquette.Crystal HHM.Ground
namespace HHM.RT.Rod
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d R W : ℕ}

variable {F : Filter Box} {m : ℕ} {q : Params n m} {C : Data n m} {D : Record n} {η : ℝ}

def blockResponse (q : Params n m) (j i k : Fin n) (η : ℝ) (s : Run) :=
  ∑ z, normalized j i k s.2.d s.1 (width s.1) z * localR q i k s.2 z η

theorem spatial_limit (h : Dynamics q F C D) (he : 0 < η) (j i k : Fin n) :
    Tendsto (blockResponse q j i k η) (sequence F)
      (𝓝 (hit j i k * ∑' z, D.response i k z η)) := by
  obtain ⟨a,ha,h1,he'⟩ := RT.allowance he
  have hu := ordinary F
  have hl : Limit q F C := h.toLimit
  rw [← tsum_mul_left]
  unfold blockResponse
  simp_rw [← extend_sum]
  apply tendsto_tsum_of_dominated_convergence
    (((exp_shell (half_pos ha) n).mul_left (8/a)).mul_left 2)
  · intro z
    have ht := (h.abel_limit i k z he (v:=fun _ => η) tendsto_const_nhds).comp hu
    apply ((lagged_limit hl j i k z).mul ht).congr'
    filter_upwards [hu.eventually (h.large.eventually (rep_red z))] with s hr
    rw [extend,ite_eq_left hr]; rfl
  filter_upwards [good hl,hu.eventually h.fits] with s hw hf
  intro z
  simp only [extend,Real.norm_eq_abs]
  split
  · next hr =>
    rw [abs_mul]
    apply mul_le_mul (hw.norm_all ..) _ (abs_nonneg _) (by norm_num)
    simpa only [sub_zero,hr] using! abel_decay i k (red s.2.d z) 0 hf.shape q.hw (rate_ht q)
      s.2.k q.r s.2.β ha h1 he'.le
  rw [abs_zero]
  unfold tailWeight; positivity

theorem sum_limit (h : Dynamics q F C D) (he : 0 < η) (j : Fin n) :
    Tendsto (fun s => ∑ i, ∑ k, blockResponse q j i k η s)
      (sequence F) (𝓝 (∑' z, D.response j j z η)) := by
  have hh := tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun k _ =>
    spatial_limit h he j i k
  have he' : (∑ i, ∑ k, hit j i k * ∑' z, D.response i k z η) = ∑' z, D.response j j z η := by
    rw [sum_eq_single_of_mem j (mem_univ j)]
    · simp [hit]
    intro i _ hi
    simp [hit,hi]
  rwa [he'] at hh

theorem tension_limit (h : Dynamics q F C D) (j : Fin n) :
    Tendsto (fun s => ∑ i, squareSum (grad (test j s) i) / scale n s.1 (width s.1) *
      force q i s.2) (sequence F) (𝓝 (D.T j)) := by
  have hh := tendsto_finsetSum univ fun i _ =>
    (squared_limit h.toLimit j i).mul ((h.stress i).comp (ordinary F))
  simpa only [Function.comp_def,hit,and_self,ite_mul,one_mul,zero_mul,sum_ite_eq',
    mem_univ,ite_true] using hh

end HHM.RT.Rod
