module

public import Mirror.Levels
public import Mirror.Bins
import Mathlib.Tactic.Positivity

/-! The finite-section amplitude of the two electron passage. The
error estimate is uniform on the whole positive time axis, including
the point of contact. -/
@[expose] public section
noncomputable section
open Matrix Finset Real Filter Topology Plaquette Plaquette.Tensor
namespace HHM.Atom
variable {K : ℕ} {ω r t : ℝ}

theorem dominated {J : Type} [DecidableEq J] {F G : J → ℝ} {a b : ℝ}
    (hf : HasSum F a) (hg : HasSum G b) (h : ∀ i, |F i| ≤ G i) (s : Finset J) :
    |a - ∑ i ∈ s, F i| ≤ b - ∑ i ∈ s, G i := by
  have hf' : Tendsto (fun u : Finset J => ∑ i ∈ u, F i) atTop (𝓝 a) := hf
  have hg' : Tendsto (fun u : Finset J => ∑ i ∈ u, G i) atTop (𝓝 b) := hg
  refine le_of_tendsto_of_tendsto (hf'.sub_const _).abs (hg'.sub_const _) ?_
  filter_upwards [eventually_ge_atTop s] with u hu
  simp only [← Finset.sum_sdiff_eq_sub hu]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h i)

def ampK (K : ℕ) (ω r t : ℝ) :=
  ∑ n : Ph K, shift r 0 n.val * shift (-r) 0 n.val * exp ((-1/2-ω*n.val)*t)

def Accurate (K : ℕ) (ω r : ℝ) :=
  ∀ t, 0 ≤ t → |ampK K ω r t - timePair ω r t| ≤ 10^(-30:ℤ)

theorem accurate (hw : 0 ≤ ω) (r : ℝ) : ∀ᶠ K : ℕ in atTop, Accurate K ω r := by
  let f (n : ℕ) := shift r 0 n * shift r 0 n
  have hf : HasSum f 1 := shift_orth r 0 0
  have hh : Tendsto (fun K : ℕ => 1 - ∑ j ∈ range (K+1), f j) atTop (𝓝 0) := by
    simpa using (hf.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_sub 1
  filter_upwards [hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<10^(-30:ℤ)))] with K hk
  intro t ht
  rw [ampK,Fin.sum_univ_eq_sum_range (fun n =>
    shift r 0 n * shift (-r) 0 n * exp ((-1/2-ω*n)*t)),abs_sub_comm]
  refine le_trans (dominated (time_pair_exact ω r t) hf ?_ (range (K+1))) (le_of_lt hk)
  intro i
  have hz : |shift (-r) 0 i| = |shift r 0 i| := by rw [shift_flip,abs_mul]; simp
  simp only [abs_mul,hz,abs_of_pos (exp_pos _),← sq,sq_abs]
  exact mul_le_of_le_one_right (sq_nonneg _) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith [mul_nonneg hw (Nat.cast_nonneg (α:=ℝ) i)]) ht))
    |>.trans_eq (sq _)

theorem ampK_near (hw : 0 ≤ ω) (hr : r^2*ω = 1) (hk : Accurate K ω r)
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (he : |t-u| ≤ 10^(-30:ℤ)) :
    |ampK K ω r t - timePair ω r u| ≤ 3 * 10^(-30:ℤ) := by
  exact (abs_sub_le _ (timePair ω r t) _).trans
    ((add_le_add (hk t ht) ((time_lip hw hr ht hu).trans
      (mul_le_mul_of_nonneg_left he (by norm_num)))).trans_eq (by ring))

theorem dp (K : ℕ) (r : ℝ) (n : Ph K) :
    displacement K r 0 n * displacement K r n 0 = shift r 0 n.val * shift (-r) 0 n.val := by
  simp only [displacement,Matrix.of_apply,Fin.val_zero]
  rw [shift_swap r n.val 0,mul_comm]

theorem ground_sandwich (A B : Sq (Ph K)) (n : Ph K) :
    gnd K * A * single n n 1 * B * gnd K = (A 0 n * B n 0) • gnd K := by
  rw [gnd,Matrix.single_mul_mul_single,Matrix.single_mul_mul_single,Matrix.smul_single,
    smul_eq_mul,one_mul,mul_one,mul_one,mul_one]

end HHM.Atom
