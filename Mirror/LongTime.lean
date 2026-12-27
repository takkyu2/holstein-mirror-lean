module

public import Mirror.Collective
public import Mirror.SlabBounds
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The long time measurement still sees the ordered mode when L ≥ β.
No bound on the norm of the atomic Hamiltonian enters this step. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Crystal.Layer
open Plaquette.Lattice.Time
namespace HHM.Slab
set_option synthInstance.maxSize 8192
variable {n d m K N P : ℕ} {ω r t γ ξ β δ : ℝ}

open Flow (length length_pos)
open Cells

theorem mean_east (G : Model n d m K) :
    avg G.east = avg (raw (n:=n) (d:=d) m K) := by
  rw [mean_sites]
  congr 1
  funext x
  rw [← pole_cell G,System.pole,sites,sum_map]
  rfl

theorem scale_vol (hm : 0 < m) :
    length d ≤ (Fintype.card (Site 3 d m):ℝ) := by
  have hl : 1 ≤ length d := by unfold length; linarith [Nat.cast_nonneg (α:=ℝ) d]
  change _ ≤ (Fintype.card (Grid 3 d × Fin m):ℝ)
  rw [Fintype.card_prod,Nat.cast_mul,Fintype.card_fin]
  change _ ≤ volume 3 d * m
  rw [volume_count]
  exact (pow_one (length d)).symm.le.trans ((pow_le_pow_right₀ hl (by decide : 1 ≤ 3)).trans
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hm)))

theorem debit_small (G : Model 3 d m K) (hm : 0 < m) (ht : |t| ≤ 10^(-50:ℤ))
    (hb : N*span ≤ β) (hl : β ≤ length d) :
    (1^2*N*span/4) * state (G.ham t) β
      (double (G.ham t) (avg (raw (n:=3) (d:=d) m K))) ≤ 10^(-10:ℤ) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hp := span_pos
  rw [← mean_east G]
  have he := ((le_abs_self _).trans (((law (G.ham_sym t) β).bound _).trans (G.collective t)))
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hu := (hb.trans hl).trans (scale_vol hm)
  have hh := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (N:ℝ)*span)
  norm_num at hh hu ⊢
  linarith only [hh,hu,show 0 ≤ (N:ℝ)*span by positivity]

theorem mix_mean (A : Grid 3 d → Sq (States (Site 3 d m) K)) :
    mix A (meanWeight d) = avg A := by
  rw [mix,avg,show (Fintype.card (Grid 3 d):ℝ) = length d ^ 3 from volume_count ..]
  exact (Finset.smul_sum ..).symm

theorem mean_unit (d : ℕ) : ∑ x, |meanWeight d x| = 1 := by
  have hp := length_pos d
  simp only [meanWeight,abs_of_pos (by positivity : 0 < (length d^3)⁻¹),sum_const,
    nsmul_eq_mul,card_univ,show (Fintype.card (Grid 3 d):ℝ) = length d ^ 3 from volume_count ..]
  exact mul_inv_cancel₀ (by positivity)

theorem global (sh : Shape 3 d m γ ξ) (row : Row 3 m γ (ratio ω r))
    (hd : 2 ≤ d) (he : Even d) (hx : 0 ≤ ξ) (hx' : ξ ≤ 10^(-16:ℤ)) (hr : r^2*ω = 1)
    (hk : Atom.Accurate K ω r) (w : Window K ω r t β (transfer ω r) (ratio ω r))
    (hs : Sampled ω r P δ) (hb : N*span ≤ β) (hn : (10:ℝ)^95 ≤ N)
    (hl : β ≤ length d) :
    0.0038 ≤ Test.Q 3 d m K N P ω r t γ ξ β δ (meanWeight d) := by
  have ht : |t| ≤ 10^(-50:ℤ) := by rw [abs_of_pos w.hg]; exact w.hi
  have hd' := debit_small (crystal sh K r w.hw) sh.pos ht hb hl
  rw [crystal_ham] at hd'
  have hi := spin_order sh row hd he hx hx' hr hk w
  have hp := Lag.support (hermitian 3 d m K ω r t γ ξ)
    (by linarith only [w.hb] : 0 ≤ β) span_pos.le
    (by exact_mod_cast (show (0:ℝ) < N by linarith) : 0 < N)
    (avg_tr (Test.probe_sym K (m:=m) Test.site)) 1
  have hu := Test.weighted (sh.ready w.hw hr hk ht) hs (plain K) (hermitian ..) hb hn (meanWeight d)
  rw [mean_unit,mix_mean] at hu
  unfold Test.Q Test.experiment
  unfold raw at hi hd'
  norm_num at hi hd' hp hu
  linarith only [hi,hd',hp,(abs_le.mp hu).1]

end HHM.Slab
