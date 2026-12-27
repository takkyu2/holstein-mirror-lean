module

public import Mirror.ChargePair
public import Mirror.ReserveY
public import Mirror.WardFinite
public import Mirror.Actual
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Apply the filtered charge identity to the microscopic two-time source on one cell. -/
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

variable {F : Filter Box} {C : Data n m}

variable {P : ℕ} {w W v η L : ℝ} {M : Op n m u} {S : Finset (Point n)}

def source (q : Params n m) (u : Box) (P : ℕ) (w : ℝ) :=
  Test.centeredPair P q.ω w q.r (q.H u) Test.site

def driver (q : Params n m) (u : Box) (a : ℝ) (f : Grid n u.d → ℝ) (M : Op n m u) :=
  smooth (q.symm u) a (density m u.k f * M)

theorem filter_span (ha : 131072 ≤ a) : span ≤ 2*a := by unfold span; linarith

theorem filter_legs (h : q.Fits u) (ha : 131072 ≤ a) (hM : Anchor (q.H u) M δ)
    (hq : quiet u M δ) (f : Grid n u.d → ℝ) (hw : boxMass m f ≤ W)
    (x : Grid n u.d) :
    Legs (q.H u) (driver q u a f M) (smooth (q.symm u) a M) q.r Test.site x
      (f x) (moment a*(errAt f x+W*(2*δ))) (moment a*(2*δ)) := by
  have hp : 0 < a := by linarith only [ha]
  have hx := (density_le m u.k f).trans hw
  constructor
  · intro i s p t ht
    rw [slip_at]
    exact product_shift (q.symm u) hp (ht.trans (filter_span ha)) hM hx
      (hq.legAt q.r (x,i) s p) _ (charge_leg h f (x,i) s p)
  · intro i s p t ht
    rw [slip_zero]
    exact anchor_shift (q.symm u) hp (ht.trans (filter_span ha)) hM (hq.legAt q.r (x,i) s p)
  refine (strip_bound (q.symm u) hp ?_ M).trans (mul_le_of_le_one_right (by norm_num) hM.bound)
  rw [abs_neg,abs_of_pos span_pos]; exact filter_span ha

theorem cell_coherent (h : q.Fits u) (hy : facing q u S M 0.01)
    {z : Point n} (hz : z ∈ S) :
    q.μ u (probeY u.k Test.site (red u.d z) * M) ≤ -0.005 := by
  have hm := h.shape.pos
  rw [probeY,Matrix.smul_mul,Matrix.sum_mul,map_smul,map_sum,smul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) fun i _ => hy z hz i)
    (by positivity))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by field_simp; ring)

theorem site_signal (h : q.Fits u) (hs : Sampled q.ω q.r P w)
    (ha : 131072 ≤ a) (hM : Anchor (q.H u) M δ) (hq : quiet u M δ)
    (f : Grid n u.d → ℝ) (hw : boxMass m f ≤ W) (x : Grid n u.d) :
    |q.μ u (lie (driver q u a f M) (source q u P w x)) -
       f x * q.μ u (probeY u.k Test.site x * smooth (q.symm u) a M)| ≤
        10^10 * moment a * (errAt f x + 2*δ*(W+|f x|)) + 10^(-12:ℤ) * |f x| := by
  have ht : |q.t| ≤ 10^(-50:ℤ) := by rw [abs_of_pos q.ht]; exact q.hi
  have hd := hM.nonneg
  have hb := ((norm_nonneg _).trans (density_le m u.k f)).trans hw
  have he := err_pos f x
  have hc := moment_nonneg a
  have hv := (filter_legs h ha hM hq f hw x).average
    (h.shape.ready q.hw q.hr h.hk ht) hs (q.symm u)
    (by unfold span; linarith only [h.late] : 2*span ≤ u.β) (by positivity) (by positivity)
  exact hv.trans_eq (by ring)

end HHM.RT
