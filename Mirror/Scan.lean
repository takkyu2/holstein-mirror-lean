module

public import Mirror.TestDipole
public import Mirror.Readout
public import Mirror.Empirical
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An arbitrary injective family of distant measuring points in one box. The clock cost is independent of the family. -/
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

open Word Label Atom Cells

def samplePoint (s : Box) (b : Fin m) (z : Point n) : Site n s.d m := (red s.d z,b)

variable {q : Params n m} {s : Box} {k M : ℕ} {ε L : ℝ}
    {R : Type} [Fintype R] [Nonempty R]

namespace Params
def fee (q : Params n m) (k : ℕ) :=
  Label.expense m q.t q.ξ (gran k) (adjacent k)

def field (q : Params n m) (s : Box) (a : Fin m) (z : Point n) :=
  bare s.k q.r (samplePoint s a z)

theorem observe (q : Params n m) (s : Box) (a b : Fin m) (x y : Point n) :
    q.μ s (q.field s a x * q.field s b y) = franck q.r ^ 2 * q.atBox s a b (y-x) := by
  have hh := q.measurement s a b x y
  rw [packet,packet,Matrix.smul_mul,Matrix.mul_smul,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,← mul_assoc,← sq,inv_pow] at hh
  rw [← hh,mul_inv_cancel_left₀ (pow_ne_zero 2 (franck_pos q.r).ne')]
  rfl

namespace Fits
variable (h : q.Fits s)
include h
theorem one (x : Site n s.d m) : q.μ s (siteHam s.k q.ω x) ≤ 1 := by
  rw [← h.rate_eq]
  refine ((crystal h.shape s.k q.r q.hw).local_cost q.hw h.win.hb q.ht.le h.win.hc x).trans ?_
  have ht := q.hi
  norm_num at ht
  linarith only [pow_le_pow_left₀ q.ht.le ht 2]

theorem average_debit (M : ℕ) {p : R → Site n s.d m} (hp : Function.Injective p) :
    q.μ s (double (q.H s) (readout s.k M q.r p)) ≤ rowCap q.ω q.t M / (Fintype.card R:ℝ) := by
  rw [← h.rate_eq,H,← crystal_ham h.shape _ _ _ q.hw]
  exact readout_cost _ q.positive.le M hp

theorem dipole (a : Fin m) (i : Fin n)
    (he : 0 < ε) (hh : Label.Resolved s.k q.ω q.r ε k)
    (hc : 2*q.fee k ≤ s.β*ε^2) (hl : 0 < L) (hl' : |q.fee k|+10 ≤ L*ε)
    {p : R → Site n s.d m} (hp : Function.Injective p)
    (hd : L^2*65536*rowCap q.ω q.t M ≤ (Fintype.card R:ℝ)) :
    |q.μ s ((q.field s a 0 - q.field s a (unit i)) * readout s.k M q.r p)| ≤ 5*ε := by
  have hq := h.shape.ready q.hw q.hr h.hk
    (by rw [abs_of_pos q.ht]; exact q.hi : |q.t| ≤ 10^(-50:ℤ))
  have hb := single_row (K:=s.k) (ω:=q.ω) (r:=q.r) (γ:=q.γ)
    (adjacent_mask k) a h.he q.ht q.hx h.late i 0
  refine Test.equal_dipole (q.symm s) (readout_sym ..) (readout_norm ..)
    h.late hb he hc hl hl' ?_ ?_ ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (h.average_debit M hp) (by positivity)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    exact hd
  · rw [field,field,transpose_sub,bare_sym,bare_sym]
  · exact (minus_cap (bare_norm ..) (bare_norm ..)).trans (by norm_num)
  have hu := (hh (point a) 0 (hq.cut _)).minus (hh (point a) (step i 0) (hq.cut _))
  have hr : red s.d (unit i) = step i 0 := by simpa only [zero_add] using to_step (d:=s.d) i 0
  rw [sub_sub_sub_comm] at hu
  simp only [wrap,field,samplePoint,map_zero,hr,Matrix.mul_sub,Matrix.sub_mul,point] at hu ⊢
  exact hu

theorem projected (a b : Fin m) (x : Point n) (p : R → Point n)
    (hn : ∀ j, red s.d (p j) ≠ red s.d x) (he : 0 < ε) (hm : 4 ≤ ((M:ℝ)+1)*ε^2) :
    |(avg fun j => franck q.r ^ 2 * q.atBox s a b (p j - x)) -
      q.μ s (q.field s a x * readout s.k M q.r (samplePoint s b ∘ p))| ≤ ε := by
  simp only [← q.observe s a b]
  exact readout_cor (x:=samplePoint s a x) (q.law s) q.hw (samplePoint s b ∘ p)
    (fun j h => hn j (congrArg Prod.fst h)) h.one he hm q.r

end Fits
end Params
end HHM.Ground
