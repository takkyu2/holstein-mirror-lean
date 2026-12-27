module

public import Mirror.RodPotential
public import Mirror.SiteSignal
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The clock row for the two-tent source, in units of the atomic pair-transfer coefficient. -/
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

open Test
variable {m P k : ℕ} {q : Params n m} {u : Box} {w : ℝ}

def price (n R W : ℕ) (Jm : ℝ) := 2*(R:ℝ)^5 * breadth n W / Jm

theorem priced_arith {p G J x : ℝ} (hx : 0 < x) (hj : 0 < J)
    (ht : J ≤ 32*10^(-100:ℤ)) (hr : 1 ≤ R)
    (hg : G ≤ 4 * (R:ℝ)^5 * breadth n W)
    (hp : p ≤ 0.251 / (J * (x*65536)) * G) :
    65536 * x * p + 65536 * debit n R W ≤ price n R W J := by
  have hw : 0 ≤ breadth n W := by unfold breadth; positivity
  have hh : 65536 * x * p * J ≤ 0.251 * G := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hp
    linarith only [hp]
  have hc : 0 ≤ (R:ℝ)^4 * breadth n W := by positivity
  have hb := mul_le_mul_of_nonneg_left ht hc
  have hq := mul_le_mul_of_nonneg_left (by exact_mod_cast hr : (1:ℝ) ≤ R) hc
  rw [price,le_div_iff₀ hj,debit]
  norm_num at hb
  linarith only [hh,hg,hb,hq,hc]

theorem mJ_cap (h : q.Fits u) : m*q.J ≤ 32*10^(-100:ℤ) := by
  have hh : q.J ≤ 10^(-100:ℤ) := rate_max q.hw q.r (by rw [abs_of_pos q.ht]; exact q.hi)
  exact mul_le_mul (by exact_mod_cast h.shape.cap) hh q.Jpos.le (by norm_num)

theorem priced_trial (h : q.Fits u) (hs : Sampled q.ω q.r P w)
    (j : Fin n) (hp : 1 ≤ R) (hr : 4*R ≤ 2*(u.d+1)) (hw : 2^k ≤ 2*(u.d+1)) :
    Priced (q.H u) u.β (mix (source q u P w) (trial j u.d R (2^k)))
      (price n R (2^k) (m*q.J)) := by
  obtain ⟨l,hl⟩ := fits h.late
  have hlb : ((l+1:ℕ):ℝ)*span ≤ u.β := by rw [span,mul_comm,Nat.cast_add,Nat.cast_one]; exact hl.left
  have hm := h.shape.pos
  have hm' := h.shape.cap
  refine ⟨mix_sym (pair_tr (q.symm u)) _,l,hl,?_⟩
  obtain ⟨i,hi⟩ := row_rebate (piece m (l+1) P q.ω q.r w (q.H u) u.β site)
    (fun x y _ _ hij => off_piece (q.symm u) hs x y hij) (trial j u.d R (2^k))
    (fun i => transverse_contact u.k q.γ h.he hm hm' q.ht q.hx.le hs hlb i j hr hw)
  obtain ⟨p,he,hg⟩ := trial_potential j (by omega : R ≤ 2*(u.d+1)) hw
  have ht : 0 < transfer q.ω q.r := by linarith only [q.hc]
  have hh := H12 (γ:=q.γ) n u.d u.k h.he hm q.ht q.hx.le (Nat.succ_pos l) hs hlb ht p
  rw [Test.Q,experiment,Test.expand,he,span] at hh
  have hj := mul_pos (by exact_mod_cast hm : (0:ℝ) < m) q.Jpos
  exact ⟨i,hi.trans (priced_arith (by positivity) hj (mJ_cap h) hp hg hh)⟩

end HHM.RT.Rod
