module

public import Mirror.Column
public import Mirror.Trapping
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Lowest singlets in each finite section. The energy converges to the common variational infimum. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open scoped Kronecker
open Filter Topology HHM.Full Plaquette.Lattice.Time
namespace HHM.Strand.Cut
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {k l : ℕ} {G : Net I E} {ω r t T y : ℝ}

structure Lowest (H : Sq (States I l)) (a : ℝ) (v : States I l → ℝ) : Prop where
  unit : v ⬝ᵥ v = 1
  bottom : Lower H a
  eigen : H *ᵥ v = a • v
  spin : Singlet v

theorem lowest_exists (hw : 0 < ω) (r : ℝ) (ht : ∀ i, strengthAt G t i ≤ T)
    (hn : 0 ≤ T) (hm : 0 < margin T) (k : ℕ) :
    ∃ a v, Lowest (G.full k ω r t) a v := by
  let A : System I E k := ⟨G,ω,r,hw.le⟩
  have h : Budget A t T := ht
  obtain ⟨i,hi⟩ := bottom (A.ham_sym t)
  exact ⟨_,_,mode_norm (A.ham_sym t) i,hi,mode_eigen (A.ham_sym t) i,
    finite_singlet h hn hm hi (mode_eigen (A.ham_sym t) i)⟩

variable {a : ℕ → ℝ} {v : ∀ k, States I k → ℝ}
    {H : ∀ k, Sq (States I k)}

theorem approach (hc : (fockTower I).MatrixField H) (hf : Floor H y)
    (ha : ∀ k, Lowest (H k) (a k) (v k)) : Tendsto a atTop (𝓝 y) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    refine Eventually.of_forall fun k => hb.trans_le ?_
    have hi := hf.1 k (v k)
    rwa [(ha k).unit,mul_one,(ha k).eigen,dotProduct_smul,(ha k).unit,smul_eq_mul,mul_one] at hi
  intro b hb
  obtain ⟨k,w,hw,_,he⟩ := hf.2 (b-y) (sub_pos.mpr hb)
  filter_upwards [eventually_ge_atTop k] with l hl
  have hi := variational _ (hc hl) (ha l).bottom w
  rw [hw,mul_one] at hi
  linarith only [he,hi]

theorem base_cost {b : ℝ} {u : States I l → ℝ} (hb : Lowest (G.full l ω r t) b u) :
    u ⬝ᵥ (Net.base l ω I *ᵥ u) ≤ b + kineticCost E t := by
  have hh := (abs_le.mp ((abs_form (G.full l ω r t - Net.base l ω I) u).trans
    (mul_le_mul_of_nonneg_right (kinetic_bound G l ω r t) (nn _)))).1
  rw [sub_mulVec,dotProduct_sub,hb.eigen,dotProduct_smul,hb.unit,mul_one,smul_eq_mul,mul_one] at hh
  linarith

theorem lost {b : ℝ} {u : States I l → ℝ} (hb : Lowest (G.full l ω r t) b u)
    (hw : 0 ≤ ω) (h : k ≤ l) :
    ((k:ℝ)+1)*ω*(1 - (u ∘ (fockTower I).more h) ⬝ᵥ (u ∘ (fockTower I).more h)) ≤
      b + kineticCost E t := by
  simpa only [norm_rest,hb.unit] using (trapped h hw u).trans (base_cost hb)

end HHM.Strand.Cut
