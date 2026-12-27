module

public import Mirror.SplitTime
public import Plaquette.Facet
public import Plaquette.Splice
import Mathlib.Tactic.Positivity

/-! The first of two distinct labels. The exchange sign records which
label occurs first. The operator appearing here is a thermal average
within a single bin. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Mirror Plaquette.Surface
open Plaquette.Local Plaquette.Lattice.Time
open Filter Topology
open scoped Matrix.Norms.Operator
namespace HHM.Word
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (H : Sq I) (w : ℝ) (A : Sq I)

def pulse := block ((-w) • H) Bool.toNat (fun _ => A) {false}

def pulseN (n : ℕ) := scan H Bool.toNat (fun _ => A) w (dt n) n {false}

theorem pulse_limit : Tendsto (pulseN H w A) atTop (𝓝 (pulse H w A)) :=
  scan_limit ..

theorem block_single (F : Bool → Sq I) (q : Bool) :
    block ((-w) • H) Bool.toNat F {q} = pulse H w (F q) := by
  refine tendsto_nhds_unique (scan_limit H Bool.toNat F w {q})
    ((pulse_limit H w (F q)).congr' (Eventually.of_forall ?_))
  intro n
  simp only [pulseN,scan_one]

theorem clock_sign (q : Bool) : signAt Bool.toNat q univ = polarity q := by
  cases q <;> norm_num [Wedge.sign_eq,Wedge.flip,polarity,Fintype.univ_bool]

theorem erase_clock (q : Bool) : (univ : Finset Bool).erase q = {!q} := by
  cases q <;> decide

theorem change_step (F : Bool → Sq I) (Y : Table I Bool) (q : Bool)
    (hf : F (!q) = 0) (hy : Y univ = 0) (r : ℝ) (n : ℕ) :
    let Z := (snapStep ((-w) • H) Bool.toNat F r ^ n) Y
    Z {!q} = heat H ((n:ℝ)*(r*w)) * Y {!q} ∧
    Z univ = polarity q • (scan H Bool.toNat F w r n {q} * Y {!q}) := by
  induction n with
  | zero => simp [heat_zero,scan_start]; simpa only [Fintype.univ_bool] using hy
  | succ n ih =>
    let Z := (snapStep ((-w) • H) Bool.toNat F r ^ n) Y
    change Z {!q} = _ ∧ Z univ = _ at ih
    have hv (s : Fock Bool) :
        ((snapStep ((-w) • H) Bool.toNat F r ^ (n+1)) Y) s =
        heat H (r*w) * Z s +
        r • ∑ i ∈ s, signAt Bool.toNat i s • (F i * (heat H (r*w) * Z (s.erase i))) := by
      rw [pow_succ']
      change snapStep ((-w) • H) Bool.toNat F r Z s = _
      rw [snap_eq,smul_smul,mul_neg,heat]
    constructor
    · rw [hv,sum_singleton,hf,zero_mul,smul_zero,smul_zero,add_zero,ih.1,
        ← Matrix.mul_assoc,← heat_add,Nat.cast_succ,add_mul,one_mul,add_comm (r*w)]
    · have hh : signAt Bool.toNat q {q} = 1 := by simp [Wedge.sign_eq,Wedge.flip]
      rw [hv,sum_eq_single_of_mem q (mem_univ _)]
      · rw [ih.2,clock_sign,erase_clock,ih.1,scan_cons,sum_singleton,hh,one_smul,erase_singleton,
          scan_empty]
        simp only [add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,smul_add,
          smul_comm r (polarity q)]
      intro j _ hj
      have h : j = !q := by cases j <;> cases q <;> simp_all
      rw [h,hf,zero_mul,smul_zero]

theorem take_first (F : Bool → Sq I) (Y : Table I Bool) (q : Bool)
    (hf : F (!q) = 0) (hy : Y univ = 0) :
    integrate (driving ((-w) • H) Bool.toNat F) Y univ =
      polarity q • (pulse H w (F q) * Y {!q}) := by
  rw [← block_single H w F q]
  refine tendsto_nhds_unique
    ((snap_limit ((-w) • H) Bool.toNat F Y).apply_nhds univ)
    ((((scan_limit H Bool.toNat F w {q}).mul_const (Y {!q})).const_smul (polarity q)).congr'
      (Eventually.of_forall fun n => (change_step H w F Y q hf hy (dt n) n).2.symm))

end HHM.Word
