module

public import Mirror.Carrier
public import Mirror.Reach
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The spatially weighted virial estimate. Local comparison errors are charged only on the three-step neighborhood. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal
namespace HHM.Cells
open HHM.System
set_option synthInstance.maxSize 8192
variable {n d m K : ℕ} {γ ξ ω r c δ g β : ℝ}

open Walk
variable {N : ℕ}
set_option maxHeartbeats 1000000

def paidD (G : Model 2 d m K) (g β : ℝ) (x y : Board d) :=
  G.avg g β (lie (G.probe (sites m y) g) (lie (G.ham g) (G.probe (sites m x) g)))

def idealD (G : Model 2 d m K) (g β c δ : ℝ) (x y : Board d) :=
  ∑ e, G.avg g β (G.response c δ (sites m x) (sites m y) e)

theorem row_error (G : Model 2 d m K) (w : Window K ω G.r g β c δ)
    (hw : G.ω = ω) (hm : m ≤ 32) (hd : 2*N+2 ≤ d) (x : Board d) :
    (∑ y, Walk.gram d N x y * paidD G g β x y) ≤
      g^2 * (∑ y, Walk.gram d N x y * idealD G g β c δ x y) + err*g^2 := by
  subst ω
  have hs (v : Board d) : (sites m v).card ≤ 32 := by rw [sites_card]; exact hm
  let s := G.three (sites m x)
  let t := s.image Prod.fst
  have hh : t.card ≤ 5000000000 := card_image_le.trans (G.three_card (hs _))
  have he (y : Board d) (hy : y ∈ univ) (ht : y ∉ t) :
      Walk.gram d N x y * paidD G g β x y -
        g^2 * (Walk.gram d N x y * idealD G g β c δ x y) = 0 := by
    have he : Disjoint (sites m y) s := by
      apply disjoint_left.mpr
      intro i hi hi'
      exact ht (mem_image.mpr ⟨i,hi',((sites_mem _ _).mp hi).symm⟩)
    simp only [paidD,idealD,G.probe_apart g he,G.respond_apart c δ he,map_zero,
      mul_zero,sub_zero,sum_const_zero]
  rw [← sub_le_iff_le_add',Finset.mul_sum,← sum_sub_distrib,
    ← sum_subset (subset_univ t) he]
  have hu (y : Board d) :
      Walk.gram d N x y * paidD G g β x y -
        g^2 * (Walk.gram d N x y * idealD G g β c δ x y) ≤ 2*(10^(-20:ℤ)*g^2) := by
    have ha := G.respond w.hr w.hw w.hb w.hg.le w.hi w.hc
      ((hs x).trans (by decide)) ((hs y).trans (by decide))
    have ht := mul_le_mul (gram_abs hd x y) ha (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at ht
    unfold paidD idealD
    linarith only [(abs_le.mp ht).2]
  refine (sum_le_sum fun y _ => hu y).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hh' : (t.card:ℝ) ≤ 5000000000 := by exact_mod_cast hh
  norm_num [err]
  linarith only [mul_le_mul_of_nonneg_right hh' (sq_nonneg g)]

theorem Window.all_rows (w : Window K ω r g β c δ) (sh : Shape 2 d m γ ξ)
    (hd : 2*N+2 ≤ d) :
    let G := crystal sh K r w.hw
    let μ := G.avg g β
    (∑ x, ∑ y, Walk.gram d N x y * paidD G g β x y) ≤
      g^2 * (c * price μ γ ξ δ N) + vol 2 d * (err*g^2) := by
  intro G μ
  have he := sum_le_sum (s:=univ) fun x _ => row_error G w rfl sh.cap hd x
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul,card_univ] at he
  unfold idealD at he
  rw [response_sum sh r g β c δ w.hw N (w.valid sh)] at he
  exact he

theorem collapse {X : Type} [Fintype X] (F G : Sq X) (q : X → X → ℝ) :
    (∑ z, ∑ x, ∑ y, (F z x * G z y) * q x y) =
      ∑ x, ∑ y, (Fᵀ * G) x y * q x y := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]

theorem debit_slow (G : Model 2 d m K) (g β : ℝ) (N : ℕ) (hm : 0 < m) :
    size 2 d m * debit (G.avg g β) (G.ham g)
      (fun z => mix (adjusted G g) (slow d N z)) =
    ∑ x, ∑ y, Walk.gram d N x y * paidD G g β x y := by
  have hh (z : Board d) :
      G.avg g β (double (G.ham g) (mix (adjusted G g) (slow d N z))) =
        (m:ℝ)⁻¹ * ((m:ℝ)⁻¹ * (∑ x, ∑ y, (slow d N z x * slow d N z y) * paidD G g β x y)) := by
    simp only [double,mix,lie_first,lie_last,lie_scale,lie_smul,adjusted,map_sum,map_smul,
      smul_eq_mul,paidD,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [debit,HHM.avg]
  simp only [smul_eq_mul,hh,← Finset.mul_sum,collapse,slow_tr,size,vol,Walk.gram]
  field_simp

end HHM.Cells
