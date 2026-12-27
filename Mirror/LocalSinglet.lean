module

public import Mirror.Orbital
public import Mirror.Conversion
public import Mirror.CellExpansion
public import Mirror.Rows
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Cost of converting the antisymmetric component at a fixed pair of labels. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal
namespace HHM.Cells
open HHM.System
set_option synthInstance.maxSize 8192
variable {n d m K : ℕ} {γ ξ ω r c δ g β : ℝ}

open Atom
variable {μ : Sq (States (Site n d m) K) →ₗ[ℝ] ℝ}
    {x : Grid n d} {a b : Fin m}

def rate (μ : Sq (States (Site n d m) K) →ₗ[ℝ] ℝ) (c δ : ℝ) (x : Grid n d)
    (a b : Fin m) : Kernel n d m :=
  fun i j => if i = j then 0 else μ ((convert K (x,a) (x,b))ᵀ *
    lie (spin K i j (c*δ) c) (convert K (x,a) (x,b)))

theorem rate_cancel (h : a ≠ b) : Exchangeable (rate μ c δ x a b) x a b where
  ne := h
  sym i j := by
    by_cases hij : i = j
    · subst j; rfl
    have hh : spin K i j (c*δ) c = spin K j i (c*δ) c := by
      rw [spin,spin,Atom.zz,Atom.zz,plane,plane,((off_Z hij).Z).symm.eq,
        ((off_X hij).X).symm.eq,((off_Y hij).Y).symm.eq]
    simp only [rate,ite_eq_right hij,ite_eq_right (Ne.symm hij),hh]
  diag i := by simp [rate]
  off i j hi hi' hj hj' := by
    have hl := skip_convert (K:=K) hi hi'
    have hr := skip_convert (K:=K) hj hj'
    have he : lie (spin K i j (c*δ) c) (convert K (x,a) (x,b)) = 0 :=
      lie_eq_zero (((hl.Z.symm.mul_left hr.Z.symm).sub_left (Commute.one_left _)).smul_left _
        |>.sub_left (((hl.X.symm.mul_left hr.X.symm).sub_left
          (hl.Y.symm.mul_left hr.Y.symm)).smul_left _))
    simp [rate,he]
  kill i hi hj := by
    have he : (x,a) ≠ (x,b) := by simp [h]
    rw [rate,ite_eq_right hi.symm,rate,ite_eq_right hj.symm,← map_add,
      other_zero K he hi hj,map_zero]

theorem rate_bound (h : Law μ) (hn : a ≠ b) (hc : 0 ≤ c) (hd : 1 ≤ δ)
    (hd' : δ ≤ 8) (i j : Site n d m) : |rate μ c δ x a b i j| ≤ 36*c := by
  rw [rate]
  split
  · rw [abs_zero]; positivity
  have he := convert_norm K (show (x,a) ≠ (x,b) by simp [hn])
  refine (h.bound _).trans ((product_le ((norm_tr _).le.trans he)
    (bracket_norm (spin_norm K i j (c*δ) c) he)).trans ?_)
  rw [abs_of_nonneg (mul_nonneg hc (by linarith : 0 ≤ δ)),abs_of_nonneg hc]
  linarith only [mul_le_mul_of_nonneg_left hd' hc]

theorem rate_inside (hn : a ≠ b) :
    rate μ c δ x a b (x,a) (x,b) = (-4*c)*μ (sing K (x,a) (x,b)) := by
  have he : (x,a) ≠ (x,b) := by simp [hn]
  rw [rate,ite_eq_right he,local_gain K he,map_smul,smul_eq_mul]

theorem gain_small {p z : ℝ} (hγ : 3 ≤ γ) (hc : 0 < c) (hm : m ≤ 32)
    (hz : |z| ≤ 3*10^(-16:ℤ)*(7000*c))
    (he : (m:ℝ)*(-(10^(-14:ℤ))*c) ≤ γ*((-4*c)*p)+(0+z)) : p ≤ 10^(-10:ℤ) := by
  have hh : (m:ℝ) ≤ 32 := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (by positivity : 0 < γ*c)
  have hu := (abs_le.mp hz).2
  norm_num at he hu ⊢
  linarith only [he,hu,hc,mul_le_mul_of_nonneg_right hh hc.le,
    mul_le_mul_of_nonneg_right hγ hc.le]

theorem Window.singlet (w : Window K ω r g β c δ) (sh : Shape n d m γ ξ)
    (row : Row n m γ δ) (hx : 0 ≤ ξ) (hx' : ξ ≤ 10^(-16:ℤ))
    (hl : 10^17 ≤ β*(c*g^2)) (x : Grid n d) (a b : Fin m) (hne : a ≠ b) :
    (crystal sh K r w.hw).avg g β (sing K (x,a) (x,b)) ≤ 10^(-10:ℤ) := by
  let G := crystal sh K r w.hw
  let B := convert K (x,a) (x,b)
  let F := rate (G.avg g β) c δ x a b
  have he : (x,a) ≠ (x,b) := by simp [hne]
  have ht := (transition K G he).stability w.hr w.hw w.hb w.hg.le w.hi w.hc hl
  have hh : (∑ e, G.avg g β (Bᵀ * lie (G.ideal c δ e) B)) = weighted γ ξ (fees F F) := by
    rw [weighted]
    refine sum_congr rfl fun e _ => ?_
    simp only [ideal,lie_scale,Matrix.mul_smul,map_smul,smul_eq_mul,fees,ite_self,F,
      rate,ite_eq_right (Arc.diff e)]
    rfl
  rw [hh] at ht
  have hg : 3 ≤ γ := by cases row <;> norm_num
  have hc : 0 < c := by linarith only [w.hr.lo]
  have he' : Exchangeable F x a b := rate_cancel hne
  have hb := he'.extra sh.dim sh.cap hc.le
    (rate_bound (G.law g β) hne hc.le w.hr.lower w.hr.upper)
  have hm := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) m)
  rw [weighted_eq sh.pos row.params.1,he'.cancel.1,he'.cancel.2] at hm
  unfold F at hm
  rw [rate_inside hne] at hm
  refine gain_small hg hc sh.cap ?_ hm
  rw [abs_mul]
  exact mul_le_mul (bonus_abs hx hx') hb (abs_nonneg _) (by norm_num)

end HHM.Cells
