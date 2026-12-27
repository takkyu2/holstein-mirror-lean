module

public import Mirror.Aligned
public import Mirror.Cold
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Expectation of the exchange reward and of the reserve in the
aligned state. The choice of electronic ordering does not enter. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

variable {μ : Sq (States I K) →ₗ[ℝ] ℝ}
namespace Aligned
variable (ha : Aligned μ) (h : Law μ)
include ha h

theorem left (i : I) (A : Sq (States I K)) : μ (axisX i K * A) = μ A := by
  rw [← h.tr,transpose_mul,axis_sym,ha.along,h.tr]

theorem zero {i : I} (A B : Sq (States I K)) (hc : Commute (axisX i K) B)
    (he : axisX i K * A = -(A * axisX i K)) : μ (A*B) = 0 := by
  have hh := ha.left h i (A*B)
  rw [← Matrix.mul_assoc,he,neg_mul,map_neg,Matrix.mul_assoc,hc.eq,
    ← Matrix.mul_assoc,ha.along] at hh
  linarith

theorem spin_value {i j : I} (he : i ≠ j) (b c : ℝ) : μ (spin K i j b c) = -(b+c) := by
  have hz := ha.zero h (axisZ i K) (axisZ j K) (off_X (K:=K) (Ne.symm he)).Z
    (by rw [XZ,ZX])
  have hy := ha.zero h (axisY i K) (axisY j K) (off_X (K:=K) (Ne.symm he)).Y
    (by rw [XY,YX])
  have hx : μ (axisX i K) = 1 := by simpa [h.one] using ha.along i 1
  rw [spin,map_sub,map_smul,map_smul,zz,plane,map_sub,map_sub,ha.along,hx,h.one,hz,hy,
    smul_eq_mul,smul_eq_mul]
  ring

theorem gain_value (e : E) :
    μ (G.W e) = (G.weight e)^2 * (G.B + G.C) := by
  have he := congrArg μ (G.W_eff e)
  rw [P,bed,← Matrix.mul_assoc,ha.vac,ha.vac,map_neg,eff,map_smul,ha.spin_value h (G.diff e),
    smul_eq_mul,mul_neg,neg_inj] at he
  exact he.symm

theorem empty (i : I) : μ (Q i K) = 0 := by
  have he := ha.vac i 1
  rw [one_mul,h.one] at he
  rw [Q,map_sub,he,h.one,sub_self]

theorem cold : G.Cold μ 0 := fun i => by rw [ha.empty h,zero_pow (by decide)]

theorem reserve (g : ℝ) : μ (G.reserve g) = 0 := by
  have hr := G.total_R h
  simp only [count,ha.empty h,sum_const_zero,mul_zero,abs_nonpos_iff] at hr
  rw [System.reserve,map_add,map_smul,hr,smul_zero,add_zero,initial,map_sum]
  exact sum_eq_zero fun i _ => by rw [← ha.vac i,annihilates,map_zero]

end Aligned

variable [DecidableEq E] {g β : ℝ}

theorem energy_upper (h : Law μ) (ha : Aligned μ) (hg : 0 ≤ g) :
    rotated μ G.rotation g (G.ham g) ≤
      -(g^2 * ∑ e, (G.weight e)^2 * (G.B + G.C)) + Fintype.card E * 4000000000000 * g^3 := by
  have ht := (h.bound _).trans (G.forward hg)
  have hv := G.second_bound h le_rfl (ha.cold G h)
  simp only [gain,map_sum,ha.gain_value G h,mul_zero,abs_nonpos_iff] at hv
  rw [map_sub,map_add,map_smul,ha.reserve G h,smul_eq_mul,zero_add,
    eq_neg_of_add_eq_zero_left hv,mul_neg] at ht
  rw [rotated_apply _ G.rotation_skew]
  linarith only [(abs_le.mp ht).2]

theorem energy_lower (h : Law μ) (hw : 1 ≤ G.ω) (hc : G.Cold μ (200000*g))
    (hg : 0 ≤ g) (hi : g ≤ 10^(-18:ℤ)) :
    -(g^2 * μ G.gain) - Fintype.card E * 12000000000000 * g^3 ≤ μ (G.ham g) := by
  have hs : (-G.rotation)ᵀ = -(-G.rotation) := by rw [transpose_neg,G.rotation_skew]
  have ht := (h.bound _).trans (G.backward hg)
  have he := G.reserve_nonneg (h.rotated hs g) hw hg hi
  rw [rotated_apply _ hs] at he
  rw [map_sub,map_sub,map_smul,smul_eq_mul] at ht
  have hv := G.second_bound h (by positivity) hc
  linarith only [he,(abs_le.mp ht).2,mul_le_mul_of_nonneg_left
    (abs_le.mp hv).1 (sq_nonneg g)]

end HHM.System
