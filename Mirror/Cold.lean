module

public import Mirror.Disconnect
public import Mirror.Factor
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Local energy and excitation probability by a one-site Gibbs comparison.
The reference retains half of the unbounded atomic energy. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

open Time
variable {g β : ℝ}

def soft (g : ℝ) (i : I) := G.rest g i + (1/2:ℝ) • siteHam K G.ω i

theorem soft_sym (g : ℝ) (i : I) : (G.soft g i).IsSymm :=
  (G.rest_sym g i).add ((site_symm ..).smul _)

theorem soft_ratio (hw : 1 ≤ G.ω) (hb : 1024 ≤ β) (g : ℝ) (i : I) :
    partition (G.soft g i) β ≤ Real.exp 1 * partition (G.ham g) β := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (G.cut_partition g β i) (Real.exp_pos _).le)
  have hh := free_trace (G.cut_skip g i) G.ω β 1
  rw [one_smul,mul_one,← G.cut_eq] at hh
  rw [soft,free_trace (G.cut_skip g i),hh,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Time.positive (G.rest_sym g i) β).le
    (dim_pos K).le)
  exact (part_upper K hw (by linarith)).trans (le_mul_of_one_le_right (Real.exp_pos _).le
    (by linarith only [part_lower K G.ω β]))

theorem local_pressure (hw : 1 ≤ G.ω) (hb : 1024 ≤ β) (g : ℝ) (i : I) :
    β * (G.avg g β (G.incident g i) + (1/2:ℝ) * G.avg g β (siteHam K G.ω i)) ≤ 1 := by
  let a := G.avg g β ((-β) • G.ham g - (-β) • G.soft g i)
  have he : partition (G.ham g) β ≤ Real.exp a * partition (G.soft g i) β :=
    Gibbs.endpoint ((G.ham_sym g).smul _) ((G.soft_sym g i).smul _) (le_refl _)
  have hh := he.trans (mul_le_mul_of_nonneg_left (G.soft_ratio hw hb g i)
    (Real.exp_pos _).le)
  rw [← mul_assoc,← Real.exp_add] at hh
  have hp : 1 ≤ Real.exp (a+1) :=
    le_of_mul_le_mul_right (by rw [one_mul]; exact hh) (Time.positive (G.ham_sym g) β)
  rw [Real.one_le_exp_iff] at hp
  have hs : G.ham g - G.soft g i = G.incident g i + (1/2:ℝ) • siteHam K G.ω i := by
    rw [soft,rest,cut]; module
  unfold a at hp
  rw [← smul_sub,hs,map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul] at hp
  linarith only [hp]

theorem local_cost (hw : 1 ≤ G.ω) (hb : 1024 ≤ β) (hg : 0 ≤ g)
    (hc : 1 ≤ β*g^2) (i : I) :
    G.avg g β (siteHam K G.ω i) ≤ 10^10*g^2 := by
  have ha : G.avg g β (G.incident g i) + (1/2:ℝ) * G.avg g β (siteHam K G.ω i) ≤ g^2 :=
    le_of_mul_le_mul_left ((G.local_pressure hw hb g i).trans hc) (by linarith)
  have h := G.law g β
  have hd : ‖G.incident g i‖ ≤ g * 4096 := by
    have he := G.toNet.slit_norm K G.r g i
    rw [abs_of_nonneg hg] at he
    exact he
  let q := G.avg g β (Q i K)
  have ht : |G.avg g β (G.incident g i)| ≤ 2 * Real.sqrt q * (g * 4096) :=
    (h.tail_miss (Atom.P_proj i K) (G.inc_off g i)).trans
      (mul_le_mul_of_nonneg_left hd (by positivity))
  have hh : Real.sqrt q ^ 2 = q := Real.sq_sqrt (h.proj_le (Q_proj i K)).2
  have hx : 1/2 * q ≤ G.avg g β (siteHam K G.ω i) := q_local h i hw
  linarith only [ha,(abs_le.mp ht).1,hh,hx,sq_nonneg (Real.sqrt q - 32768*g),sq_nonneg g]

theorem cold (hw : 1 ≤ G.ω) (hb : 1024 ≤ β) (hg : 0 ≤ g) (hc : 1 ≤ β*g^2) :
    G.Cold (G.avg g β) (200000*g) := by
  intro i
  linarith only [q_local (G.law g β) i hw,G.local_cost hw hb hg hc i,sq_nonneg g]

theorem entropy_cost (hw : 1 ≤ G.ω) (hb : 1024 ≤ β) (hg : 0 ≤ g) (hi : g ≤ 10^(-18:ℤ))
    (hc : 1 ≤ β*g^2) :
    512*G.avg g β G.initial ≤ 0.001 * Fintype.card I := by
  rw [initial,map_sum,Finset.mul_sum]
  have hu : 512 * (10^10*g^2) ≤ 0.001 := by
    norm_num at hi
    linarith only [pow_le_pow_left₀ hg hi 2]
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm (Fintype.card I : ℝ)] using
    (sum_le_sum (s:=univ) fun i _ =>
      (mul_le_mul_of_nonneg_left (G.local_cost hw hb hg hc i) (by norm_num : (0:ℝ) ≤ 512)).trans hu)

end HHM.System
