module

public import Mirror.LocalRT
public import Mirror.ContinuityEq
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Summable error kernel for a nonconstant gauge rotation. The integrated error is controlled by total variation. -/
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

def boxMass (m : ℕ) (f : Grid n d → ℝ) := m * ∑ x, |f x|
def variation (f : Grid n d → ℝ) := ∑ i, ∑ x, |grad f i x|
def errAt (f : Grid n d → ℝ) (x : Grid n d) :=
  ∑ i, ∑ y, |grad f i y| * (8 * (1/2)^dist0 (y-x))

theorem err_pos (f : Grid n d → ℝ) (x : Grid n d) : 0 ≤ errAt f x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

theorem err_total (f : Grid n d → ℝ) :
    ∑ x, errAt f x ≤ variation f * (8 * area n) := by
  rw [variation,Finset.sum_mul]
  simp only [errAt]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm,Finset.sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [← Finset.mul_sum,← Finset.mul_sum]
  have hf := finite_row (fun x => y-x) (fun _ _ he => sub_right_inj.mp he)
  gcongr

theorem quiet.density {M : Op n m u} (h : quiet u M δ) (hd : 0 ≤ δ)
    {f : Grid n u.d → ℝ} {W : ℝ} (hw : boxMass m f ≤ W) :
    Follows (RT.density m u.k f) M W δ where
  bound := (density_le ..).trans hw
  cross := by
    rw [RT.density,lie_first]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ y : Site n u.d m, |f y.1| * δ := by
        refine sum_le_sum fun y _ => ?_
        rw [lie_scale,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
        have hc := (h.Z y).cross
        rw [one_mul] at hc
        exact mul_le_mul (by linarith only [abs_nonneg (f y.1)]) hc (norm_nonneg _) (abs_nonneg _)
      _ = boxMass m f * δ := by rw [← Finset.sum_mul,Fintype.sum_prod_type]; simp [boxMass,← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_right hw hd

variable (h : q.Fits u) (f : Grid n u.d → ℝ) {y : Site n u.d m} {B : Op n m u}
include h

theorem flux_bound (hb : Located {y} B) (hn : ‖B‖ ≤ 1) (v : ℝ) :
    ‖signalMap (q.H u) v B (fluxSum m u.k f q.r q.t q.ξ)‖ ≤ errAt f y.1 * Real.exp |v| := by
  simp only [fluxSum,map_sum,map_smul,errAt,Finset.sum_mul]
  apply (norm_sum_le ..).trans
  refine sum_le_sum fun i _ => (norm_sum_le ..).trans (sum_le_sum fun x _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,mul_assoc |grad f i x|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have ht : |q.t| ≤ 10^(-50:ℤ) := by rw [abs_of_pos q.ht]; exact q.hi
  refine (propagation h.shape q.hw ht (on_current m u.k q.r q.t q.ξ i x h.shape q.hw) hb
    (zone_card m i x h.shape.cap) (zone_space m i x) (single_space _) v).trans ?_
  have ha := current_norm m u.k q.r q.t q.ξ i x h.shape ht
  have hc : 8 * ‖current m u.k q.r q.t q.ξ i x‖ * ‖B‖ ≤ 8 :=
    le_trans (by gcongr : _ ≤ 8*(1:ℝ)*1) (by norm_num)
  gcongr

end HHM.RT
