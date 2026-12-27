module

public import Mirror.MeanPair
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The bare order parameter, with the normalization of the lattice.
The cutoff need only be large enough for the two atomic coefficient limits. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal
namespace HHM.Cells
open HHM.System
set_option synthInstance.maxSize 8192
variable {n d m K : ℕ} {γ ξ ω r c δ g β : ℝ}

open HHM.Atom
open Filter

theorem mean_sites {M : Type} [AddCommGroup M] [Module ℝ M] (F : Site n d m → M) :
    HHM.avg F = HHM.avg (fun x : Grid n d => (m:ℝ)⁻¹ • ∑ a, F (x,a)) := by
  rw [HHM.avg,HHM.avg,← Finset.smul_sum,smul_smul,cardinal,Fintype.sum_prod_type,
    mul_inv,vol]

theorem transverse_eq (n d m K : ℕ) :
    transverse K (Site n d m) = HHM.avg (raw (n:=n) (d:=d) m K) := by
  rw [Atom.transverse,ladder_tr,ladder,← avg_add,← avg_scale,mean_sites]
  unfold raw
  congr 1
  funext x
  rw [← Finset.smul_sum,smul_smul,Test.probe]
  change _ • (∑ a, axisX (x,a) K) = _ • (∑ a, axisX (x,a) K)
  congr 1
  ring

theorem mean_eq (n d m K : ℕ) (r : ℝ) :
    HHM.avg (pair (I:=Site n d m) K r) = meanPair n d m K r := by
  rw [mean_sites]
  rfl

def density (d m K : ℕ) (ω r g γ ξ β : ℝ) :=
  thermalAvg (ham 3 d m K ω r g γ ξ) β
    ((meanPair 3 d m K r)ᵀ * meanPair 3 d m K r)

theorem density_cut (sh : Shape 3 d m γ ξ)
    (row : Row 3 m γ (ratio ω r)) (hd : 2 ≤ d) (he : Even d) (hx : 0 ≤ ξ)
    (hx' : ξ ≤ 10^(-16:ℤ)) (hr : r^2 * ω = 1)
    (hk : Atom.Accurate K ω r) (w : Window K ω r g β (transfer ω r) (ratio ω r)) :
    0.0039*franck r^2 - 1600000*g ≤ density d m K ω r g γ ξ β := by
  have : NeZero m := ⟨sh.pos.ne'⟩
  let μ := Time.state (ham 3 d m K ω r g γ ξ) β
  have hh : Law μ := Time.law (hermitian ..) _
  have hz : μ (totalCharge K (Site 3 d m)) = 0 :=
    half_filled (0:Fin 3) m K ω r g γ ξ d β
  have hc : ∀ i, μ (1-Atom.P i K) ≤ (200000*g)^2 := by
    unfold μ
    rw [← crystal_ham sh K r g w.hw]
    exact (crystal sh K r w.hw).cold w.hw w.hb w.hg.le w.hc
  have hw := restore hh hz (by have := w.hg; positivity) hc r
  rw [mean_eq,transverse_eq] at hw
  have ht := spin_order sh row hd he hx hx' hr hk w
  change _ ≤ μ ((meanPair 3 d m K r)ᵀ * meanPair 3 d m K r)
  linarith only [hw,mul_le_mul_of_nonneg_left ht (sq_nonneg (franck r))]

end HHM.Cells
