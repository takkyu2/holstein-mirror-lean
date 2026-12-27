module

public import Mirror.Model
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Elementary equalities for the finite sections. -/
@[expose] public section
noncomputable section
open Finset Matrix Plaquette Plaquette.Tensor Plaquette.Crystal
open scoped Kronecker
namespace HHM
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}

theorem localPh_T (x : I) (A : Sq (Ph K)) :
    (localPh x A)ᵀ = localPh x Aᵀ := by
  ext i j; simp only [localPh,of_apply,transpose_apply]
  exact if_congr (by simp [eq_comm]) rfl rfl

theorem oscillator_sym (K : ℕ) (x : I) : (oscillator K x)ᵀ = oscillator K x := by
  rw [oscillator,← kroneckerMap_transpose,transpose_one,localPh_T,levelOp,diagonal_transpose]

omit [Fintype I] in
theorem number_T (i : I) : (number i)ᵀ = number i := diagonal_transpose _

theorem odd_sym (K : ℕ) (x : I) : (oddSite K x)ᵀ = oddSite K x := by
  rw [oddSite,← kroneckerMap_transpose,transpose_one,Mirror.hub,transpose_sub,transpose_add,
    transpose_smul,transpose_mul,number_T,number_T]
  simp [number,diagonal_mul_diagonal,mul_comm]

theorem move_T (K : ℕ) (r : ℝ) (x y : I) : (move K r x y)ᵀ = move K r y x := by
  simp only [move,transpose_sum,transpose_mul,transpose_transpose]

theorem bond_T (K : ℕ) (r : ℝ) (x y : I) : (bond K r x y)ᵀ = bond K r x y := by
  rw [bond,transpose_add,move_T,move_T,add_comm]

theorem bond_swap (K : ℕ) (r : ℝ) (x y : I) : bond K r x y = bond K r y x := add_comm _ _

variable {n d m : ℕ}

theorem hermitian (n d m K : ℕ) (ω r t γ ξ : ℝ) :
    (ham n d m K ω r t γ ξ).IsSymm := by
  simp only [IsSymm,ham,localSum,links,siteHam,transpose_sum,transpose_add,transpose_sub,
    transpose_smul,bond_T,oscillator_sym,odd_sym]

theorem sum_directions (m K : ℕ) (r t ξ : ℝ) (i : Fin n) (x : Grid n d) :
    directed m K r t ξ i x + (directed m K r t ξ i x)ᵀ = links m K r t ξ i x := by
  simp only [directed,links,bond,transpose_sum,transpose_smul,move_T,smul_add,sum_add_distrib]

theorem zero_field (n d m K : ℕ) (ω r t γ ξ : ℝ) :
    peierls m K ω r t γ ξ (0 : Fin n → Grid n d → ℝ) = liftR (ham n d m K ω r t γ ξ) := by
  have sub {B : Type} (A C : Sq B) : liftR (A-C) = liftR A - liftR C := by ext; simp
  simp only [peierls,chargedHop,Pi.zero_apply,zero_div,neg_zero,Complex.ofReal_zero,
    zero_mul,Complex.exp_zero,one_smul,← liftR_add,sum_directions,ham,sub,liftR_sum]

end HHM
