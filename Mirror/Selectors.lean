module

public import Mirror.Network
import Mathlib.Tactic.Positivity

/-! The local oscillator spectral measure. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Kronecker Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} (x : I)

def N (n : Ph K) := (1 : Op (Spin I)) ⊗ₖ localPh x (single n n (1:ℝ))

theorem N_tr (n : Ph K) : (N x n)ᵀ = N x n := by
  rw [N,← kroneckerMap_transpose,transpose_one,localPh_T,transpose_single]

theorem N_eq (n : Ph K) : N x n = ∑ i, u x i i n n := by
  simp only [N,u,tile_eq,← kron_sum,e_sum]

theorem N_sum (K : ℕ) : ∑ n : Ph K, N x n = 1 := by
  simp only [N_eq]
  rw [sum_comm,u_sum]

theorem N_tile (n : Ph K) (i j : Fin 4) (A : Sq (Ph K)) :
    N x n * tile x i j A = tile x i j (single n n 1 * A) := by
  rw [N,tile_eq,← mul_kronecker_mul,one_mul,loc_mul]; rfl

theorem N_unit (n m l : Ph K) (i j : Fin 4) :
    N x n * u x i j m l = if n = m then u x i j m l else 0 := by
  rw [u,N_tile]
  split
  · next h => subst m; rw [single_mul_single_same,one_mul]
  next h => rw [single_mul_single_of_ne _ _ _ _ h,map_zero]

theorem N_mul (n m : Ph K) : N x n * N x m = if n=m then N x n else 0 := by
  rw [N_eq x m,Finset.mul_sum]
  simp only [N_unit]
  split
  · next h => subst m; simp [N_eq]
  simp

theorem N_proj (n : Ph K) : Projection (N x n) := ⟨N_tr ..,by simp [N_mul]⟩

theorem N_off {x y : I} (h : x ≠ y) (n : Ph K) : Skip x (N y n) := off_ph h _

theorem N_comm {R : Sq (States I K)} (h : Skip x R) (n : Ph K) : Commute R (N x n) := by
  rw [N_eq]
  exact Commute.sum_right _ _ _ (fun _ _ => h ..)

theorem N_diag (n : Ph K) :
    N x n = diagonal (fun z : States I K => if z.2 x = n then (1:ℝ) else 0) := by
  ext ⟨a,v⟩ ⟨b,w⟩
  simp only [N,kronecker_apply,Matrix.one_apply,localPh,of_apply,Matrix.single_apply,
    diagonal_apply,Prod.mk.injEq]
  by_cases h : a = b
  · subst b
    by_cases hv : v = w
    · subst w; simp [eq_comm]
    simp only [hv,ite_false,ite_true,one_mul,and_false]
    split
    · next he =>
      rw [ite_eq_right]
      exact fun hn => hv (funext fun i => by
        by_cases hi : i = x
        · subst i; exact hn.1.symm.trans hn.2
        exact he i hi)
    rfl
  simp [h]

variable {x y : I}

def both (x y : I) (n m : Ph K) := N x n * N y m

theorem both_comm (h : x ≠ y) (n m : Ph K) : Commute (N x n) (N y m) :=
  N_comm y (N_off h.symm _) _

theorem both_rev (h : x ≠ y) (n m : Ph K) : both y x m n = both x y n m :=
  (both_comm h n m).symm.eq

theorem both_sum (x y : I) (K : ℕ) : ∑ n : Ph K, ∑ m, both x y n m = 1 := by
  simp only [both,← Finset.mul_sum,N_sum,mul_one]

theorem both_proj (h : x ≠ y) (n m : Ph K) : Projection (both x y n m) where
  symm := by rw [IsSymm,both,transpose_mul,N_tr,N_tr,(both_comm h n m).eq]
  idem := by
    rw [both,← Matrix.mul_assoc,Matrix.mul_assoc (N x n),← (both_comm h n m).eq,
      ← Matrix.mul_assoc,(N_proj x n).idem,Matrix.mul_assoc,(N_proj y m).idem]

end HHM.Atom
