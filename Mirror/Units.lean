module

public import Mirror.Atomic
public import Mirror.Beam

/-! Matrix units with an arbitrary local phonon operator. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Kronecker Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} (x : I)

def tile (i j : Fin 4) : Sq (Ph K) →ₗ[ℝ] Sq (States I K) where
  toFun A := e x i j ⊗ₖ (place x K A)
  map_add' A B := by rw [map_add,kronecker_add]
  map_smul' a B := by rw [map_smul,kronecker_smul]; rfl

theorem tile_eq (i j : Fin 4) (A : Sq (Ph K)) :
    tile x i j A = e x i j ⊗ₖ localPh x A := rfl

theorem tile_mul (i j k l : Fin 4) (A B : Sq (Ph K)) :
    tile x i j A * tile x k l B = if j = k then tile x i l (A*B) else 0 := by
  simp only [tile_eq,← mul_kronecker_mul,e_mul,loc_mul]
  split <;> simp

theorem tile_tr (i j : Fin 4) (A : Sq (Ph K)) :
    (tile x i j A)ᵀ = tile x j i Aᵀ := by
  rw [tile_eq,← kroneckerMap_transpose,e_tr,localPh_T]; rfl

omit [Fintype I] [DecidableEq I] in
theorem kron_sum {A B : Type} [Fintype A] (S : A → Sq I) (T : Sq B) :
    (∑ a, S a) ⊗ₖ T = ∑ a, S a ⊗ₖ T := by
  ext ⟨_,_⟩ ⟨_,_⟩; simp only [kronecker_apply,Matrix.sum_apply,Finset.sum_mul]

omit [Fintype I] [DecidableEq I] in
theorem kron_sub {B : Type} (S U : Sq I) (T : Sq B) :
    (S-U) ⊗ₖ T = S ⊗ₖ T - U ⊗ₖ T := by
  ext ⟨_,_⟩ ⟨_,_⟩; simp only [kronecker_apply,Matrix.sub_apply,sub_mul]

theorem tile_sum (K : ℕ) : ∑ i, tile x i i (1 : Sq (Ph K)) = 1 := by
  simp only [tile_eq,loc_one,← kron_sum,e_sum,one_kronecker_one]

theorem whole (K : ℕ) : tile x 0 0 (1 : Sq (Ph K)) + tile x 1 1 1 + tile x 2 2 1 + tile x 3 3 1 = 1 := by
  simpa [Fin.sum_univ_succ,add_assoc] using tile_sum x K

theorem tile_norm (i j : Fin 4) (A : Sq (Ph K)) :
    ‖tile x i j A‖ ≤ ‖A‖ := by
  rw [tile_eq]
  refine le_trans (tensor_norm ..) ((mul_le_of_le_one_left (norm_nonneg _) (e_short ..)).trans ?_)
  exact loc_norm ..

def u (i j : Fin 4) (n m : Ph K) := tile x i j (single n m 1)

theorem u_tr (i j : Fin 4) (n m : Ph K) : (u x i j n m)ᵀ = u x j i m n := by
  rw [u,tile_tr,transpose_single]; rfl

theorem u_mul (i j k l : Fin 4) (n m a b : Ph K) :
    u x i j n m * u x k l a b =
      if j = k ∧ m = a then u x i l n b else 0 := by
  simp only [u,tile_mul]
  by_cases h : m = a
  · subst a; simp [single_mul_single_same]
  simp [h,single_mul_single_of_ne _ _ _ _ h]

theorem u_sum (K : ℕ) : ∑ i, ∑ n : Ph K, u x i i n n = 1 := by
  simp only [u,← map_sum,sum_single_one,tile_sum]

theorem idem (i : Fin 4) (n : Ph K) : Projection (u x i i n n) :=
  ⟨u_tr ..,by simp [u_mul]⟩

theorem u_norm (i j : Fin 4) (n m : Ph K) : ‖u x i j n m‖ ≤ 1 := by
  have he := short (idem x j m)
  rw [← show (u x i j n m)ᵀ * u x i j n m = u x j j m m by simp [u_tr,u_mul],
    gram_norm] at he
  nlinarith

theorem odd_eq (K : ℕ) : oddSite K x = tile x 1 1 1 + tile x 2 2 1 := by
  simp only [oddSite,hub_eq,add_kronecker,tile_eq,loc_one]

theorem charge_eq (K : ℕ) : charge K x = tile x 3 3 1 - tile x 0 0 1 := by
  simp only [charge,z_eq,kron_sub,tile_eq,loc_one]

theorem c_up_eq (K : ℕ) (r : ℝ) : createW K r x false =
    tile x 1 0 (displacement K r) + tile x 3 2 (displacement K r) := by
  simp only [createW,c_up,add_kronecker,tile_eq]

theorem c_dn_eq (K : ℕ) (r : ℝ) : createW K r x true =
    tile x 2 0 (displacement K r) - tile x 3 1 (displacement K r) := by
  simp only [createW,c_dn,kron_sub,tile_eq]

theorem bare_eq (K : ℕ) (r : ℝ) : pair K r x = tile x 0 3 (bareShift K r) := by
  rw [pair,e_pair,e_tr]; rfl

end HHM.Atom
