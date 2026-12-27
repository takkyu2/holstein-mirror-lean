module

public import Mirror.Passage

/-! Disjointness in the physical CAR representation. A product
of two remote odd electron factors has no remaining parity string. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Kronecker Matrix.Norms.L2Operator
namespace HHM.Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ} {x y z : I}

omit [Fintype I] [DecidableEq I] in
theorem outside (h : x ≠ y) (q : Bool) : (y,q) ∉ Set.range (placeSpin x) := by
  rintro ⟨i,hi⟩
  exact h (congrArg Prod.fst hi)

theorem off_tensor {A : Op (Spin I)} {B : Sq (Baths I K)}
    (he : ∀ i j, Commute A (e x i j)) (hb : ∀ T, Commute B (localPh x T)) :
    Skip x (A ⊗ₖ B) := by
  intro i j C
  rw [Commute,SemiconjBy,tile_eq,← mul_kronecker_mul,← mul_kronecker_mul,(he i j).eq,(hb C).eq]

theorem off_odd (h : x ≠ y) : Skip x (oddSite K y) := by
  refine off_tensor ?_ (fun _ => Commute.one_left _)
  intro i j
  have hu : Commute (number (y,false)) (e x i j) := Wedge.off_number _ (outside h _) _
  have hd : Commute (number (y,true)) (e x i j) := Wedge.off_number _ (outside h _) _
  exact (hu.add_left hd).sub_left ((hu.mul_left hd).smul_left _)

theorem off_charge (h : x ≠ y) : Skip x (charge K y) := by
  refine off_tensor ?_ (fun _ => Commute.one_left _)
  intro i j
  have hu : Commute (number (y,false)) (e x i j) := Wedge.off_number _ (outside h _) _
  have hd : Commute (number (y,true)) (e x i j) := Wedge.off_number _ (outside h _) _
  exact (hu.add_left hd).sub_left (Commute.one_left _)

theorem off_ph (h : x ≠ y) (A : Sq (Ph K)) :
    Skip x ((1 : Op (Spin I)) ⊗ₖ localPh y A) :=
  off_tensor (fun _ _ => Commute.one_left _) (ph_commute h.symm A)

theorem off_site (h : x ≠ y) (ω : ℝ) : Skip x (siteHam K ω y) :=
  ((off_ph h (levelOp K)).scale ω).add ((off_odd h).scale _)

theorem ground_factor (x : I) (K : ℕ) :
    P x K = (1 - oddSite K x) * ((1 : Op (Spin I)) ⊗ₖ localPh x (gnd K)) := by
  rw [odd_eq,← whole x K,show tile x 0 0 (1 : Sq (Ph K)) + tile x 1 1 1 +
        tile x 2 2 1 + tile x 3 3 1 - (tile x 1 1 1 + tile x 2 2 1) =
        tile x 0 0 1 + tile x 3 3 1 by abel]
  simp only [P_tile,Matrix.add_mul,tile_eq,loc_one,← mul_kronecker_mul,mul_one,one_mul]

theorem off_P (h : x ≠ y) : Skip x (P y K) := by
  rw [ground_factor]
  exact ((Skip.one x).sub (off_odd h)).mul (off_ph h _)

theorem off_move (hy : x ≠ y) (hz : x ≠ z) (r : ℝ) : Skip x (move K r y z) := by
  rw [move_tensor]
  refine off_tensor (fun i j => Commute.sum_left _ _ _ (fun q _ =>
    Wedge.off_commute _ (outside hz _) (outside hy _) _)) ?_
  intro T
  exact (show Commute _ _ from ph_commute hz.symm _ _).mul_left (ph_commute hy.symm _ _)

theorem off_bond (hy : x ≠ y) (hz : x ≠ z) (r : ℝ) : Skip x (bond K r y z) :=
  (off_move hy hz r).add (off_move hz hy r)

theorem off_double (h : x ≠ y) (i j : Fin 4) : Commute (e y 3 0) (e x i j) := by
  let v := placeSpin x
  rw [← e_pair,Wedge.outside v ⟨(y,false),outside h _⟩,Wedge.outside v ⟨(y,true),outside h _⟩,
    ← map_mul,← mul_kronecker_mul,Wedge.string_sq,Commute,SemiconjBy,e,
    Wedge.embed,AlgHom.comp_apply]
  simp only [v,pad,AlgHom.ofLinearMap_apply,LinearMap.coe_mk,AddHom.coe_mk,
    ← map_mul,← mul_kronecker_mul,one_mul,mul_one]

theorem off_tau (h : x ≠ y) (p : Bool) : Skip x (τ y K p) := by
  have he : Skip x (τ y K false) := by
    rw [τ,tile_eq,loc_one]
    exact off_tensor (off_double h) (fun _ => Commute.one_left _)
  cases p
  · exact he
  rw [← show (τ y K false)ᵀ = τ y K true from tau_tr ..]
  exact he.tr

theorem off_pair (h : x ≠ y) (r : ℝ) : Skip x (pair K r y) := by
  have he : pair K r y = τ y K true *
      ((1 : Op (Spin I)) ⊗ₖ localPh y (bareShift K r)) := by
    rw [bare_eq,τ,tile_eq,tile_eq,loc_one,← mul_kronecker_mul,mul_one,one_mul]
  rw [he]; exact (off_tau h true).mul (off_ph h _)

end HHM.Atom
