module

public import Mirror.Single
public import Mirror.Disconnect
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Remove a single occupation at unchanged oscillator level in an arbitrary state. Errors are local and counted in terms of the absolute hopping sum. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open scoped Kronecker
namespace HHM.Strand
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Atom
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}
variable {E : Type} [Fintype E] (G : System I E K) {t T ε δ : ℝ}

def Budget (t T : ℝ) :=
  ∀ i, ∑ e ∈ G.starAt i, |t * G.weight e| ≤ T

theorem edge_price (t : ℝ) (e : E) :
    ‖t • G.T e‖ ≤ 4 * |t * G.weight e| := by
  rw [System.T,Net.T,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg,
    abs_mul,mul_left_comm (4 : ℝ),mul_comm (4 : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (bond_short ..) (abs_nonneg _)) (abs_nonneg _)

theorem incident_price (h : Budget G t T) (i : I) :
    ‖G.incident t i‖ ≤ 4*T := by
  rw [System.incident,Finset.smul_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun e _ => edge_price G t e).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h i) (by norm_num)

def emptying (K : ℕ) (x : Spin I) := tile x.1 0 (pick x.2) (1 : Sq (Ph K))

theorem mask_gram (K : ℕ) (x : Spin I) :
    (emptying K x)ᵀ * emptying K x = mark K x := by
  rcases x with ⟨i,b⟩
  simp [emptying,tile_tr,tile_mul,mark_tile]

theorem mark_far {i j : I} (h : i ≠ j) (b : Bool) :
    Skip i (mark K (j,b)) := by
  have he : mark K (j,b) = (number (j,b) - number (j,b) * number (j,!b)) ⊗ₖ
      (1 : Sq (Baths I K)) := by
    rw [mark_tile,tile_eq,loc_one]
    cases b <;> norm_num [pick,n_up,n_dn,Matrix.add_mul,Matrix.mul_add,e_mul]
  rw [he]
  apply off_tensor _ (fun _ => Commute.one_left _)
  intro a c
  have hn (q : Bool) : Commute (number (j,q)) (e i a c) := Wedge.off_number _ (outside h q) _
  exact (hn b).sub_left ((hn b).mul_left (hn (!b)))

theorem tile_osc (i : I) (a b : Fin 4) :
    Commute (oscillator K i) (tile i a b 1) := by
  simp only [Commute,SemiconjBy,oscillator,tile_eq,loc_one,← mul_kronecker_mul,
    one_mul,mul_one]

theorem mark_cut (t : ℝ) (x : Spin I) :
    Commute (mark K x) (G.cut t x.1) := by
  rcases x with ⟨i,b⟩
  change Commute (mark K (i,b)) (G.cut t i)
  rw [G.cut_eq]
  apply Commute.add_right (mark_pass (G.cut_skip t i) b).symm
  rw [mark_tile,siteHam]
  apply Commute.add_right ((tile_osc ..).symm.smul_right _)
  cases b <;> norm_num [Commute,SemiconjBy,odd_eq,pick,Matrix.add_mul,Matrix.mul_add,tile_mul]

theorem reset_eq (t : ℝ) (x : Spin I) :
    G.cut t x.1 * emptying K x =
      emptying K x * G.cut t x.1 - (1/2:ℝ) • emptying K x := by
  have hr : Commute (G.rest t x.1) (emptying K x) := G.cut_skip t x.1 _ _ _
  rw [G.cut_eq,Matrix.add_mul,Matrix.mul_add,hr.eq]
  rcases x with ⟨i,b⟩
  cases b <;> norm_num [siteHam,emptying,pick,odd_eq,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,(tile_osc ..).eq,tile_mul] <;> abel

theorem reset_value (h : Budget G t T) (x : Spin I) (v : States I K → ℝ)
    (hv : mark K x *ᵥ v = v) :
    let u := emptying K x *ᵥ v
    u ⬝ᵥ u = v ⬝ᵥ v ∧
    u ⬝ᵥ (G.ham t *ᵥ u) + (1/2 - 8*T) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (G.ham t *ᵥ v) := by
  let u := emptying K x *ᵥ v
  have he : u ⬝ᵥ u = v ⬝ᵥ v := by
    rw [show u = _ from rfl,← gram_quad,mask_gram,hv]
  have ha : u ⬝ᵥ (G.cut t x.1 *ᵥ u) = v ⬝ᵥ (G.cut t x.1 *ᵥ v) - 1/2 * (v ⬝ᵥ v) := by
    unfold u
    rw [mulVec_mulVec,reset_eq,sub_mulVec,smul_mulVec,← mulVec_mulVec,
      dotProduct_sub,dotProduct_smul,smul_eq_mul,he,dotProduct_mulVec,← mulVec_transpose,
      mulVec_mulVec,mask_gram,hv]
  have hb (z : States I K → ℝ) : |z ⬝ᵥ (G.incident t x.1 *ᵥ z)| ≤ 4*T*(z ⬝ᵥ z) :=
    (abs_form _ _).trans (mul_le_mul_of_nonneg_right (incident_price G h _) (quad_self z))
  have hc := (abs_le.mp (hb u)).2
  rw [he] at hc
  rw [System.cut,sub_mulVec,sub_mulVec,dotProduct_sub,dotProduct_sub] at ha
  refine ⟨he,?_⟩
  change u ⬝ᵥ _ + _ ≤ _
  linarith only [hc,ha,(abs_le.mp (hb v)).1]


def Lower {B : Type} [Fintype B] (H : Sq B) (e : ℝ) :=
  ∀ v : B → ℝ, e * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v)

theorem occupancy_cost (h : Budget G t T) (he : Lower (G.ham t) ε)
    (s : Finset (Spin I)) (v : States I K → ℝ) (hv : ∀ x ∈ s, mark K x *ᵥ v = v) :
    (ε + (1/2-8*T)*s.card) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (G.ham t *ᵥ v) := by
  induction s using Finset.induction_on generalizing v with
  | empty => simpa using he v
  | @insert x s hx ih =>
    have hm := hv x (mem_insert_self ..)
    have hp (z : Spin I) (hz : z ∈ s) := hv z (mem_insert_of_mem hz)
    by_cases hf : Fresh s x.1
    · have hu (z : Spin I) (hz : z ∈ s) :
          mark K z *ᵥ (emptying K x *ᵥ v) = emptying K x *ᵥ v := by
        obtain ⟨i,b⟩ := z
        have hi : x.1 ≠ i := fun h' => hf b (h' ▸ hz)
        have hh : Commute (mark K (i,b)) (emptying K x) := mark_far hi _ _ _ _
        rw [mulVec_mulVec,hh.eq,← mulVec_mulVec,hp _ hz]
      have hi := ih _ hu
      obtain ⟨hn,hv'⟩ := reset_value G h x v hm
      rw [hn] at hi
      rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
      linarith only [hi,hv']
    have hh (r : Finset (Spin I)) (hr : ∀ z ∈ r, mark K z *ᵥ v = v) : mask K r *ᵥ v = v := by
      induction r using Finset.induction_on with
      | empty => rw [mask_empty,one_mulVec]
      | @insert y l _ ih' =>
        rw [mask_insert,← mulVec_mulVec,ih' (fun z hz => hr z (mem_insert_of_mem hz)),
          hr y (mem_insert_self ..)]
    have hm' := hh _ hv
    rw [mask_dead hx hf,zero_mulVec] at hm'
    rw [← hm']; simp

end HHM.Strand
