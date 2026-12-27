module

public import Mirror.Transition
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Compression of the quadratic term for an arbitrary electronic transition. On a repeated bond the two mixed resolvent products cancel. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
namespace HHM.System
open Atom
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {K : ℕ} (G : System I E K)

namespace Transition
variable {G} {s : Finset I} {B : Sq (States I K)} (b : G.Transition s B)
include b

omit b in
theorem clip {P A T D S : Sq (States I K)}
    (hp : Pᵀ = P) (ht : Tᵀ = T) (hd : Dᵀ = D) (hs : Sᵀ = -S)
    (he : S*P = D*T*P) (ha : Commute P A) (hb : Commute D A) :
    P * lie T (lie S A) * P = lie (P*T*(D*T*P)) A := by
  have hh := congrArg Matrix.transpose he
  rw [transpose_mul,transpose_mul,transpose_mul,hp,hs,hd,ht,mul_neg,neg_eq_iff_eq_neg] at hh
  have hr : lie S A * P = D*T*P*A - A*(D*T*P) := by
    rw [lie,sub_mul,Matrix.mul_assoc,ha.symm.eq,← Matrix.mul_assoc,he,Matrix.mul_assoc A S,he]
  have hl : P * lie S A = -(P*(T*D))*A - A*(-(P*(T*D))) := by
    rw [lie,mul_sub,← Matrix.mul_assoc,hh,← Matrix.mul_assoc P A,ha.eq,Matrix.mul_assoc A P,hh]
  rw [lie,mul_sub,sub_mul,← Matrix.mul_assoc P T,Matrix.mul_assoc (P*T),hr,
    ← Matrix.mul_assoc P (lie S A),hl,lie]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc D A,hb.eq,Matrix.mul_assoc A D]
  abel

theorem repeat_link (e : E) :
    G.P e * (Bᵀ * lie (G.T e) (lie (G.S e) B)) * G.P e =
      Bᵀ * lie (G.W e) B := by
  rw [← Matrix.mul_assoc,(b.pair_tr e).eq,Matrix.mul_assoc Bᵀ,Matrix.mul_assoc Bᵀ,
    clip (G.P_proj e).symm.eq (G.T_sym e).eq (res_tr ..) (G.S_skew e) (G.SP e)
      (b.pair e) (b.den e)]
  rfl

theorem distinct_links {e f : E} (hf : f ≠ e) :
    ∃ i, Atom.P i K * (Bᵀ * lie (G.T f) (lie (G.S e) B)) * Atom.P i K = 0 := by
  obtain ⟨i,hi,hi'⟩ := G.lone hf
  have h0 : Atom.P i K * G.T f * Atom.P i K = 0 := by
    rcases (G.at_end f i).mp hi with rfl|rfl
    · exact G.clear_left _
    exact G.clear_right _
  have he := (G.on_S e i hi').vacuum.symm
  have hh : Commute (Atom.P i K) (lie (G.S e) B) :=
    (he.mul_right (b.vacuum i)).sub_right ((b.vacuum i).mul_right he)
  refine ⟨i,?_⟩
  rw [← Matrix.mul_assoc,(b.trP i).eq,Matrix.mul_assoc Bᵀ,Matrix.mul_assoc Bᵀ,
    lie_clip' hh,h0,zero_lie,mul_zero]

theorem no_first (e : E) :
    (1-G.P e) * (Bᵀ * lie (G.R e) B) * (1-G.P e) = Bᵀ * lie (G.R e) B := by
  rw [← Matrix.mul_assoc,((Commute.one_left _).sub_left (b.pair_tr e)).eq,
    Matrix.mul_assoc Bᵀ,Matrix.mul_assoc Bᵀ,
    lie_clip' ((Commute.one_left _).sub_left (b.pair e)),G.RQ]

theorem no_first_mixed (e : E) :
    G.P e * ((G.jerk B)ᵀ * lie (G.R e) B) * G.P e = 0 := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc,lie,Matrix.sub_mul,Matrix.mul_assoc,
    (b.pair e).symm.eq,← Matrix.mul_assoc (G.R e) (G.P e),G.RP,Matrix.mul_assoc B (G.R e),G.RP]
  simp

theorem local_remainder :
    lie G.remainder B = ∑ e ∈ G.touch s, lie (G.R e) B := by
  rw [remainder,lie_first]
  apply Eq.symm
  apply sum_subset (subset_univ _)
  intro e _ h
  obtain ⟨ht,hp,_⟩ := b.here.block h
  exact lie_eq_zero (ht.sub_left ((ht.mul_left hp).add_left (hp.mul_left ht)))

theorem local_ideal (c δ : ℝ) {e : E} (he : e ∉ G.touch s) :
    lie (G.ideal c δ e) B = 0 := by
  rw [Net.in_touch,not_or] at he
  have hl := b.here _ he.1
  have hr := b.here _ he.2
  exact lie_eq_zero ((((hl.Z.symm.mul_left hr.Z.symm).sub_left (Commute.one_left _)).smul_left _
    |>.sub_left (((hl.X.symm.mul_left hr.X.symm).sub_left
      (hl.Y.symm.mul_left hr.Y.symm)).smul_left _)).smul_left _)

theorem correction_sum :
    lie G.hopping (G.jerk B) =
      ∑ e ∈ G.touch s, ∑ f ∈ G.touch (G.ends e ∪ s), lie (G.T f) (lie (G.S e) B) := by
  rw [jerk,b.here.local_sum,lie_last]
  refine sum_congr rfl fun e _ => ?_
  rw [hopping,lie_first]
  exact (sum_subset (subset_univ _) fun _ _ hf =>
    lie_eq_zero ((((G.on_S e).bracket b.here).block hf).1)).symm

end Transition
end HHM.System
