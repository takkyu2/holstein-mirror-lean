module

public import Mirror.Consistent
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite sections approximate every kernel. Strong convergence for
bounded observables on the ambient space, including moving inputs. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
namespace HHM.Full

namespace Tower
variable {M : ℕ → Type} {Ω : Type} (T : Tower M Ω)
variable [DecidableEq Ω] [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
    {A B : ∀ k, Sq (M k)} {k l n : ℕ} {C : ℝ}


def sectionSet (k : ℕ) := univ.map ((T.loc k).prodMap (T.loc k))

omit [DecidableEq Ω] [∀ k, DecidableEq (M k)] in
theorem exhaust : Tendsto T.sectionSet atTop atTop := by
  refine tendsto_atTop.mpr fun b => (Finset.eventually_all b).mpr ?_
  rintro ⟨x,y⟩ _
  obtain ⟨i,a,rfl⟩ := T.cover x
  obtain ⟨j,b,rfl⟩ := T.cover y
  filter_upwards [eventually_ge_atTop i,eventually_ge_atTop j] with l hi hj
  exact mem_map.mpr ⟨(T.more hi a,T.more hj b),mem_univ _,
    Prod.ext (T.agree hi a) (T.agree hj b)⟩

omit [∀ k, DecidableEq (M k)] in
theorem truncate (u : HS Ω) :
    Tendsto (fun k => put (T.loc k) (clip (T.loc k) u)) atTop (𝓝 u) := by
  have hi := (lp.hasSum_single (p:=2) (by simp) u).comp T.exhaust
  simp only [Function.comp_def,sectionSet,sum_map,Fintype.sum_prod_type] at hi
  exact hi

theorem action (ha : T.MatrixField A) (hb : ∀ k, ‖A k‖ ≤ C) (u : HS Ω) :
    ∃ v, Tendsto (fun k => actHS (T.loc k) (A k) u) atTop (𝓝 v) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hlim := ((T.truncate u).dist (tendsto_const_nhds (x:=u))).const_mul C
  rw [dist_self,mul_zero] at hlim
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds (by linarith : 0 < ε/3))).exists
  let w := put (T.loc n) (clip (T.loc n) u)
  have hn' : ∀ k, dist (actHS (T.loc k) (A k) w) (actHS (T.loc k) (A k) u) < ε/3 :=
    fun k => (act_dist _ (hb k) w u).trans_lt hn
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (T.fixed ha hb (clip (T.loc n) u))
    (ε/3) (by linarith)
  refine ⟨N,fun i hi j hj => ?_⟩
  have he := dist_triangle4 (actHS (T.loc i) (A i) u) (actHS (T.loc i) (A i) w)
    (actHS (T.loc j) (A j) w) (actHS (T.loc j) (A j) u)
  rw [dist_comm _ (actHS (T.loc i) (A i) w)] at he
  exact lt_of_le_of_lt he (by linarith only [hn' i,hn' j,hN i hi j hj])

theorem action_limit (hb : ∀ k, ‖A k‖ ≤ C) {u v : HS Ω}
    (hv : Tendsto (fun k => actHS (T.loc k) (A k) u) atTop (𝓝 v))
    (hu : Tendsto (T.vector B) atTop (𝓝 u)) :
    Tendsto (T.vector (fun k => A k * B k)) atTop (𝓝 v) := by
  rw [tendsto_iff_dist_tendsto_zero] at hv ⊢
  have he := (hu.dist (tendsto_const_nhds (x:=u))).const_mul C
  rw [dist_self,mul_zero] at he
  have he' := he.add hv
  rw [add_zero] at he'
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) he'
  refine (dist_triangle _ (actHS (T.loc k) (A k) u) v).trans (add_le_add_left ?_ _)
  have hi := act_dist (T.loc k) (hb k) (T.vector B k) u
  simpa only [actHS,vector,cut_put] using hi

end Tower
end HHM.Full
