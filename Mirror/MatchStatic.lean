module

public import Mirror.Specification
public import Mirror.H3
public import Mirror.MatchTime
public import Mirror.MatchTrace
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Every simultaneous local limit has the stated static kernel and the bare pair limit. No convergence rate is imposed on either filter coordinate. -/
@[expose] public section
noncomputable section
open Matrix Finset Filter Topology
open scoped Kronecker
open scoped Matrix.Norms.L2Operator

namespace Mirror
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r t γ ξ β : ℝ}

variable {ι : Type} {f : Filter ι} {D : ι → ℕ} {b : ι → ℝ}
    {q : HHM.Ground.Params n m} {R : HHM.RT.Record n}

theorem initial : Joint atTop (fun i : ℕ => 2*(i+1)) (fun i => (i:ℝ)+1) := by
  refine ⟨inferInstance,?_,?_,Eventually.of_forall fun i => even_two_mul _⟩
  · exact tendsto_atTop_mono (fun _ => by dsimp only [id]; omega) tendsto_id
  exact tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop

theorem pair_iff (h : HHM.Ground.Joint f D b) (a v : Fin m) (u : Point n → ℝ) :
    PairLimit q.ω q.r q.t q.γ q.ξ f D b a v u ↔ HHM.Ground.Converges q f D b a v u := by
  refine forall_congr' fun z => forall_congr' fun _ => ?_
  apply tendsto_congr'
  filter_upwards [h.slice q] with i hi
  exact corr_eq hi.1 q.positive q.r q.t hi.2 a v z

theorem samples_iff (T : Fin n → ℝ) (L : Space n) :
    Samples m q.ω q.r q.t q.γ q.ξ f D b T L ↔ HHM.RT.Samples q f D b ⟨T,L⟩ := by
  simp only [Samples,stress_id,time_limit_id]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.stress,h.time⟩⟩

theorem static_law (h : HHM.Ground.Joint f D b) (hr : HHM.RT.Samples q f D b R) :
    StaticLaw R.T R.L (10^(-8:ℤ)*(m*J q.ω q.r q.t)) := by
  intro i j hn
  obtain ⟨F,C,hd⟩ := hr.lift h
  obtain ⟨ht,hp,hb,hc⟩ := hr.H3 h i j hn
  rw [J,transfer_id]
  have he (p η : ℝ) (ha : 0 < η) : kernel R.T R.L i j p η = R.kernel i j p η :=
    (hd.H33 i j p ha).symm
  have hs : static R.T R.L i j = R.steady i j := by
    funext p
    unfold static HHM.RT.Record.steady
    exact congrArg sInf (Set.image_congr fun η hη => he p η hη)
  rw [hs]
  refine ⟨hd.absolute_space i j,?_,?_,hp,hb⟩
  · intro p η ha
    dsimp only
    rw [he _ _ ha,he _ _ ha]
    exact ⟨(hd.absolute i j p ha).1,(hd.absolute i j p ha).2,hc p η ha⟩
  intro p
  exact (ht p).congr' (eventually_mem_nhdsWithin.mono fun η ha => (he p η ha).symm)

theorem cold (q : HHM.Ground.Params n m) : Cold n m q.ω q.r q.t q.γ q.ξ := by
  intro X f D b hf
  have h : HHM.Ground.Joint f D b := ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2⟩
  refine ⟨?_,?_,?_⟩
  · obtain ⟨g,hg,h',C,R,hC,hR⟩ := HHM.RT.joint_samples h q
    refine ⟨g,hg,⟨h'.proper,h'.large,h'.cold,h'.even⟩,
      fun a v z => 2*HHM.Atom.franck q.r^2*C a v z,R.T,R.L,?_,(samples_iff ..).mpr hR⟩
    intro a v
    exact (pair_iff (q:=q) h' ..).mpr fun _ hz => h'.physical_limit hC a v hz
  · intro a v u hu
    obtain ⟨c,hc,hc'⟩ := h.order ((pair_iff (q:=q) h a v u).mp hu)
    refine ⟨c,?_,hc'⟩
    rw [HHM.Atom.franck,sq (Real.exp _),← Real.exp_add,show -2*q.r^2 + -2*q.r^2 = -4*q.r^2 by ring] at hc
    exact hc
  intro T L hs
  exact static_law h ((samples_iff (q:=q) T L).mp hs)

end Mirror
