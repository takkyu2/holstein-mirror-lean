module

public import Plaquette.ScanPair

/-! Factorization of a tagged product at a cut in time. Each side
can occupy an arbitrary number of elementary intervals. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Mirror Plaquette.Surface
open NormedSpace Filter Topology
open scoped Matrix.Norms.Operator
namespace HHM.Word
variable {I J T : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] (H : T → Sq I) (o : J → ℕ) (F : J → T → Sq I)

theorem missing (l : List T) {j : J} {s : Fock J} (hj : j ∈ s)
    (h : ∀ u ∈ l, F j u = 0) : jets H o F l s = 0 := by
  let a (k : J) : ℝ := if k = j then 0 else 1
  let idm := AlgHom.id ℝ (Sq I)
  have hu (v : List T) (hv : ∀ u ∈ v, F j u = 0) :
      route idm a (jets H o F v) = jets H o F v := by
    induction v with
    | nil =>
      funext t
      by_cases ht : t = ∅
      · simp [jets,origin,route_eq,ht,idm]
      simp [jets,origin,route_eq,ht,idm]
    | cons u v ih =>
      have hf (k : J) : F k u = a k • idm (F k u) := by
        by_cases he : k = j
        · subst k; simp [hv u (by simp)]
        simp [a,he,idm]
      rw [jets,exp_range _ _ _ (LinearMap.continuous_of_finiteDimensional _)
        (route_drive idm a o (show H u = idm (H u) from rfl) hf),
        ih (fun w hw => hv w (List.mem_cons_of_mem _ hw))]
  have hs := congrFun (hu l h) s
  rw [route_eq,prod_eq_zero hj (show a j = 0 by simp [a]),zero_smul] at hs
  exact hs.symm

variable {o : J → ℕ} {e : Bool ↪ J} {r : Fock J}

theorem project (hf : Fits o e r) (G : Duo I T) (u v : List T)
    (ha : ∀ i t, t ∈ u → F (e i) t = G i t)
    (hb : ∀ j ∈ r, ∀ t ∈ u, F j t = 0)
    (hc : ∀ i, ∀ t ∈ v, F (e i) t = 0) :
    cutout I (prefixTags e r) (jets H o F (u++v)) =
      rightEnd (jets H o F v r) (jets H Bool.toNat G u) := by
  induction u with
  | nil =>
    funext s
    rw [List.nil_append,cutout_apply,show jets H Bool.toNat G [] = origin I Bool from rfl,rightEnd_apply,origin]
    split
    · next hs => subst s; simp [prefixTags]
    · next hs =>
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hs
      rw [zero_mul]
      exact missing H o F v (mem_union_left _ (Finset.mem_map.mpr ⟨i,hi,rfl⟩)) (hc i)
  | cons t u ih =>
    rw [List.cons_append,jets,jets,hf.evolve _ _ (fun i => G i t) _
      (fun i => ha i _ (by simp)) (fun j hj => hb j hj _ (by simp)),
      ih (fun i x hx => ha i x (List.mem_cons_of_mem _ hx))
        (fun j hj x hx => hb j hj x (List.mem_cons_of_mem _ hx)),rightEnd_flow]

theorem two_rows (X Y : Duo I T) (z w : List T) (v y : List T)
    (hv : ∀ t ∈ v, ∀ i, four X Y i t = 0) (hy : ∀ t ∈ y, ∀ i, four X Y i t = 0)
    (b : Bool)
    (hc : ∀ i, ∀ t ∈ w, (if b then Y else X) i t = 0)
    (hd : ∀ i, ∀ t ∈ z, (if !b then Y else X) i t = 0) :
    jets H Fin.val (four X Y) (z ++ (v ++ (w ++ y))) univ =
      jets H Bool.toNat (if b then Y else X) z univ *
        (bareProduct H v * (jets H Bool.toNat (if !b then Y else X) w univ * bareProduct H y)) := by
  have ht : ∀ i ∈ zone (!b), ∀ t ∈ z, four X Y i t = 0 := by
    intro i hi; obtain ⟨j,rfl⟩ := slot_for _ _ hi; rw [four_at]; exact hd j
  have hs (i : Bool) (t : T) (h : t ∈ v ++ (w ++ y)) : four X Y (slotOf b i) t = 0 := by
    simp only [List.mem_append] at h
    rcases h with h|h|h
    · exact hv t h _
    · rw [four_at]; exact hc i t h
    exact hy t h _
  have he := congrFun (project H (four X Y) (fits_with b) (if b then Y else X)
    z (v ++ (w ++ y)) (fun i _ _ => by rw [four_at]) ht hs) univ
  have hh := congrFun (project H (four X Y) (fits_empty (!b)) (if !b then Y else X)
    w y (fun i _ _ => by rw [four_at]) (by simp) (fun _ _ ht => hy _ ht _)) univ
  rw [cutout_apply,slots_single,rightEnd_apply,jets_none] at hh
  rw [cutout_apply,slots_all,rightEnd_apply,jets_before _ _ _ v _ hv,hh] at he
  exact he

end HHM.Word
