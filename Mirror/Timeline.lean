module

public import Mirror.Pulse
public import Mirror.Pack

/-! Two positions of a finite ordered clock, and the heat word of
two distinct bins. Both uses of the clock start at zero. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Mirror Plaquette.Surface
open Plaquette.Local Plaquette.Lattice.Time
open scoped Matrix.Norms.Operator
namespace HHM.Word
variable {N : ℕ} {α : Type}

theorem left_out {l r : List α} {a : α} (h : (l ++ a::r).Nodup) :
    a ∉ l ∧ a ∉ r := by
  obtain ⟨_,hh,ht⟩ := List.nodup_append.mp h
  exact ⟨fun he => ht _ he _ (by simp) rfl,(List.nodup_cons.mp hh).1⟩

theorem slices (i j : Fin N) (h : i < j) :
    ∃ a b c, List.ofFn (id : Fin N → Fin N) = a ++ i :: (b ++ j :: c) ∧
      a.length = i.val ∧ b.length = j.val-i.val-1 ∧ c.length = N-j.val-1 ∧
      (i ∉ a ∧ j ∉ a) ∧ (i ∉ b ∧ j ∉ b) ∧ (i ∉ c ∧ j ∉ c) := by
  let L := List.ofFn (id : Fin N → Fin N)
  let l := L.drop (i.val+1)
  let k := j.val-i.val-1
  have ht : i.val < L.length := by simp [L]
  have hl : k < l.length := by
    simp only [l,k,List.length_drop,L,List.length_ofFn]
    omega
  have he : l[k] = j := by
    unfold l; rw [List.getElem_drop]
    have ha : i.val+1+k = j.val := by unfold k; omega
    simp [L,ha]
  have hh : L = L.take i.val ++ i :: (l.take k ++ j :: l.drop (k+1)) := by
    have hp := List.take_append_drop k l
    rw [List.drop_eq_getElem_cons hl,he] at hp
    rw [hp]
    conv_lhs => rw [← List.take_append_drop i.val L]
    rw [List.drop_eq_getElem_cons ht,show L[i.val] = i by simp [L]]
  refine ⟨_,_,_,hh,by simp [ht.le],by rw [List.length_take_of_le hl.le],?_,?_⟩
  · simp only [l,k,List.length_drop,L,List.length_ofFn]; omega
  have hn : L.Nodup := List.nodup_ofFn.mpr Function.injective_id
  rw [hh] at hn
  obtain ⟨hu,hr⟩ := left_out hn
  rw [List.mem_append,List.mem_cons] at hr
  have hj : ((L.take i.val ++ i :: l.take k) ++ j :: l.drop (k+1)).Nodup := by
    simpa only [List.append_assoc,List.cons_append] using hn
  obtain ⟨hx,hy⟩ := left_out hj
  rw [List.mem_append,List.mem_cons] at hx
  exact ⟨⟨hu,fun t => hx (.inl t)⟩,⟨fun t => hr (.inl t),fun t => hx (.inr (.inr t))⟩,
    ⟨fun t => hr (.inr (.inr t)),hy⟩⟩

variable {I T : Type} [Fintype I] [DecidableEq I] [Nonempty I]

def burst (H : Sq I) (δ l t r : ℝ) (A B : Sq I) :=
  heat H l * (pulse H δ A * (heat H t * (pulse H δ B * heat H r)))

theorem two_bins (F : T → Sq I) (H : Sq I) (δ : ℝ) (G : Duo I T)
    (z w : T) (u v y : List T) (q : Bool)
    (hu : ∀ t ∈ u, ∀ i, G i t = 0) (hv : ∀ t ∈ v, ∀ i, G i t = 0)
    (hy : ∀ t ∈ y, ∀ i, G i t = 0)
    (hz : G (!q) z = 0) (hw : G q w = 0) (fz : F z = (-δ) • H) (fw : F w = (-δ) • H) :
    jets F Bool.toNat G (u ++ z :: (v ++ w :: y)) univ =
      polarity q • (bareProduct F u * (pulse H δ (G q z) *
        (bareProduct F v * (pulse H δ (G (!q) w) * bareProduct F y)))) := by
  have hh : jets F Bool.toNat G (v ++ w :: y) univ = 0 := by
    refine missing _ _ _ _ (mem_univ q) ?_
    intro i hi
    simp only [List.mem_append,List.mem_cons] at hi
    rcases hi with hi|rfl|hi
    · exact hv _ hi _
    · exact hw
    exact hy _ hi _
  rw [jets_before _ _ _ _ _ hu,jets,fz,take_first H δ _ _ q hz hh,jets_before _ _ _ _ _ hv,
    jets_one _ _ _ _ _ hy,fw,block_single,Matrix.mul_smul]

omit [Nonempty I] in
theorem merge_ends (H X Y : Sq I) (l m r : ℝ) :
    (heat H l * (X * (heat H m * (Y * heat H r)))).trace =
      (heat H (r+l) * X * heat H m * Y).trace := by
  rw [heat_add]
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_comm _ (heat H r)]
  simp only [← Matrix.mul_assoc]


end HHM.Word
