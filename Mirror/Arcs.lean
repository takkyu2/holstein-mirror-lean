module

public import Mirror.Geometry
public import Mirror.Model

/-! Index each undirected hopping term exactly once. A bond and its
reverse can coincide for period two, excluded here by d > 0. -/
@[expose] public section
noncomputable section
open Finset Plaquette.Crystal
namespace HHM

abbrev Triangle (m : ℕ) := {ab : Fin m × Fin m // ab.1 < ab.2}
abbrev Arc (n d m : ℕ) := (Grid n d × Triangle m) ⊕ (Fin n × Grid n d × Fin m × Fin m)

namespace Arc
variable {n d m : ℕ}

def src : Arc n d m → Site n d m
  | .inl (x,p) => (x,p.1.1)
  | .inr (_,x,a,_) => (x,a)
def dst : Arc n d m → Site n d m
  | .inl (x,p) => (x,p.1.2)
  | .inr (i,x,_,b) => (step i x,b)
def dir : Arc n d m → Option (Fin n)
  | .inl _ => none
  | .inr (i,_) => some i

theorem diff (e : Arc n d m) : src e ≠ dst e := by
  rcases e with ⟨x,p⟩|⟨i,x,a,b⟩
  · exact fun h => p.2.ne (congrArg Prod.snd h)
  exact fun h => step_ne i x (congrArg Prod.fst h.symm)

theorem distinguish {x : Grid n d} {i j : Fin n} (h : step i x = step j x) : i = j := by
  by_contra hne
  have he := congrFun h i
  rw [step,step,ite_eq_left rfl,ite_eq_right hne] at he
  exact next_ne _ he

theorem step_inj (i : Fin n) : Function.Injective (step (d:=d) i) := by
  intro x y h
  funext j
  have he := congrFun h j
  by_cases h : j = i <;> simpa [step,h] using he

theorem twice (hd : 0 < d) (x : Grid n d) (i j : Fin n) : step j (step i x) ≠ x := by
  intro he
  have ha := congrFun he i
  by_cases h : i = j
  · subst j
    simp only [step,ite_true] at ha
    have h2 : ((2:ℕ) : Cycle d) = 0 := by
      apply add_left_cancel (a:=x i)
      simpa [← add_assoc,show (2:Cycle d)=1+1 by norm_num] using ha
    have hh := congrArg ZMod.val h2
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),ZMod.val_zero] at hh
    contradiction
  simp only [step,ite_eq_right h,ite_true] at ha
  exact next_ne _ ha

theorem by_start {e f : Arc n d m} (h : src e = src f)
    (g : dir e = dir f) (k : (dst e).2 = (dst f).2) : e = f := by
  rcases e with ⟨x,⟨⟨a,b⟩,hab⟩⟩|⟨i,x,a,b⟩ <;>
    rcases f with ⟨y,⟨⟨c,d'⟩,hcd⟩⟩|⟨j,y,c,d'⟩ <;> simp_all [src,dst,dir]

theorem by_end {e f : Arc n d m} (h : dst e = dst f)
    (g : dir e = dir f) (k : (src e).2 = (src f).2) : e = f := by
  rcases e with ⟨x,⟨⟨a,b⟩,hab⟩⟩|⟨i,x,a,b⟩ <;>
    rcases f with ⟨y,⟨⟨c,d'⟩,hcd⟩⟩|⟨j,y,c,d'⟩ <;> simp_all [src,dst,dir,(step_inj _).eq_iff]

theorem unique {e f : Arc n d m} (h : src e = src f) (k : dst e = dst f) : e = f := by
  refine by_start h ?_ (congrArg Prod.snd k)
  have hs := congrArg Prod.fst h
  have ht := congrArg Prod.fst k
  rcases e with ⟨x,p⟩|⟨i,x,a,b⟩ <;> rcases f with ⟨y,u⟩|⟨j,y,c,g⟩ <;>
    simp only [src,dst] at hs ht <;> subst y
  · rfl
  · exact (step_ne j x ht.symm).elim
  · exact (step_ne i x ht).elim
  exact congrArg some (distinguish ht)

theorem oriented (hd : 0 < d) {e f : Arc n d m} (h : src e = dst f) (k : dst e = src f) :
    False := by
  have hs := congrArg Prod.fst h
  have ht := congrArg Prod.fst k
  rcases e with ⟨x,p⟩|⟨i,x,a,b⟩ <;> rcases f with ⟨y,u⟩|⟨j,y,c,g⟩ <;>
    simp only [src,dst] at hs ht
  · have ha : p.val.1 = u.val.2 := congrArg Prod.snd h
    have hb : p.val.2 = u.val.1 := congrArg Prod.snd k
    exact p.2.not_ge (by rw [ha,hb]; exact u.2.le)
  · exact step_ne j y (hs.symm.trans ht)
  · exact step_ne i x (ht.trans hs.symm)
  subst y
  exact twice hd _ _ _ hs.symm

theorem simple (hd : 0 < d) {e f : Arc n d m}
    (h : ({src e,dst e} : Finset _) = {src f,dst f}) : e = f := by
  have ha : src e ∈ ({src f,dst f} : Finset _) := h ▸ mem_insert_self ..
  have hb : dst e ∈ ({src f,dst f} : Finset _) := h ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact (diff _ (ha.trans hb.symm)).elim
  · exact unique ha hb
  · exact (oriented hd ha hb).elim
  exact (diff _ (ha.trans hb.symm)).elim

end Arc
end HHM
