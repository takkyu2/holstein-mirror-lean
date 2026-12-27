module

public import Plaquette.Infrared
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The finite maximum argument restricted to transverse profiles.
Only the arithmetic mean is needed at every reflection. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Crystal
namespace HHM.Transverse
set_option synthInstance.maxSize 8192

variable {n d : ℕ}
def Flat (i : Fin n) (f : Grid n d → ℝ) := ∀ x, f (step i x) = f x

theorem copy_value (a : Fin n) (b : Cycle d) (f : Grid n d → ℝ)
    (z s : Bool) (v : Half a d) :
    duplicate a b f s (cells a b z v) = f (cells a b s v) := by
  cases z
  · exact congrFun (graft_left a b _ _) v
  · exact congrFun (graft_right a b _ _) v

theorem copy_flat {i a : Fin n} (b : Cycle d) {f : Grid n d → ℝ}
    (hi : i ≠ a) (h : Flat i f) (s : Bool) : Flat i (duplicate a b f s) := by
  let k : Trans a := ⟨i,hi⟩
  have ha (z : Bool) (j : Fin (d+1)) (y : Slice a d) :
      step i (cells a b z (j,y)) = cells a b z (j,step k y) := across a _ y k
  have hb (z : Bool) (j : Fin (d+1)) (y : Slice a d) :
      duplicate a b f s (step i (cells a b z (j,y))) = duplicate a b f s (cells a b z (j,y)) := by
    rw [ha,copy_value,copy_value,← ha,h]
  intro x
  obtain ⟨⟨z,y⟩,rfl⟩ := (flat a d).symm.surjective x
  obtain ⟨j,rfl⟩ := (cycleEq b).surjective z
  cases j with
  | inl j => exact hb false j y
  | inr j => exact hb true j y

theorem maximum (i : Fin n) (F : (Grid n d → ℝ) → ℝ)
    (hc : ∀ v, F (fun _ => v) ≤ 0)
    (hf : ∀ f a b, Flat i f → i ≠ a → F f ≤ (F (duplicate a b f false) + F (duplicate a b f true))/2)
    (u : Grid n d → ℝ) (hu' : Flat i u) : F u ≤ 0 := by
  classical
  let s := (Fintype.piFinset (fun _ : Grid n d => univ.image u)).filter (Flat i)
  have hu : u ∈ s := mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
    (fun x => mem_image_of_mem _ (mem_univ x)),hu'⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image s F ⟨u,hu⟩
  let t := s.filter fun w => F w = F v
  obtain ⟨f,hf',hmin⟩ := exists_min_image t (fun f => dir f f)
    ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
  obtain ⟨hfs,hfv⟩ := mem_filter.mp hf'
  obtain ⟨hsmall,hflat⟩ := mem_filter.mp hfs
  have hfix (a : Fin n) (x : Grid n d) : f (step a x) = f x := by
    by_cases he : i = a
    · subst a; exact hflat x
    by_contra h
    obtain ⟨b,hb⟩ := locate_jump h
    have hd (r : Bool) : duplicate a b f r ∈ s := by
      refine mem_filter.mpr ⟨?_, copy_flat b he hflat r⟩
      refine Fintype.mem_piFinset.mpr fun y => ?_
      obtain ⟨z,hz⟩ := duplicate_value a b f r y
      rw [hz]
      exact Fintype.mem_piFinset.mp hsmall z
    have hm (r : Bool) : dir f f ≤ dir (duplicate a b f r) (duplicate a b f r) := by
      refine hmin _ (mem_filter.mpr ⟨hd r,?_⟩)
      have h1 := hmax _ (hd true)
      have h2 := hmax _ (hd false)
      have h3 := hf f a b hflat he
      cases r <;> linarith only [h1,h2,h3,hfv]
    linarith only [hb,hm true,hm false,dir_average a b f]
  have he : f = fun _ => f 0 := funext fun x => fixed_dirs f hfix x 0
  exact (hmax u hu).trans (hfv.symm.le.trans (by rw [he]; exact hc _))

end HHM.Transverse
