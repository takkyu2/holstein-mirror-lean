module

public import Mirror.Change
import Mathlib.Tactic.Linarith

/-! Translation by one cell with particle-hole reversal. The sign
calculus extends the lattice glide symmetry to the full finite sections. -/
@[expose] public section
noncomputable section
open Finset Matrix Plaquette Plaquette.Tensor Plaquette.Crystal Plaquette.Mirror

namespace Plaquette.Crystal
variable {n d : ℕ}
def previous (a : Fin n) (x : Grid n d) (j : Fin n) := if j = a then x j - 1 else x j
theorem previous_step (a : Fin n) (x : Grid n d) : previous a (step a x) = x := by
  funext j; by_cases h : j = a <;> simp [step,previous,h]

theorem step_previous (a : Fin n) (x : Grid n d) : step a (previous a x) = x := by
  funext j; by_cases h : j = a <;> simp [step,previous,h]

def advance (a : Fin n) (d : ℕ) : Grid n d ≃ Grid n d :=
  ⟨step a,previous a,previous_step a,step_previous a⟩

variable (a : Fin n)

theorem sym_tone (x : Grid n d) : paint (step a x) = -paint x :=
  symbol_toggle _ a (fun j hj => by rw [step,ite_eq_right hj])
    (by rw [step,ite_eq_left rfl,tone_next]) a.isLt

theorem anti_sign (i : Fin n) (x : Grid n d) :
    -(symbol (a.val+1) (step i x) * symbol (a.val+1) x) * direction i x =
      direction i (step a x) := by
  rw [transverse]
  by_cases h : a.val < i.val
  · rw [symbol_independent _ i (fun j hj => by rw [step,ite_eq_right hj]) h,
      symbol_sq,neg_mul,one_mul,ite_eq_left h]
  · rw [symbol_toggle _ i (fun j hj => by rw [step,ite_eq_right hj])
      (by rw [step,ite_eq_left rfl,tone_next]) (by omega),neg_mul (symbol _ _),symbol_sq,neg_neg,one_mul,
      ite_eq_right h]

theorem step_switch (i : Fin n) (x : Grid n d) :
    step a (step i x) = step i (step a x) := by
  funext j
  simp only [step]
  split_ifs <;> rfl

end Plaquette.Crystal

namespace HHM
set_option synthInstance.maxSize 8192
variable {n d m K : ℕ}

def modulate (a : Fin n) (d m : ℕ) : Signs (Site n d m) :=
  ⟨fun p => symbol (a.val+1) p.1,fun _ => symbol_sq _ _⟩

def moved (a : Fin n) (d m : ℕ) : Site n d m ≃ Site n d m :=
  (advance a d).prodCongr (.refl _)

def glide (a : Fin n) (d m K : ℕ) :=
  invert (moved a d m) (modulate a d m) K

variable (a : Fin n) (m K : ℕ) (ω r t γ ξ : ℝ)

theorem moved_at (x : Grid n d) (v : Fin m) : moved a d m (x,v) = (step a x,v) := rfl

theorem glide_local (x : Grid n d) :
    (glide a d m K).push (localSum m K ω r t γ x) = localSum m K ω r t γ (step a x) := by
  simp only [localSum,glide,map_sum,map_sub,invert_site,moved_at,map_smul]
  refine sum_congr rfl fun b _ => congrArg (_ - ·) (sum_congr rfl fun c _ => ?_)
  by_cases hb : b = c
  · simp [inside,hb]
  have hn : (x,b) ≠ (x,c) := fun h => hb (congrArg Prod.snd h)
  rw [invert_bond _ _ _ _ hn,moved_at,moved_at,smul_smul]
  congr 1
  simp only [modulate,symbol_sq,inside,ite_eq_right hb,sym_tone]; ring

theorem glide_links (i : Fin n) (x : Grid n d) :
    (glide a d m K).push (links m K r t ξ i x) = links m K r t ξ i (step a x) := by
  simp only [links,map_sum,glide,map_smul]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  have hn : (x,b) ≠ (step i x,c) := fun h => step_ne i x (congrArg Prod.fst h.symm)
  rw [invert_bond _ _ _ _ hn,moved_at,moved_at,step_switch a i,smul_smul]
  congr 1
  simp only [link,modulate,← anti_sign a i x]
  ring

theorem glide_ham (d : ℕ) :
    (glide a d m K).push (ham n d m K ω r t γ ξ) = ham n d m K ω r t γ ξ := by
  simp only [ham,map_sub,map_sum,glide_local,glide_links]
  exact congrArg₂ (· - ·) (Equiv.sum_comp (advance a d) (localSum m K ω r t γ))
    (sum_congr rfl fun i _ => Equiv.sum_comp (advance a d) (links m K r t ξ i))

theorem glide_charge (d : ℕ) :
    (glide a d m K).push (totalCharge K (Site n d m)) = -totalCharge K (Site n d m) := by
  simp only [glide,totalCharge,map_sum,invert_charge,sum_neg_distrib]
  rw [Equiv.sum_comp (moved a d m) (charge K)]

theorem thermalIso {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (u : Signed I J) (H : Sq I) (β : ℝ) (B : Sq I) :
    thermalAvg (u.push H) β (u.push B) = thermalAvg H β B := by
  simp only [thermalAvg,← map_smul,← Signed.push_exp,← map_mul,Signed.traceR]

include a in
theorem half_filled (d : ℕ) (β : ℝ) :
    thermalAvg (ham n d m K ω r t γ ξ) β (totalCharge K (Site n d m)) = 0 := by
  have he := thermalIso (glide a d m K) (ham n d m K ω r t γ ξ) β (totalCharge K (Site n d m))
  rw [glide_ham,glide_charge] at he
  simp only [thermalAvg,Matrix.mul_neg,trace_neg,neg_div] at he
  exact neg_eq_self.mp he

open Filter in
theorem half_filled_full (hn : 0 < n) (d : ℕ) (β : ℝ) :
    Tendsto (fun k => thermalAvg (ham n d m k ω r t γ ξ) β (totalCharge k (Site n d m)))
      atTop (nhds 0) := by
  simp only [half_filled (⟨0,hn⟩ : Fin n)]
  exact tendsto_const_nhds

end HHM
