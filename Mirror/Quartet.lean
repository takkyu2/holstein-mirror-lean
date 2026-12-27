module

public import Mirror.Short
public import Mirror.Contact
public import Mirror.Windows
import Mathlib.Tactic.FinCases

/-! Uniform estimate for a labelled quartet on a whole thermal
circle. The constants have no dependence on volume, phonon section,
number of intervals or time separation. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice Plaquette.Lattice.Time
open Plaquette.Surface Plaquette.Crystal
open scoped Matrix.Norms.L2Operator
namespace HHM
variable {I X T : Type} [Fintype I] [DecidableEq I] [DecidableEq T] {m : ℕ}

theorem short_leg (K : ℕ) (r : ℝ) (x : I) (s p : Bool) :
    ‖leg K r x s p‖ ≤ 1 := by
  cases p
  · exact createW_short ..
  rw [leg,norm_tr]; exact createW_short ..

namespace Test
theorem code_fee (K : ℕ) (r : ℝ) (σ : X → Fin m → I) (j : Mark X T)
    (s : Bool) (u : Tag T) :
    Word.Leads (code σ K r j s u) (if u = some (slot j s) then m else (0:ℝ)) := by
  unfold Word.Leads code
  split
  · simpa using sum_norm (fun a => short_leg K r (σ j.1 a) s j.2.1)
  simp

def point (j k : Mark X T) : Fin 4 → T :=
  ![slot j false,slot j true,slot k false,slot k true]

variable {K : ℕ} (H : Sq (States I K)) (l : List T) (β δ r : ℝ) (σ : X → Fin m → I)

def entry (j k : Mark X T) := quartet (evolve H l β δ) (ribbon l)
  (code σ K r j) (code σ K r k) / partition H β

theorem entry_cap (hs : H.IsSymm) (hl : l.Nodup) (ha : ∀ v, v ∈ l)
    (hb : l.length*δ ≤ β) (hd : 0 ≤ δ) (j k : Mark X T) :
    |entry H l β δ r σ j k| ≤ Real.exp (4*m) := by
  have hc (i : Fin 4) (v : Tag T) :
      Word.Leads (four (code σ K r j) (code σ K r k) i v)
        (if v = some (point j k i) then m else (0:ℝ)) := by
    fin_cases i
    · exact code_fee _ _ _ _ false v
    · exact code_fee _ _ _ _ true v
    · exact code_fee _ _ _ _ false v
    · exact code_fee _ _ _ _ true v
  have he := (Word.all_times H Fin.val l hl ha hb hd _ (point j k) (m:ℝ) hc univ).trace_ratio hs
  rw [Fintype.card_fin,Nat.cast_ofNat] at he
  exact he

end Test
end HHM
