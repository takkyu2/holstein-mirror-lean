module

public import Mirror.Sheet
public import Mirror.KernelCost
public import Plaquette.Infrared
public import Plaquette.Pinned
public import Plaquette.TwoPoint
public import Plaquette.Unmarked

/-! The two times of an insertion are sampled on designated, possibly
different, intervals of the same mesh. The four odd labels of the
quadratic form are ordered together even when their intervals coincide. -/
@[expose] public section
noncomputable section
open Finset Matrix Plaquette Plaquette.Tensor Plaquette.Mirror Plaquette.Crystal
open Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open scoped Kronecker
namespace HHM
namespace Test
set_option synthInstance.maxSize 8192
variable {m : ℕ} {I J T X Y : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype T] [DecidableEq T] [Fintype X] [Fintype Y]

abbrev Tag (T : Type) := Option T
abbrev Mark (X T : Type) := X × Bool × T × T

def ribbon (l : List T) := none :: l.map some

def width (l : List T) (β δ : ℝ) : Tag T → ℝ
  | none => β - l.length*δ
  | some _ => δ

omit [Fintype T] [DecidableEq T] in
theorem legal {β δ : ℝ} (l : List T) (hb : l.length*δ ≤ β) (ht : 0 ≤ δ)
    (u : Tag T) : 0 ≤ width l β δ u := by
  cases u
  · exact sub_nonneg.mpr hb
  · exact ht

omit [Fintype T] [DecidableEq T] in
theorem ticks (l : List T) (h : l.Nodup) : (ribbon l).Nodup :=
  List.nodup_cons.mpr ⟨by simp,h.map (Option.some_injective _)⟩

def evolve (H : Sq I) (l : List T) (β δ : ℝ) (u : Tag T) := (-width l β δ u) • H

omit [Fintype T] [DecidableEq T] in
theorem free (H : Sq I) (l : List T) (β δ : ℝ) (v : List (Tag T)) :
    bareProduct (evolve H l β δ) v = heat H (v.map (width l β δ)).sum := by
  induction v with
  | nil => simp [bareProduct,heat_zero]
  | cons u v ih => rw [bareProduct,List.map_cons,List.sum_cons,heat_add,ih]; rfl

omit [Fintype T] [DecidableEq T] in
theorem free_trace [Nonempty I] (H : Sq I) (l : List T) (β δ : ℝ) :
    Surface.Slice.blank (evolve H l β δ) (ribbon l) = partition H β := by
  rw [blank_eq,free,ribbon,List.map_cons,List.sum_cons,List.map_map]
  simp [width,partition,Function.comp_def,mul_comm]

def slot (j : Mark X T) (σ : Bool) := if σ then j.2.2.2 else j.2.2.1

def weight (w : T → T → ℝ) (f : X → ℝ) (j : Mark X T) :=
  f j.1 * (polarity j.2.1 * w j.2.2.1 j.2.2.2)

def code (σ : X → Fin m → I) (K : ℕ) (r : ℝ) (j : Mark X T) :
    Duo (States I K) (Tag T) :=
  fun s u => if u = some (slot j s) then ∑ a, leg K r (σ j.1 a) s j.2.1 else 0

omit [Fintype X] [Fintype T] in
theorem code_odd (σ : X → Fin m → I) (K : ℕ) (r : ℝ) (j : Mark X T) :
    OddD (grade I K) (code σ K r j) := by
  intro s u
  unfold code
  split
  · exact Grade.sum fun _ _ => odd_leg ..
  · exact Grade.zero ..

def raw {K : ℕ} (H : Sq (States I K)) (l : List T) (β δ r : ℝ)
    (σ : X → Fin m → I) (w : T → T → ℝ) (f : X → ℝ) :=
  ∑ i, ∑ j, weight w f i * weight w f j *
    quartet (evolve H l β δ) (ribbon l) (code σ K r i) (code σ K r j)

def observe {K : ℕ} (H : Sq (States I K)) (l : List T) (β δ r : ℝ)
    (σ : X → Fin m → I) (w : T → T → ℝ) (f : X → ℝ) :=
  raw H l β δ r σ w f / partition H β

theorem observe_zero {K : ℕ} (H : Sq (States I K)) (l : List T) (β δ r : ℝ)
    (σ : X → Fin m → I) (w : T → T → ℝ) :
    observe H l β δ r σ w 0 = 0 := by simp [observe,raw,weight]

def swing (p : Bool → X → Y) (b : Bool) (i : Mark X T) : Mark Y T :=
  (p b i.1,xor b i.2.1,i.2.2)

omit [Fintype X] [Fintype Y] [Fintype T] [DecidableEq T] in
theorem weight_swing (w : T → T → ℝ) (V : Y → ℝ) (p : Bool → X → Y) (b : Bool) (i : Mark X T) :
    weight w V (swing p b i) = polarity b * weight w (V ∘ p b) i := by
  rcases i with ⟨x,q,j,k⟩
  cases b <;> cases q <;> simp [weight,swing,polarity]

omit [DecidableEq T] in
theorem divides_index {p : Bool → X → Y} (hp : Divides p) :
    Divides (swing (T := T) p) := by
  intro f
  rw [Fintype.sum_prod_type,hp,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  · simp [swing]
  · simp only [Fintype.sum_prod_type,swing,Bool.true_xor,Fintype.sum_bool,
      Bool.not_true,Bool.not_false]
    exact sum_congr rfl fun _ _ => add_comm _ _

end Test
end HHM
