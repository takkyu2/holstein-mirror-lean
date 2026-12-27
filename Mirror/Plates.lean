module

public import Mirror.LongClock
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The two parallel faces are close on the natural winding scale. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Crystal.Layer
open Plaquette.Lattice.Time
namespace HHM.Slab
set_option synthInstance.maxSize 8192
variable {n d m K N P : ℕ} {ω r t γ ξ β δ : ℝ}

open Flow (length length_pos)
open Cells Test

structure Plates (Q : Profile 3 d → ℝ) (a : Fin 3) (u : ℝ) : Prop where
  lower : ∀ i j, 0.003 ≤ cov Q (plane a i) (plane a j)
  upper : ∀ i j, cov Q (plane a i) (plane a j) ≤ 3
  gap : ∀ i j s t, cov Q (plane a i - plane a j) (plane a s - plane a t) ≤ 2*u^2

theorem flat {Q : Profile 3 d → ℝ} {c b u : ℝ}
    (a : Fin 3) (hr : Reflections Q) (hc : 0 ≤ c) (hi : Dominated Q c)
    (he : ∀ x y, -1 ≤ Q (atomAt x - atomAt y))
    (hf : ∀ i, Q (plane a i) ≤ 2) (hg : 0.0038 ≤ Q (meanWeight d))
    (hs : Size (length d) b u) (hk : c ≤ 1/b) :
    Plates Q a u := by
  have ht := hs.price hk
  have hl := hs.area
  have hu := pow_le_pow_left₀ hs.pos.le hs.tiny 2
  norm_num at hu
  constructor
  · intro i j
    rw [plane_cov a hr i j i]
    have hp := plane_relative a hr he i
    have hq := plane_upper a hc hi i j
    rw [show 1/(2*length d^2) = (1/length d^2)/2 by ring] at hp
    rw [show c/(4*length d) = c/length d/4 by ring] at hq
    linarith only [hg,hp,hq,hu,hl,ht]
  · intro i j
    rw [plane_cov a hr i j i]
    have hh := plane_lower a hr he i j
    rw [neg_div] at hh
    linarith only [hh,hf i,hl,hu]
  intro i j s t
  refine (gap_cov a hr he hc hi i j s t).trans ?_
  rw [show c/(4*length d) = c/length d/4 by ring]
  linarith only [ht,hl,sq_nonneg u]

theorem panels (sh : Shape 3 d m γ ξ) (row : Row 3 m γ (ratio ω r))
    (hd : 2 ≤ d) (he : Even d) (hx : 0 ≤ ξ) (hx' : ξ ≤ 10^(-16:ℤ)) (hr : r^2*ω = 1)
    (hk : Atom.Accurate K ω r) (w : Window K ω r t β (transfer ω r) (ratio ω r))
    (hs : Sampled ω r P δ) (h : Clock N β (rate ω r t)) (hl : β ≤ length d) (a : Fin 3) :
    Plates (Test.Q 3 d m K N P ω r t γ ξ β δ) a (level m d β (rate ω r t)) := by
  have ht : |t| ≤ 10^(-50:ℤ) := by rw [abs_of_pos w.hg]; exact w.hi
  have hn := enough w.hw ht h.large
  have hc := transfer_pos (by linarith only [w.hw] : 0 ≤ ω) r
  have hu := small_mass sh w.hw hr hk ht hs h.fit hn
  have hq : 0 < rate ω r t := mul_pos hc (sq_pos_of_pos w.hg)
  refine flat a (reflection K γ he sh.pos w.hg hx hs h.fit) ?_
    (H12 _ _ _ he sh.pos w.hg hx h.pos hs h.fit hc)
    (fun x y => (hu _ (two_sites x y)).1)
    (fun i => (hu _ ((plane_mass a i).le.trans (by norm_num))).2)
    (global sh row hd he hx hx' hr hk w hs h.fit hn hl)
    (space sh w hl) (h.unit sh.pos hq)
  have ht' := span_pos
  positivity

end HHM.Slab
