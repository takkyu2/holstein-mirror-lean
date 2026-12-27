module

public import Mirror.Points
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Concrete hypotheses shared by the ground-state arguments. The parameters, including the weak orbital channel, are fixed before taking any spatial limits. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Plaquette.Crystal Plaquette.Mirror Plaquette.Surface Plaquette.Local Plaquette.Lattice.Time
open Filter Topology
namespace HHM.Ground
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {n d m K : ℕ} {ω r g γ ξ β : ℝ}

open Cells
structure Params (n m : ℕ) where
  ω : ℝ
  r : ℝ
  t : ℝ
  γ : ℝ
  ξ : ℝ
  row : Row n m γ (ratio ω r)
  hw : 1 ≤ ω
  hr : r^2 * ω = 1
  hc : 1/20 ≤ transfer ω r
  hl : 1 ≤ ratio ω r
  ht : 0 < t
  hi : t ≤ 10^(-50:ℤ)
  hx : 0 < ξ
  hu : ξ ≤ 10^(-16:ℤ)

structure Box where
  d : ℕ
  k : ℕ
  β : ℝ

abbrev Data (n m : ℕ) := Fin m → Fin m → Point n → ℝ
namespace Params
variable (q : Params n m)

def J : ℝ := transfer q.ω q.r * q.t^2
theorem Jpos : 0 < q.J := mul_pos (by linarith only [q.hc]) (pow_pos q.ht _)
theorem positive : 0 < q.ω := by linarith only [q.hw]
theorem small : q.r^2 ≤ 1 := by
  linarith only [q.hr,mul_le_mul_of_nonneg_left q.hw (sq_nonneg q.r)]
theorem shape (hd : 0 < d) : Shape n d m q.γ q.ξ := by
  obtain ⟨_,hγ,_,hm,hm',hn⟩ := q.row.params
  exact ⟨hn,hd,by omega,hm',hγ,by rw [abs_of_pos q.hx]; exact q.hu.trans (by norm_num)⟩

def H (s : Box) := ham n s.d m s.k q.ω q.r q.t q.γ q.ξ
def μ (s : Box) := Time.state (q.H s) s.β
theorem symm (s : Box) : (q.H s).IsSymm := hermitian ..
theorem law (s : Box) : Law (q.μ s) := Time.law (q.symm s) s.β

def atBox (s : Box) : Data n m := fun a b z =>
  Cells.obs n s.d m s.k q.ω q.r q.t q.γ q.ξ s.β a b 0 (red s.d z)

structure Fits (s : Box) : Prop where
  hd : 2 ≤ s.d
  he : Even s.d
  hk : Atom.Accurate s.k q.ω q.r
  hr : HHM.System.Resolved s.k q.ω q.r (transfer q.ω q.r) (ratio q.ω q.r)
  long : 10^17 ≤ s.β * q.J
  late : 20000000 ≤ s.β

variable {q} {s : Box}
theorem Fits.shape (h : q.Fits s) : Shape n s.d m q.γ q.ξ := q.shape (by have := h.hd; omega)
theorem Fits.win (h : q.Fits s) :
    Window s.k q.ω q.r q.t s.β (transfer q.ω q.r) (ratio q.ω q.r) :=
  ⟨q.hw,h.hr,q.ht,q.hi,by change 100 ≤ s.β*q.J; linarith only [h.long]⟩

theorem Fits.rate_eq (h : q.Fits s) :
    (crystal h.shape s.k q.r q.hw).avg q.t s.β = q.μ s := by
  rw [HHM.System.avg,crystal_ham]; rfl

theorem Fits.raw (h : q.Fits s) (a b : Fin m)
    (x : Grid n s.d) {z : Point n} (hz : red s.d z ≠ 0) :
    q.μ s (Cells.raw m s.k x * Cells.raw m s.k (x + red s.d z)) ≤
      q.atBox s a b z + 0.0001 := by
  have hh := (abs_le.mp (h.win.raw_est h.shape q.row q.hx.le q.hu q.small h.long a b
    (show x ≠ x+red s.d z by simpa using hz))).2
  rw [h.rate_eq,obs_step] at hh
  rw [atBox]
  linarith only [hh]

end Params

structure Limit (q : Params n m) (F : Filter Box) (C : Data n m) : Prop where
  proper : F.NeBot
  large : Tendsto Box.d F atTop
  cold : Tendsto Box.β F atTop
  full : Tendsto Box.k F atTop
  even : ∀ᶠ s in F, Even s.d
  corr : ∀ a b z, Tendsto (fun s => q.atBox s a b z) F (𝓝 (C a b z))

namespace Limit
variable {q : Params n m} {F : Filter Box} {C : Data n m} (h : Limit q F C)
include h

theorem low : Tendsto (fun s => s.β*q.J) F atTop :=
  h.cold.atTop_mul_const q.Jpos

theorem fits : ∀ᶠ s in F, q.Fits s := by
  filter_upwards [h.large.eventually (eventually_ge_atTop 2),h.even,
    h.full.eventually (Atom.accurate q.positive.le q.r),
    h.full.eventually (HHM.System.resolve q.positive.le q.hc q.hl q.row.params.2.2.1),
    h.low.eventually (eventually_ge_atTop (10^17)),
    h.cold.eventually (eventually_ge_atTop 20000000)] with s hd he hk hr hl hb
  exact ⟨hd,he,hk,hr,hl,hb⟩

theorem distinct {x y : Point n} (hxy : x ≠ y) :
    ∀ᶠ s in F, red s.d x ≠ red s.d y := h.large.eventually (red_faithful hxy)

theorem away {x : Point n} (hx : x ≠ 0) :
    ∀ᶠ s in F, red s.d x ≠ 0 := by simpa only [map_zero] using h.distinct hx

end Limit
end HHM.Ground
