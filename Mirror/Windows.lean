module

public import Mirror.Infrared
public import Mirror.Riemann
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Disjoint intervals of equal length. Their union need not fill
the thermal circle. Both Hamiltonian orientations are normalized
with the half factor of the real pair component. -/
@[expose] public section
noncomputable section
open Finset Matrix Plaquette Plaquette.Tensor Plaquette.Crystal
namespace HHM
namespace Test
set_option synthInstance.maxSize 8192
variable {n d m N P : ℕ} {ω r t γ ξ β δ : ℝ}

abbrev Tick (N P : ℕ) := Fin N × Fin P

def row {N : ℕ} (P : ℕ) (i : Fin N) : List (Tick N P) := List.ofFn (fun j => (i,j))

def train (N P : ℕ) : List (Tick N P) := (List.ofFn (row (N := N) P)).flatten

theorem train_length (N P : ℕ) : (train N P).length = N*P := by
  simp [train,List.length_flatten,List.map_ofFn,Function.comp_def,row,List.ofFn_const]

theorem row_at (i : Fin N) (j : Tick N P) : j ∈ row P i ↔ i = j.1 := by
  rcases j with ⟨x,y⟩; simp [row]

theorem train_at (j : Tick N P) : j ∈ train N P := by
  simp [train,row_at]

theorem train_unique (N P : ℕ) : (train N P).Nodup := by
  rw [train,List.nodup_flatten,List.pairwise_ofFn]
  constructor
  · intro l hl
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
    exact List.nodup_ofFn.mpr fun _ _ h => congrArg Prod.snd h
  · intro i j hij x hx hy
    exact hij.ne (((row_at i x).mp hx).trans ((row_at j x).mp hy).symm)

def divisor (m N P : ℕ) (ω r δ : ℝ) := 2 * m * N * mass P ω r δ

def filterWeight (m : ℕ) (ω r δ : ℝ) (x y : Tick N P) :=
  if x.1 = y.1 then sample ω r δ x.2 y.2 / divisor m N P ω r δ else 0

theorem within_one (m N P : ℕ) (ω r δ : ℝ) :
    (∑ i : Tick N P, ∑ j, filterWeight m ω r δ i j ^ 2) =
      N * mass P ω r δ / divisor m N P ω r δ ^ 2 := by
  have h (i : Fin N) (a : Fin P) : (∑ j, filterWeight m ω r δ (i,a) j ^ 2) =
      ∑ b : Fin P, sample ω r δ a b ^ 2 / divisor m N P ω r δ ^ 2 := by
    rw [Fintype.sum_prod_type,sum_eq_single_of_mem i (mem_univ _)]
    · simp [filterWeight,div_pow]
    intro k _ hk; simp [filterWeight,Ne.symm hk]
  rw [Fintype.sum_prod_type]
  simp only [h,← Finset.sum_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mass,
    mul_div_assoc]

theorem fee (hm : 0 < m) (hN : 0 < N) (ht : 0 < t) (hs : Sampled ω r P δ) :
    cost m t δ (filterWeight (N:=N) (P:=P) m ω r δ) =
      1 / (2*m*N*t^2*(δ^2*mass P ω r δ)) := by
  have hp := hs.mass_pos
  have hd := hs.fine
  rw [cost_eq m t δ _ hm ht hd,within_one,divisor]
  field_simp

theorem normalized_fee (hm : 0 < m) (hN : 0 < N) (ht : 0 < t) (hs : Sampled ω r P δ)
    (hc : 0 < transfer ω r) :
    cost m t δ (filterWeight (N:=N) (P:=P) m ω r δ) ≤
      0.251 / (m * (transfer ω r * t^2) * (N*span)) := by
  have hp := hs.mass_pos
  have hd := hs.fine
  have hR := span_pos
  rw [fee hm hN ht hs]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_left hs.price (by positivity : 0 ≤ (m:ℝ)*N*t^2)
  linarith only [h]

def Q (n d m K N P : ℕ) (ω r t γ ξ β δ : ℝ) :=
  experiment m K ω r t γ ξ (train N P) β δ (filterWeight m ω r δ) n d

theorem allotted (hs : Sampled ω r P δ) (hb : N*span ≤ β) :
    (train N P).length*δ ≤ β := by
  rwa [train_length,Nat.cast_mul,mul_assoc,hs.covers]

/-- Finite-volume infrared bound for the two-time real pair, all cuts and all
real potentials. No approximation of the electron evolution. -/
theorem H12 (n d K : ℕ) (he : Even d) (hm : 0 < m) (ht : 0 < t) (hx : 0 ≤ ξ)
    (hN : 0 < N) (hs : Sampled ω r P δ) (hb : N*span ≤ β) (hc : 0 < transfer ω r) :
    Dominated (Q n d m K N P ω r t γ ξ β δ)
      (0.251 / (m * (transfer ω r * t^2) * (N*span))) := by
  have h := infrared m K ω r t γ ξ (train N P) β δ (filterWeight m ω r δ) n d
    he hm ht hx (allotted hs hb) hs.fine (train_unique ..) train_at
  intro f
  exact (h f).trans (mul_le_mul_of_nonneg_right (normalized_fee hm hN ht hs hc) (dir_nonneg _))

theorem fast_H12 :
    ∃ P δ, Sampled 1024 (1/32) P δ ∧
    ∀ (k K N : ℕ) (t ξ β : ℝ), 0 < t → 0 < ξ → ξ ≤ 10^(-16:ℤ) → 0 < N → N*span ≤ β →
    Dominated (Q 3 (2*k) 3 K N P 1024 (1/32) t (31/10) ξ β δ)
      (0.251 / (3 * (transfer 1024 (1/32) * t^2) * (N*span))) := by
  obtain ⟨P,δ,hs⟩ := mesh_exists (ω:=1024) (r:=1/32)
    (by norm_num) (by norm_num) (by linarith [fast_oscillator.1])
  refine ⟨P,δ,hs,fun k K N t ξ β ht hx _ hN hb => ?_⟩
  simpa using H12 (γ:=31/10) (m:=3) 3 (2*k) K (even_two_mul k) (by decide) ht hx.le hN hs hb
    (by linarith [fast_oscillator.1])

end Test
end HHM
