module

public import Plaquette.TimeCost
public import Plaquette.Tangent
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A comparison between two nested Galerkin spaces. There is no
factor depending on the dimensions or on a spectral separation. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice
open scoped Matrix.Norms.L2Operator
open Filter Topology Plaquette.Lattice.Time
namespace HHM.Full

section
variable {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    {H : Sq α} {G : Sq γ} (h : H.IsSymm) (k : G.IsSymm) (e : α ↪ γ)

def change := (Q h)ᵀ * (Q k).submatrix e id

theorem orth : change h k e * (change h k e)ᵀ = 1 := by
  rw [change,transpose_mul,transpose_transpose,transpose_submatrix,Matrix.mul_assoc,
    ← Matrix.mul_assoc ((Q k).submatrix e id),← submatrix_mul _ _ _ _ _ Function.bijective_id,
    unitR,submatrix_one_embedding,one_mul,unitL]

theorem mass (i : α) : ∑ j, change h k e i j ^ 2 = 1 := by
  have he := congrArg (fun A : Sq α => A i i) (orth h k e)
  simpa only [Matrix.mul_apply,transpose_apply,← sq,one_apply_eq] using he

theorem sandwich (A : Sq γ) :
    fourier h (A.submatrix e e) = change h k e * fourier k A * (change h k e)ᵀ := by
  have he : A = Q k * fourier k A * (Q k)ᵀ := (inverse_fourier k A).symm
  conv_lhs => rw [he,submatrix_mul _ _ e id e Function.bijective_id,
    submatrix_mul _ _ e id id Function.bijective_id]
  simp only [fourier,act,change,transpose_transpose,transpose_mul,transpose_submatrix,
    submatrix_id_id,Matrix.mul_assoc]

omit [Fintype α] [DecidableEq α] in
theorem cross_diag (D : Matrix α γ ℝ) (v : γ → ℝ) (i : α) :
    (D * diagonal v * Dᵀ) i i = ∑ j, D i j^2 * v j := by
  rw [Matrix.mul_apply]
  exact sum_congr rfl fun j _ => by rw [mul_diagonal,transpose_apply]; ring

theorem barycenter (hc : G.submatrix e e = H) (i : α) :
    ∑ j, change h k e i j ^ 2 * level k j = level h i := by
  have he := sandwich h k e G
  rw [hc,fourier_base,fourier_base] at he
  rw [← cross_diag,← he,diagonal_apply_eq]

include h k
theorem ray (hc : G.submatrix e e = H) (t : ℝ) (i : α) :
    Real.exp (-t * level h i) ≤ fourier h ((heat G t).submatrix e e) i i := by
  rw [sandwich h k e,fourier_heat,cross_diag]
  have hh (j : γ) : change h k e i j ^ 2 *
      ((-t*level k j - (-t*level h i) + 1) * Real.exp (-t*level h i)) ≤
      change h k e i j ^ 2 * Real.exp (-t*level k j) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
    exact Real.add_one_le_exp _
  refine le_trans (le_of_eq ?_) (sum_le_sum fun j _ => hh j)
  simp only [← mul_assoc,mul_add,mul_sub,mul_one]
  simp only [sum_sub_distrib,sum_add_distrib,← Finset.sum_mul,mass h k e,
    show ∀ j, change h k e i j ^ 2 * -t * level k j =
      change h k e i j ^ 2 * level k j * -t by intros; ring,barycenter h k e hc]
  ring

theorem overlap (hc : G.submatrix e e = H) (t : ℝ) :
    partition H (t+t) ≤ ((heat H t)ᵀ * (heat G t).submatrix e e).trace := by
  rw [heat_tr,h.eq,partition,heat_add,← trace_fourier h,← trace_fourier h (heat H t * _),
    fourier_mul,fourier_heat]
  simp only [fourier_mul,fourier_heat,trace,diag_apply,diagonal_mul,diagonal_apply_eq]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ray h k e hc t i) (Real.exp_pos _).le

end
end HHM.Full
