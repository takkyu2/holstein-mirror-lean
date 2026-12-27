module

public import Mirror.Outside

/-! Exact projection of the separated pair. Only the site of the
first leg is cut, including if the second leg is at another site. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Local Plaquette.Lattice Plaquette.Lattice.Time
open scoped Matrix.Norms.L2Operator
namespace HHM.Atom
open Word
variable {I : Type} [Fintype I] [DecidableEq I] {K : ℕ}

def fixed (H : Sq I) (l t u : ℝ) (A B : Sq I) :=
  heat H l * (A * heat H t * B) * heat H u

theorem fixed_splice [Nonempty I] {H D A B : Sq I} {l t u : ℝ} (hd : ‖D‖ ≤ allowance)
    (hl : 0 ≤ l) (ht : 0 ≤ t) (hu : 0 ≤ u) (hf : l+t+u = span)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) :
    Splice H allowance span 1 (fixed H l t u A B) (fixed (H-D) l t u A B) := by
  have he := ((Splice.flow H hl hd).times
    (((Splice.mark H allowance ha).times (Splice.flow H ht hd)).times
      (Splice.mark H allowance hb))).times (Splice.flow H hu hd)
  simpa only [fixed,zero_add,add_zero,hf,one_mul] using he

theorem mid_splice [Nonempty I] {H D A : Sq I} (hd : ‖D‖ ≤ allowance) (ha : ‖A‖ ≤ 1) :
    Splice H allowance span 1 (wrap H (span/2) A) (wrap (H-D) (span/2) A) := by
  have he := Splice.flow H pad_pos.le hd
  simpa only [wrap,add_zero,add_halves,one_mul] using (he.times (Splice.mark H allowance ha)).times he

theorem enclosing (H A : Sq I) :
    wrap H (span/2) (wrap H (span/2) A) = wrap H span A := by
  rw [wrap,wrap,wrap,← Matrix.mul_assoc,← Matrix.mul_assoc,← heat_add,add_halves,
    Matrix.mul_assoc _ (heat H (span/2)),← heat_add,add_halves]

namespace Detached
variable {x y : I} {ω : ℝ} {S R : Sq (States I K)}
    (h : Detached x ω S R)
include h

theorem edge (l : ℝ) : heat S l * P x K = heat R l * P x K := by
  rw [h.travel,Matrix.mul_assoc,atom_heat_left]

theorem clasp (l u : ℝ) (X : Sq (States I K)) :
    P x K * (heat S l * X * heat S u) * P x K =
      heat R l * (P x K * X * P x K) * heat R u := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,(h.passes l).symm.eq,h.edge,
    Matrix.mul_assoc _ (heat S u),h.edge,(h.env.warm u).vacuum.eq]
  simp only [Matrix.mul_assoc]

theorem squeeze (p : Bool) :
    P x K * wrap S (span/2) (τ x K p) * P x K =
      heat R span * (P x K * τ x K p * P x K) := by
  have ha := h.env.warm (span/2)
  have he := (ha.vacuum.mul_right (tau_skip x K ha p)).mul_right ha.vacuum
  rw [wrap,h.clasp,Matrix.mul_assoc,he.symm.eq,← Matrix.mul_assoc,← heat_add,add_halves]

theorem transition (r t : ℝ) (q p : Bool) :
    P x K * (leg K r x q p * heat S t * leg K r x (!q) p) * P x K =
    (polarity q * polarity p * ampK K ω r t) •
      (heat R t * (P x K * τ x K p * P x K)) := by
  have ha := h.env.warm t
  rw [h.travel]
  simp only [← Matrix.mul_assoc]
  rw [(ha.vacuum.mul_right (ha.mark r p q)).symm.eq]
  simp only [Matrix.mul_assoc]
  have he := two_legs x K ω r t q p
  simp only [Matrix.mul_assoc] at he
  rw [he,Matrix.mul_smul]

theorem same (r l t u : ℝ) (q p : Bool) (hf : l+t+u = span) :
    P x K * fixed S l t u (leg K r x q p) (leg K r x (!q) p) * P x K =
    (polarity q * polarity p * ampK K ω r t) • (P x K * wrap S (span/2) (τ x K p) * P x K) := by
  have ha := h.env.warm u
  have he := (ha.vacuum.mul_right (tau_skip x K ha p)).mul_right ha.vacuum
  rw [fixed,h.clasp,h.transition,h.squeeze,Matrix.mul_smul,Matrix.smul_mul,
    ← Matrix.mul_assoc,← heat_add,Matrix.mul_assoc,he.symm.eq,← Matrix.mul_assoc,← heat_add,hf]

theorem distinct (hne : x ≠ y) (r l t u : ℝ) (q p : Bool) :
    P x K * fixed S l t u (leg K r x q p) (leg K r y (!q) p) * P x K = 0 := by
  have ha := ((h.passes t).mul_left ((off_P hne.symm).mark r p (!q)).symm).eq
  rw [fixed,h.clasp,Matrix.mul_assoc (leg K r x q p),
    ← Matrix.mul_assoc (P x K) (leg K r x q p),Matrix.mul_assoc _ _ (P x K),ha,
    ← Matrix.mul_assoc _ (P x K),no_single,zero_mul,mul_zero,zero_mul]

end Detached
end HHM.Atom
