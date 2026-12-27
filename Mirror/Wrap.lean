module

public import Mirror.Frame

/-! Leave a half window on each side of every insertion. This
permits a trace-class local projection estimate uniform in the cutoff. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Lattice Plaquette.Lattice.Time
open scoped Matrix.Norms.L2Operator
namespace HHM.Word
variable {I : Type} [Fintype I] [DecidableEq I] (H : Sq I)

def wrap (s : ℝ) (X : Sq I) := heat H s * X * heat H s

theorem wrap_smul (s a : ℝ) (X : Sq I) : wrap H s (a • X) = a • wrap H s X := by
  rw [wrap,wrap,Matrix.mul_smul,Matrix.smul_mul]

theorem wrap_sum {T : Type} [Fintype T] (s : ℝ) (X : T → Sq I) :
    wrap H s (∑ i, X i) = ∑ i, wrap H s (X i) := by
  simp only [wrap,Finset.mul_sum,Finset.sum_mul]

def holding (β t : ℝ) (X Y : Sq I) :=
  (heat H (β-t-2*span) * X * heat H (t-2*span) * Y).trace / partition H β

theorem wrap_trace (l r s : ℝ) (X Y : Sq I) :
    (heat H l * wrap H s X * heat H r * wrap H s Y).trace =
    (heat H (l+2*s) * X * heat H (r+2*s) * Y).trace := by
  simp only [wrap,← Matrix.mul_assoc]
  rw [trace_mul_comm _ (heat H s)]
  rw [show l+2*s=s+l+s by ring,show r+2*s=s+r+s by ring]
  simp only [heat_add,Matrix.mul_assoc]

theorem hold (β t : ℝ) (X Y : Sq I) :
    holding H β t (wrap H (span/2) X) (wrap H (span/2) Y) =
      Test.around H β t X Y := by
  rw [holding,wrap_trace,show β-t-2*span+2*(span/2)=β-t-span by ring,
    show t-2*span+2*(span/2)=t-span by ring]
  rfl

theorem center (β t : ℝ) (X Y : Sq I) :
    holding H β t (wrap H span X) (wrap H span Y) = Time.pair H β t X Y := by
  rw [holding,wrap_trace,sub_add_cancel,sub_add_cancel]
  rfl

variable [Nonempty I]
theorem wrap_cost {a : ℝ} {X : Sq I} (h : ‖X‖ ≤ a) :
    Estimate H (2*span) a (wrap H span X) := by
  have hc := Estimate.free H span_pos.le
  simpa only [wrap,two_mul,add_zero,one_mul,mul_one] using (hc.times (Estimate.insert H h)).times hc

theorem part_cost {β t : ℝ} (h : H.IsSymm) (ht : 0 ≤ t) (hu : t ≤ β)
    {X Y : Sq I} {a b : ℝ} (hx : ‖X‖ ≤ a) (hy : ‖Y‖ ≤ b) :
    |Time.pair H β t X Y| ≤ a*b := by
  have hc := (((Estimate.free H (sub_nonneg.mpr hu)).times (Estimate.insert H hx)).times
    (Estimate.free H ht)).times (Estimate.insert H hy)
  rw [add_zero,add_zero,sub_add_cancel,one_mul,mul_one] at hc
  exact hc.trace_ratio h

variable {H} {β t a b c : ℝ} {A B X Y : Sq I}
theorem hold_cost (h : H.IsSymm) (ht : 2*span ≤ t) (hu : t+2*span ≤ β)
    (hx : Estimate H (2*span) a X) (hy : Estimate H (2*span) b Y) :
    |holding H β t X Y| ≤ a*b := by
  have hc := (((Estimate.free H (by linarith only [hu] : 0 ≤ β-t-2*span)).times hx).times
    (Estimate.free H (sub_nonneg.mpr ht))).times hy
  rw [show β-t-2*span+2*span+(t-2*span)+2*span = β by ring,one_mul,mul_one] at hc
  exact hc.trace_ratio h

theorem hold_error (h : H.IsSymm) (ht : 2*span ≤ t) (hu : t+2*span ≤ β)
    (hx : Estimate H (2*span) a (X-wrap H span A))
    (hy : Estimate H (2*span) a (Y-wrap H span B))
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) :
    |holding H β t X Y - Time.pair H β t A B| ≤ a*(2+a) := by
  have hf := hy.plus (wrap_cost H hb)
  rw [sub_add_cancel] at hf
  have e₁ := hold_cost h ht hu hx hf
  have e₂ := hold_cost h ht hu (wrap_cost H ha) hy
  rw [← center,show a*(2+a)=a*(a+1)+1*a by ring]
  simp only [holding,Matrix.mul_sub,Matrix.sub_mul,trace_sub,sub_div] at *
  exact (abs_sub_le ..).trans (add_le_add e₁ e₂)

omit [Nonempty I] in
theorem pair_flip (h : H.IsSymm) (ha : Aᵀ = A) (hb : Bᵀ = B) (β t : ℝ) :
    Time.pair H β t B A = Time.pair H β t A B := by
  rw [Time.pair,Time.pair,← trace_transpose (heat H (β-t) * B * heat H t * A)]
  simp only [transpose_mul,ha,hb,heat_tr,h.eq,← Matrix.mul_assoc]
  rw [trace_mul_comm _ (heat H (β-t))]
  simp only [Matrix.mul_assoc]

end HHM.Word
