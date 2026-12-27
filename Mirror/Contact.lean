module

public import Mirror.Tags
public import Plaquette.ScanPair
import Mathlib.Tactic.Positivity

/-! A bound on all ordered thermal traces with fixed total insertion
cost. No separate norm of an imaginary-time evolved electron occurs. -/
@[expose] public section
noncomputable section
open Matrix Finset Plaquette Plaquette.Tensor Plaquette.Mirror Plaquette.Lattice Plaquette.Lattice.Time
open Plaquette.Surface Filter Topology
namespace HHM
namespace Word
variable {I J T : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
  {a s t w : ℝ}

open scoped Matrix.Norms.L2Operator in
def Leads (X : Sq I) (a : ℝ) := ‖X‖ ≤ a

omit [Nonempty I] in
open scoped Matrix.Norms.L2Operator in
theorem Leads.nonneg {X : Sq I} (h : Leads X a) : 0 ≤ a := by
  unfold Leads at h
  exact (norm_nonneg X).trans h

open scoped Matrix.Norms.L2Operator in
theorem Leads.mark {X : Sq I} (h : Leads X a) (H : Sq I) : Estimate H 0 a X :=
  Estimate.insert _ h

open scoped Matrix.Norms.Operator
variable (H : Sq I) (o : J → ℕ)

theorem budget_scan {r : ℝ} (hw : 0 ≤ w) (hr : 0 ≤ r)
    {F : J → Sq I} {c : J → ℝ} (hc : ∀ i, Leads (F i) (c i)) {Y : Table I J}
    (hy : ∀ p, Estimate H t (Real.exp s) (Y p)) (n : ℕ) (p : Fock J) :
    Estimate H (n*(r*w)+t) (Real.exp (n*(r * ∑ i, c i)+s))
      ((snapStep ((-w) • H) o F r ^ n) Y p) := by
  induction n generalizing p with
  | zero => simp only [Nat.cast_zero,zero_mul,zero_add,pow_zero,one_apply_eq_self]; exact hy p
  | succ n ih =>
    let A := (snapStep ((-w) • H) o F r ^ n) Y
    have he (q : Fock J) := (Estimate.free H (mul_nonneg hr hw)).times (ih q)
    simp only [one_mul] at he
    let E := Real.exp (n*(r * ∑ i, c i)+s)
    have hf (i : J) : Estimate H (r*w+(n*(r*w)+t)) (c i * E)
        (signAt o i p • (F i * (heat H (r*w) * A (p.erase i)))) := by
      have hh := (((hc i).mark H).times (he (p.erase i))).smul (signAt o i p)
      rwa [zero_add,sign_abs,one_mul] at hh
    have hh := (he p).plus ((Estimate.many (d := p) (fun i _ => hf i)).smul r)
    rw [pow_succ']
    change Estimate _ _ _ (snapStep ((-w) • H) o F r A p)
    rw [snap_eq,smul_smul,mul_neg,← heat,Nat.cast_succ,
      show ((n:ℝ)+1)*(r*w)+t = r*w+(n*(r*w)+t) by ring]
    apply hh.mono
    have hE : 0 ≤ E := (Real.exp_pos _).le
    have hle := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ p)
      (fun j _ _ => (hc j).nonneg)) hr
    rw [abs_of_nonneg hr,← Finset.sum_mul,
      show ((n:ℝ)+1)*(r*∑ i, c i)+s = (n*(r*∑ i, c i)+s) + r*∑ i, c i by ring,
      Real.exp_add (n*(r*∑ i, c i)+s) (r*∑ i, c i)]
    change E + r*((∑ x ∈ p, c x)*E) ≤ E*Real.exp (r*∑ i, c i)
    linarith only [mul_le_mul_of_nonneg_left
      ((add_le_add hle le_rfl).trans (Real.add_one_le_exp _)) hE]

theorem budget_step (hw : 0 ≤ w)
    {F : J → Sq I} {c : J → ℝ} (hc : ∀ i, Leads (F i) (c i)) {Y : Table I J}
    (hy : ∀ p, Estimate H t (Real.exp s) (Y p)) (p : Fock J) :
    Estimate H (w+t) (Real.exp ((∑ i, c i)+s))
      (integrate (driving ((-w) • H) o F) Y p) := by
  apply Estimate.closed (c := fun _ => Real.exp ((∑ i, c i)+s)) _ tendsto_const_nhds
    ((snap_limit ((-w) • H) o F Y).apply_nhds p)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have h := budget_scan H o hw (show 0 ≤ dt n by unfold dt; positivity) hc hy n p
  simpa only [← mul_assoc,dt,mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),one_mul] using h

def pay (l : List T) (c : J → T → ℝ) := ∑ i, (l.map (c i)).sum

theorem budget (l : List T) (u : T → ℝ) (hu : ∀ v, 0 ≤ u v)
    {F : J → T → Sq I} {c : J → T → ℝ} (hc : ∀ i v, Leads (F i v) (c i v))
    (p : Fock J) : Estimate H (l.map u).sum (Real.exp (pay l c))
      (jets (fun v => (-u v) • H) o F l p) := by
  induction l generalizing p with
  | nil =>
    simp only [jets,origin,pay,List.map_nil,List.sum_nil,sum_const_zero,Real.exp_zero]
    split
    · simpa only [heat_zero] using Estimate.free H (le_refl (0:ℝ))
    exact (Estimate.zero _ _).mono zero_le_one
  | cons v l ih =>
    simp only [jets,List.map_cons,List.sum_cons,pay,sum_add_distrib]
    exact budget_step H o (hu v) (fun i => hc i v) ih p


omit [Nonempty I] in
theorem single_fee [DecidableEq T] (l : List T) (hl : l.Nodup) (v : T) (hv : v ∈ l) (a : ℝ) :
    (l.map (fun u => if u = v then a else 0)).sum = a := by
  rw [← List.sum_toFinset _ hl]
  simp [hv]

omit [Nonempty I] in
theorem time_total (l : List T) (β δ : ℝ) :
    ((Test.ribbon l).map (Test.width l β δ)).sum = β := by
  simp [Test.ribbon,Test.width,Function.comp_def]

theorem all_times [DecidableEq T] (l : List T) (hl : l.Nodup) (ha : ∀ v, v ∈ l)
    {β δ : ℝ} (hb : l.length*δ ≤ β) (hd : 0 ≤ δ)
    (F : J → Test.Tag T → Sq I) (f : J → T) (b : ℝ)
    (hc : ∀ i v, Leads (F i v) (if v = some (f i) then b else 0)) (p : Fock J) :
    Estimate H β (Real.exp (Fintype.card J * b)) (jets (Test.evolve H l β δ) o F
      (Test.ribbon l) p) := by
  have h := budget H o (Test.ribbon l) _ (Test.legal l hb hd) hc p
  have h₁ (i : J) := single_fee _ (Test.ticks l hl) (some (f i)) (by simp [Test.ribbon,ha]) b
  simp only [time_total,pay,h₁,sum_const,card_univ,nsmul_eq_mul] at h
  exact h

end Word
end HHM
