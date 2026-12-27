module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Matrix.Spectrum

/-! Number basis definitions. The initial index j is the input.
Throughout this project U=1 and g²=ω, hence atomic single cost 1/2. -/
@[expose] public section
noncomputable section
open Real
namespace HHM

def pol (r : ℝ) : ℕ → ℕ → ℝ
  | 0, n => r^n
  | j+1, n => (n : ℝ) * pol r j (n-1) - r * pol r j n

/-- Matrix elements ⟨n|exp(r(b†−b))|j⟩, no upper limit on either index. -/
def shift (r : ℝ) (j n : ℕ) : ℝ :=
  pol r j n * exp (-(r^2)/2) / (√(j.factorial : ℝ) * √(n.factorial : ℝ))

/-- Bare pair in the displaced representation, from double to empty. -/
def undress (r : ℝ) (j k : ℕ) : ℝ := ∑' n, shift (-r) j n * shift r k n

/-- The two signs of the charge before an electron has left each end. -/
def amp (r : ℝ) (p : ℕ × ℕ) := shift r 0 p.1 * shift (-r) 0 p.2

def propagation (ω r s : ℝ) (p : ℕ × ℕ) :=
  amp r p * amp s p / (1 + ω * (p.1 + (p.2 : ℝ)))

def transfer (ω r : ℝ) := ∑' p, propagation ω r (-r) p

def backtrack (ω r : ℝ) := ∑' p, propagation ω r r p

def ratio (ω r : ℝ) := backtrack ω r / transfer ω r

def timePair (ω r u : ℝ) := exp (-u/2 - r^2 * (1 + exp (-ω*u)))

end HHM
