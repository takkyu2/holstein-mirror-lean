module

public import Plaquette.FluxSign
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Real one-electron hoppings before the Peierls substitution. The two
integers n,d in Grid n d mean dimension and L/2 - 1, respectively. -/
@[expose] public section
noncomputable section
open Finset Plaquette.Crystal

namespace HHM

variable {n d m : ℕ}

/-- Include the small channels even when measuring the symmetric pair. -/
def channel (ξ : ℝ) (a b : Fin m) : ℝ := 1 + if a = b then ξ else 0

def inside (t γ : ℝ) (x : Grid n d) (a b : Fin m) : ℝ :=
  if a = b then 0 else paint x * t * Real.sqrt (γ / m)

def link (t ξ : ℝ) (i : Fin n) (x : Grid n d) (a b : Fin m) : ℝ :=
  direction i x * channel ξ a b * t / Real.sqrt m

def faceSign (i : Fin n) (j : Fin (d+1)) (y : Slice i d) : ℝ :=
  (-1:ℝ)^j.val * s i y

def faceL (i : Fin n) (o : Cycle d) (j : Fin (d+1)) (y : Slice i d) :=
  cell i (ahead o j) y

def faceR (i : Fin n) (o : Cycle d) (j : Fin (d+1)) (y : Slice i d) :=
  cell i (back o j) y

def faceAmp (t ξ : ℝ) (a b : Fin m) := channel ξ a b * t / Real.sqrt m

end HHM
