module

public import Mirror.Modes
public import Mirror.Geometry
public import Plaquette.TwoHalves
public import Plaquette.SignedAngle

/-! The finite sections of the Hubbard–Holstein Hamiltonian in the displaced number basis. One
oscillator per site. The cutoff follows the displacement. The onsite
pair uses the full intermediate sum even in a finite section. -/
@[expose] public section
noncomputable section
open Finset Matrix Plaquette Plaquette.Tensor Plaquette.Crystal
open scoped Kronecker
namespace HHM

abbrev Ph (K : ℕ) := Fin (K+1)
abbrev Spin (I : Type) := I × Bool
abbrev Baths (I : Type) (K : ℕ) := I → Ph K
abbrev States (I : Type) (K : ℕ) := Fock (Spin I) × Baths I K
abbrev Site (n d m : ℕ) := Grid n d × Fin m

def displacement (K : ℕ) (r : ℝ) : Sq (Ph K) :=
  Matrix.of fun n j => shift r j n

def bareShift (K : ℕ) (r : ℝ) : Sq (Ph K) :=
  Matrix.of fun n j => undress r j n

def levelOp (K : ℕ) : Sq (Ph K) := diagonal fun n => (n.val:ℝ)

variable {I : Type} [Fintype I] [DecidableEq I]

def localPh {K : ℕ} (x : I) (A : Sq (Ph K)) : Sq (Baths I K) :=
  Matrix.of fun z w => if ∀ y, y ≠ x → z y = w y then A (z x) (w x) else 0

def oscillator (K : ℕ) (x : I) : Sq (States I K) :=
  (1 : Op (Spin I)) ⊗ₖ localPh x (levelOp K)

def oddSite (K : ℕ) (x : I) : Sq (States I K) :=
  (Mirror.hub (x,false) (x,true)) ⊗ₖ (1 : Sq (Baths I K))

def charge (K : ℕ) (x : I) : Sq (States I K) :=
  (number (x,false) + number (x,true) - 1) ⊗ₖ (1 : Sq (Baths I K))

def createW (K : ℕ) (r : ℝ) (x : I) (q : Bool) : Sq (States I K) :=
  create order (x,q) ⊗ₖ localPh x (displacement K r)

/-- dₓ = cₓ↓ cₓ↑ in the original basis, compressed *after* multiplying. -/
def pair (K : ℕ) (r : ℝ) (x : I) : Sq (States I K) :=
  (create order (x,false) * create order (x,true))ᵀ ⊗ₖ localPh x (bareShift K r)

def siteHam (K : ℕ) (ω : ℝ) (x : I) :=
  ω • oscillator K x + (1/2:ℝ) • oddSite K x

def move (K : ℕ) (r : ℝ) (x y : I) : Sq (States I K) :=
  ∑ σ, createW K r y σ * (createW K r x σ)ᵀ

def bond (K : ℕ) (r : ℝ) (x y : I) : Sq (States I K) :=
  move K r x y + move K r y x

def totalCharge (K : ℕ) (I : Type) [Fintype I] [DecidableEq I] : Sq (States I K) :=
  ∑ x, charge K x

def thermalAvg {A : Type} [Fintype A] [DecidableEq A] (H : Sq A) (β : ℝ) (B : Sq A) :=
  (NormedSpace.exp ((-β) • H) * B).trace / (NormedSpace.exp ((-β) • H)).trace

variable {n d m : ℕ}

def localSum (m K : ℕ) (ω r t γ : ℝ) (x : Grid n d) : Sq (States (Site n d m) K) :=
  ∑ a, (siteHam K ω (x,a) -
    ∑ b, (inside t γ x a b / 2) • bond K r (x,a) (x,b))

def directed (m K : ℕ) (r t ξ : ℝ) (i : Fin n) (x : Grid n d) : Sq (States (Site n d m) K) :=
  ∑ a, ∑ b, link t ξ i x a b • move K r (x,a) (step i x,b)

def links (m K : ℕ) (r t ξ : ℝ) (i : Fin n) (x : Grid n d) : Sq (States (Site n d m) K) :=
  ∑ a, ∑ b, link t ξ i x a b • bond K r (x,a) (step i x,b)

/-- Zero field, μ=0, additive shift 3/4 per physical site. -/
def ham (n d m K : ℕ) (ω r t γ ξ : ℝ) : Sq (States (Site n d m) K) :=
  (∑ x, localSum m K ω r t γ x) - ∑ i, ∑ x, links m K r t ξ i x

def chargedHop {B : Type} (M : Sq B) (α : ℝ) : CM B :=
  Complex.exp (↑(α/2)*Complex.I) • liftR M +
    Complex.exp (↑(-α/2)*Complex.I) • liftR Mᵀ

def peierls (m K : ℕ) (ω r t γ ξ : ℝ) (A : Fin n → Grid n d → ℝ) :
    CM (States (Site n d m) K) :=
  liftR (∑ x, localSum m K ω r t γ x) -
    ∑ i, ∑ x, chargedHop (directed m K r t ξ i x) (A i x)

def cellPair (m K : ℕ) (r : ℝ) (x : Grid n d) : Sq (States (Site n d m) K) :=
  (m:ℝ)⁻¹ • ∑ a, pair K r (x,a)

def meanPair (n d m K : ℕ) (r : ℝ) : Sq (States (Site n d m) K) :=
  (Fintype.card (Grid n d):ℝ)⁻¹ • ∑ x, cellPair m K r x

end HHM
