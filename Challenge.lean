module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Bare pair order, stiffness and gaps on periodic Hubbard–Holstein lattices

The signed hopping, grand canonical ensemble and all limiting observables
are defined here using only Mathlib. The four examples share U = 1, μ = 0
and g² = ω. The phonons are quantum oscillators with no upper energy cutoff.
The independent target at the end fixes all parameters before the limits.
-/

@[expose] public section
noncomputable section
open Matrix Finset Filter Topology MeasureTheory
open scoped Kronecker Matrix.Norms.L2Operator
namespace Mirror
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

/-! ## One oscillator and the virtual pair transfer -/

def pol (r : ℝ) : ℕ → ℕ → ℝ
  | 0, n => r^n
  | j+1, n => (n : ℝ) * pol r j (n-1) - r * pol r j n
/-- Matrix element ⟨n|W(r)|j⟩. The recursion generates a displaced number basis. -/
def shift (r : ℝ) (j n : ℕ) : ℝ :=
  pol r j n * Real.exp (-(r^2)/2) / (Real.sqrt (j.factorial : ℝ) * Real.sqrt (n.factorial : ℝ))
/-- Bare pair from double to empty, with the entire intermediate sum. -/
def undress (r : ℝ) (j k : ℕ) : ℝ := ∑' n, shift (-r) j n * shift r k n
def amp (r : ℝ) (p : ℕ × ℕ) := shift r 0 p.1 * shift (-r) 0 p.2
def propagation (ω r s : ℝ) (p : ℕ × ℕ) :=
  amp r p * amp s p / (1 + ω * (p.1 + (p.2 : ℝ)))
def transfer (ω r : ℝ) := ∑' p, propagation ω r (-r) p
def backtrack (ω r : ℝ) := ∑' p, propagation ω r r p
def ratio (ω r : ℝ) := backtrack ω r / transfer ω r

def J (ω r t : ℝ) := transfer ω r * t^2

/-- Eigenvalue equation in the original number basis, including the repulsion,
linear coupling and a common additive shift of 3/4 per site. -/
def Atomic (ω g r : ℝ) : Prop :=
  0 < ω ∧ 0 < g ∧ g^2 = ω ∧ r = g/ω ∧
  (∀ u v : ℝ, u^2 = u → v^2 = v → ∀ j n : ℕ,
    let q := u + v - 1
    let w := shift (-r*q) j
    ((u-1/2)*(v-1/2) + ω*n + 3/4)*w n +
      g*q*(Real.sqrt (↑(n+1):ℝ)*w (n+1) + Real.sqrt (n:ℝ)*w (n-1)) =
      (ω*j + (u+v-2*u*v)/2)*w n) ∧
  (∀ j k, HasSum (fun n => shift (-r) j n * shift r k n) (undress r j k)) ∧
  undress r 0 0 = Real.exp (-2*r^2) ∧
  (∀ s, Summable (propagation ω r s) ∧
    ∑' p, propagation ω r s p =
      ∫ u in Set.Ioi (0:ℝ), Real.exp (-u - r^2 - s^2 + 2*r*s*Real.exp (-ω*u))) ∧
  0 < transfer ω r ∧ 1 < ratio ω r

def Oscillators : Prop :=
  (∀ r : ℝ, ∀ j k : ℕ,
    shift r j k = shift (-r) k j ∧
    shift 0 j k = (if j = k then 1 else 0) ∧
    HasSum (fun n => shift r j n * shift r k n) (if j = k then 1 else 0) ∧
    HasSum (fun n => shift r n j * shift r n k) (if j = k then 1 else 0)) ∧
  Atomic 1024 32 (1/32) ∧ Atomic 1 1 1 ∧
  0.996 < transfer 1024 (1/32) ∧ ratio 1024 (1/32) < 1.01 ∧
  transfer 1 1 = Real.exp (-2) * (1 - Real.exp (-2)) / 2 ∧
  backtrack 1 1 = (1 - Real.exp (-2)) / 2 ∧
  ratio 1 1 = Real.exp 2 ∧ ratio 1 1 < 8

/-! ## Periodic geometry and the two sides of every cut

The spatial dimension is n. For even d ≥ 2 the period L = 2(d+1) is
congruent to 2 modulo 4. Each cell contains m spinful electron sites.
-/

abbrev Cycle (d : ℕ) := ZMod (2*(d+1))
abbrev Grid (n d : ℕ) := Fin n → Cycle d
abbrev Point (n : ℕ) := Fin n → ℤ
abbrev Site (n d m : ℕ) := Grid n d × Fin m
abbrev Trans {n : ℕ} (a : Fin n) := {i : Fin n // i ≠ a}
abbrev Slice {n : ℕ} (a : Fin n) (d : ℕ) := Trans a → Cycle d
abbrev Field (n d : ℕ) := Fin n → Grid n d → ℝ
variable {n d m : ℕ}

def red (d : ℕ) (z : Point n) : Grid n d := fun i => z i
def step {I : Type} [DecidableEq I] (i : I) (x : I → Cycle d) (j : I) :=
  if j = i then x j + 1 else x j

def symbol (l : ℕ) (x : Grid n d) := ∏ i, if i.val < l then (-1:ℝ)^(x i).val else 1
def paint (x : Grid n d) := symbol n x
def direction (a : Fin n) (x : Grid n d) := symbol a.val x

def channel (ξ : ℝ) (a b : Fin m) : ℝ := 1 + if a = b then ξ else 0
def inside (t γ : ℝ) (x : Grid n d) (a b : Fin m) : ℝ :=
  if a = b then 0 else paint x * t * Real.sqrt (γ / m)
def link (t ξ : ℝ) (i : Fin n) (x : Grid n d) (a b : Fin m) : ℝ :=
  direction i x * channel ξ a b * t / Real.sqrt m

def cell (i : Fin n) (z : Cycle d) (t : Slice i d) : Grid n d :=
  (Equiv.piSplitAt i (fun _ => Cycle d)).symm (z,t)
def faceSign (i : Fin n) (j : Fin (d+1)) (y : Slice i d) : ℝ :=
  (-1:ℝ)^j.val * direction i (cell i 0 y)
def faceL (i : Fin n) (o : Cycle d) (j : Fin (d+1)) (y : Slice i d) :=
  cell i (o+(j.val:Cycle d)) y
def faceR (i : Fin n) (o : Cycle d) (j : Fin (d+1)) (y : Slice i d) :=
  cell i (o-1-(j.val:Cycle d)) y
def faceAmp (t ξ : ℝ) (a b : Fin m) := channel ξ a b * t / Real.sqrt m

abbrev Triangle (m : ℕ) := {ab : Fin m × Fin m // ab.1 < ab.2}
abbrev Arc (n d m : ℕ) := (Grid n d × Triangle m) ⊕ (Fin n × Grid n d × Fin m × Fin m)
def src : Arc n d m → Site n d m
  | .inl (x,p) => (x,p.1.1)
  | .inr (_,x,a,_) => (x,a)
def dst : Arc n d m → Site n d m
  | .inl (x,p) => (x,p.1.2)
  | .inr (i,x,_,b) => (step i x,b)
def strength (γ ξ : ℝ) : Arc n d m → ℝ
  | .inl (x,p) => inside 1 γ x p.val.1 p.val.2
  | .inr (i,x,a,b) => link 1 ξ i x a b

def rowSum (γ ξ t : ℝ) (i : Site n d m) :=
  ∑ e ∈ univ.filter (fun e : Arc n d m => i = src e ∨ i = dst e), |t*strength γ ξ e|

def Geometry (n d m : ℕ) (t γ ξ : ℝ) : Prop :=
  (∀ e : Arc n d m, src e ≠ dst e) ∧
  Function.Injective (fun e : Arc n d m => ({src e,dst e} : Finset _)) ∧
  (∀ i k : Fin n, i ≠ k → ∀ x : Grid n d,
    direction i x * direction k (step i x) * direction i (step k x) * direction k x = -1) ∧
  (∀ v : Fin m → ℝ, v ≠ 0 → 0 < ∑ a, ∑ b, v a * faceAmp t ξ a b * v b) ∧
  ∀ (i : Fin n) (o : Cycle d) (y : Slice i d) (a b : Fin m),
    (∀ j, -(faceSign i j y * faceSign i j y) * inside t γ (faceL i o j y) a b =
      inside t γ (faceR i o j y) b a) ∧
    (∀ j (k : Trans i), -(faceSign i j y * faceSign i j (step k y)) *
      link t ξ k.val (faceL i o j y) a b = link t ξ k.val (faceR i o j y) a b) ∧
    (∀ l : Fin d, -(faceSign i l.castSucc y * faceSign i l.succ y) *
      link t ξ i (faceL i o l.castSucc y) a b = link t ξ i (faceR i o l.succ y) b a) ∧
    (step i (faceR i o 0 y) = faceL i o 0 y ∧
      link t ξ i (faceR i o 0 y) b a = faceSign i 0 y * faceAmp t ξ a b) ∧
    (step i (faceL i o (Fin.last d) y) = faceR i o (Fin.last d) y ∧
      link t ξ i (faceL i o (Fin.last d) y) a b = faceSign i (Fin.last d) y * faceAmp t ξ a b)

/-! ## CAR matrices, displaced oscillator basis and the Peierls field -/

abbrev Sq (I : Type) := Matrix I I ℝ
abbrev CM (I : Type) := Matrix I I ℂ
abbrev Fock (ι : Type) := Finset ι
abbrev Op (ι : Type) := Matrix (Fock ι) (Fock ι) ℝ
abbrev Ph (K : ℕ) := Fin (K+1)
abbrev Spin (I : Type) := I × Bool
abbrev Baths (I : Type) (K : ℕ) := I → Ph K
abbrev States (I : Type) (K : ℕ) := Fock (Spin I) × Baths I K
abbrev Basis (I : Type) := Fock (Spin I) × (I → ℕ)
variable {I : Type}

def order [Fintype I] (i : I) : ℕ := (Fintype.equivFin I i).val
def signAt (o : I → ℕ) (i : I) (s : Fock I) : ℝ :=
  (-1 : ℝ) ^ (s.filter fun j => o j < o i).card
variable [Fintype I] [DecidableEq I]
def create (o : I → ℕ) (i : I) : Op I := Matrix.of fun s t =>
  if i ∉ t ∧ s = insert i t then signAt o i t else 0
def number (i : I) : Op I :=
  diagonal fun s => if i ∈ s then (1 : ℝ) else 0

def hub (i j : I) := number i + number j - (2:ℝ) • (number i * number j)

def CAR : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (i j : X),
    create order i * (create order i)ᵀ = number i ∧
    create order i * create order j + create order j * create order i = 0 ∧
    (create order i)ᵀ * create order j + create order j * (create order i)ᵀ =
      if i = j then 1 else 0

def displacement (K : ℕ) (r : ℝ) : Sq (Ph K) :=
  Matrix.of fun n j => shift r j n
def bareShift (K : ℕ) (r : ℝ) : Sq (Ph K) :=
  Matrix.of fun n j => undress r j n
def levelOp (K : ℕ) : Sq (Ph K) := diagonal fun n => (n.val:ℝ)
def localPh {K : ℕ} (x : I) (A : Sq (Ph K)) : Sq (Baths I K) :=
  Matrix.of fun z w => if ∀ y, y ≠ x → z y = w y then A (z x) (w x) else 0
def oscillator (K : ℕ) (x : I) : Sq (States I K) :=
  (1 : Op (Spin I)) ⊗ₖ localPh x (levelOp K)
def oddSite (K : ℕ) (x : I) : Sq (States I K) :=
  (hub (x,false) (x,true)) ⊗ₖ (1 : Sq (Baths I K))
def charge (K : ℕ) (x : I) : Sq (States I K) :=
  (number (x,false) + number (x,true) - 1) ⊗ₖ (1 : Sq (Baths I K))
def createW (K : ℕ) (r : ℝ) (x : I) (q : Bool) : Sq (States I K) :=
  create order (x,q) ⊗ₖ localPh x (displacement K r)
/-- The measured operator is c↓ c↑ in the physical basis. -/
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
def liftR (A : Matrix I I ℝ) : CM I := A.map Complex.ofReal
def dbl (A : CM I) : Matrix (I × Bool) (I × Bool) ℝ :=
  Matrix.of fun i j => if i.2 = j.2 then (A i.1 j.1).re
    else if i.2 then (A i.1 j.1).im else -(A i.1 j.1).im

/-- The factor 1/2 counts each intracellular edge once. -/
def localSum (m K : ℕ) (ω r t γ : ℝ) (x : Grid n d) : Sq (States (Site n d m) K) :=
  ∑ a, (siteHam K ω (x,a) -
    ∑ b, (inside t γ x a b / 2) • bond K r (x,a) (x,b))
def directed (m K : ℕ) (r t ξ : ℝ) (i : Fin n) (x : Grid n d) : Sq (States (Site n d m) K) :=
  ∑ a, ∑ b, link t ξ i x a b • move K r (x,a) (step i x,b)
def links (m K : ℕ) (r t ξ : ℝ) (i : Fin n) (x : Grid n d) : Sq (States (Site n d m) K) :=
  ∑ a, ∑ b, link t ξ i x a b • bond K r (x,a) (step i x,b)
/-- Zero field at μ = 0. The atom is shifted by 3/4 per site. -/
def ham (n d m K : ℕ) (ω r t γ ξ : ℝ) : Sq (States (Site n d m) K) :=
  (∑ x, localSum m K ω r t γ x) - ∑ i, ∑ x, links m K r t ξ i x
/-- The link phase is measured in pair units. -/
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

def side (d : ℕ) : ℝ := 2*((d:ℝ)+1)
def axis (a : Fin n) (f : Grid n d → ℝ) (i : Fin n) (x : Grid n d) : ℝ :=
  if i = a then f x else 0
def seam (a : Fin n) (d : ℕ) := axis a (fun y : Grid n d => if y a = 0-1 then 1 else 0)

/-! ## Removing the cutoff

Compress the Hamiltonian in the displaced number basis, then let K grow
at fixed box, temperature, field and real time. The conclusions below
include convergence for every use of limUnder. The field trace uses the
usual real representation of a complex matrix, with twice the trace.
-/

def traceZ (A : CM I) (β : ℝ) := (NormedSpace.exp (β • -A)).trace.re

def part (m : ℕ) (ω r t γ ξ β : ℝ) (A : Field n d) :=
  limUnder atTop (fun K => traceZ (peierls m K ω r t γ ξ A) β)

def free (m : ℕ) (ω r t γ ξ β : ℝ) (A : Field n d) (s : ℝ) :=
  -Real.log (part m ω r t γ ξ β (s • A))/β

def curvature (f : ℝ → ℝ) := deriv (deriv f) 0

def winding (a : Fin 3) (d m : ℕ) (ω r t γ ξ β : ℝ) :=
  curvature (free m ω r t γ ξ β (seam a d)) / side d

def cutDensity (d m K : ℕ) (ω r t γ ξ β : ℝ) :=
  thermalAvg (ham 3 d m K ω r t γ ξ) β ((meanPair 3 d m K r)ᵀ * meanPair 3 d m K r)

def cutPair (d K : ℕ) (ω r t γ ξ β : ℝ) (a b : Fin m) (z : Point n) :=
  thermalAvg (ham n d m K ω r t γ ξ) β ((pair K r (0,a))ᵀ * pair K r (red d z,b))

def correlation (d : ℕ) (ω r t γ ξ β : ℝ) (a b : Fin m) (z : Point n) :=
  limUnder atTop (fun K => cutPair d K ω r t γ ξ β a b z)

def loc (K : ℕ) (v : States I K) : Basis I := (v.1,fun x => (v.2 x).val)

abbrev HS (Ω : Type) := lp (fun _ : Ω × Ω => ℝ) 2

def padded {Ω : Type} [DecidableEq Ω] (e : I → Ω) (A : Sq I) : HS Ω :=
  ∑ i, ∑ j, lp.single 2 (e i,e j) (A i j)

/-- Full heat kernel. The equalities at every fixed finite block specify
its generator directly on the number basis. -/
def HeatLaw {M : ℕ → Type} [∀ K, Fintype (M K)] [∀ K, DecidableEq (M K)]
    {Ω : Type} [DecidableEq Ω] (e : ∀ K, M K → Ω) (H : ∀ K, Sq (M K))
    (Z : ℝ → ℝ) : Prop :=
  ∃ U : ℝ → HS Ω,
    (∀ s, 0 < s →
      Tendsto (fun K => padded (e K) (NormedSpace.exp ((-s) • H K))) atTop (𝓝 (U s)) ∧
      HasSum (fun i => U s (i,i)) (Z s) ∧ Z s = ‖U (s/2)‖^2 ∧ 0 < Z s) ∧
    (∀ s t, 0 < s → 0 < t → ∀ i j,
      HasSum (fun k => U s (i,k)*U t (k,j)) (U (s+t) (i,j))) ∧
    (∀ K (x y : M K),
      Tendsto (fun s => (U s (e K x,e K y) - (if x = y then 1 else 0))/s)
        (𝓝[>] 0) (𝓝 (-(H K x y))))

def Gibbs (n d m : ℕ) (ω r t γ ξ : ℝ) : Prop :=
  (∀ K, peierls m K ω r t γ ξ (0 : Field n d) = liftR (ham n d m K ω r t γ ξ)) ∧
  HeatLaw (Ω:=Basis (Site n d m)) loc (fun K => ham n d m K ω r t γ ξ)
    (fun β => part m ω r t γ ξ β (0 : Field n d)) ∧
  (∀ A : Field n d,
    HeatLaw (Ω:=Basis (Site n d m) × Bool) (fun K x => (loc K x.1,x.2))
      (fun K => dbl (peierls m K ω r t γ ξ A)) (fun β => 2*part m ω r t γ ξ β A)) ∧
  ∀ β, 0 < β →
    (∀ A : Field n d,
      Tendsto (fun K => traceZ (peierls m K ω r t γ ξ A) β) atTop (𝓝 (part m ω r t γ ξ β A)) ∧
      0 < part m ω r t γ ξ β A ∧ ContDiff ℝ ⊤ (free m ω r t γ ξ β A)) ∧
    Tendsto (fun K => thermalAvg (ham n d m K ω r t γ ξ) β (totalCharge K (Site n d m)))
      atTop (𝓝 0) ∧
    ∀ (a b : Fin m) (z : Point n),
      Tendsto (fun K => cutPair d K ω r t γ ξ β a b z)
        atTop (𝓝 (correlation d ω r t γ ξ β a b z))

/-! ## Positive temperature, in three dimensions only -/

def Warm (m : ℕ) (ω r γ c : ℝ) : Prop :=
  ∀ ξ t : ℝ, 0 < ξ → ξ ≤ 10^(-16:ℤ) → 0 < t → t ≤ 10^(-50:ℤ) →
  ∀ β, 100 ≤ β * J ω r t → 0 < β ∧
  ∀ d : ℕ, 2 ≤ d → Even d →
    (∃ ρ, c ≤ ρ ∧ Tendsto (fun K => cutDensity d m K ω r t γ ξ β) atTop (𝓝 ρ)) ∧
    (β ≤ side d → ∀ a : Fin 3,
      10^(-34:ℤ)*m*J ω r t ≤ winding a d m ω r t γ ξ β ∧
      ∀ f : Grid 3 d → ℝ, (∀ x, f (step a x) = f x) →
        (∑ x, f x ^ 2) * winding a d m ω r t γ ξ β ≤
          curvature (free m ω r t γ ξ β (axis a f)))

/-! ## Current commutators and the joint local limit

Use e^{isH} for real time. The current and stress are the first and
second field derivatives at zero. For a positive Abel rate, sum over
displacements in the infinite lattice. Take the rate to zero before
the transverse wave number. All proper joint limit filters are allowed.
-/

def current (m K : ℕ) (r t ξ : ℝ) (j : Fin n) (x : Grid n d) :=
  let D := directed m K r t ξ j x
  Complex.I • liftR ((1/2:ℝ) • (Dᵀ-D))
def stress (m K : ℕ) (r t ξ : ℝ) (j : Fin n) (x : Grid n d) :=
  (1/4:ℝ) • links m K r t ξ j x

def wave (H : Sq I) (s : ℝ) := NormedSpace.exp (s • (Complex.I • liftR H))
def evolve (H : Sq I) (s : ℝ) (A : CM I) := wave H s * A * wave H (-s)
def commutator (H : Sq I) (β s : ℝ) (A B : CM I) :=
  let U := NormedSpace.exp ((-β) • H)
  let X := evolve H s A
  ((liftR U * (B*X - X*B)).trace / (U.trace:ℂ)).im

def cutTime (d m K : ℕ) (ω r t γ ξ β : ℝ) (i j : Fin n) (z : Point n) (s : ℝ) :=
  commutator (ham n d m K ω r t γ ξ) β s
    (current m K r t ξ i (red d z)) (current m K r t ξ j 0)

def cutStress (d m K : ℕ) (ω r t γ ξ β : ℝ) (j : Fin n) :=
  thermalAvg (ham n d m K ω r t γ ξ) β (stress m K r t ξ j 0)

def localTime (d m : ℕ) (ω r t γ ξ β : ℝ) (i j : Fin n) (z : Point n) (s : ℝ) :=
  limUnder atTop (fun K => cutTime d m K ω r t γ ξ β i j z s)

def localStress (d m : ℕ) (ω r t γ ξ β : ℝ) (j : Fin n) :=
  limUnder atTop (fun K => cutStress d m K ω r t γ ξ β j)

def Normalization (n d m : ℕ) (r t ξ : ℝ) : Prop :=
  ∀ K (j : Fin n) (x : Grid n d),
    let U := fun s => -chargedHop (directed m K r t ξ j x) s
    HasDerivAt U (current m K r t ξ j x) 0 ∧
      HasDerivAt (deriv U) (liftR (stress m K r t ξ j x)) 0

def Dynamics (n d m : ℕ) (ω r t γ ξ : ℝ) : Prop :=
  ∀ β, 0 < β →
    (∀ j : Fin n, Tendsto (fun K => cutStress d m K ω r t γ ξ β j)
      atTop (𝓝 (localStress d m ω r t γ ξ β j))) ∧
    ∀ (i j : Fin n) (z : Point n) s,
      Tendsto (fun K => cutTime d m K ω r t γ ξ β i j z s)
        atTop (𝓝 (localTime d m ω r t γ ξ β i j z s))

abbrev Space (n : ℕ) := Fin n → Fin n → Point n → ℝ → ℝ
abbrev Data (n m : ℕ) := Fin m → Fin m → Point n → ℝ
variable {ι : Type}

def Joint (f : Filter ι) (D : ι → ℕ) (b : ι → ℝ) :=
  f.NeBot ∧ Tendsto D f atTop ∧ Tendsto b f atTop ∧ ∀ᶠ i in f, Even (D i)

def PairLimit (ω r t γ ξ : ℝ) (f : Filter ι) (D : ι → ℕ) (b : ι → ℝ)
    (a v : Fin m) (u : Point n → ℝ) :=
  ∀ z, z ≠ 0 → Tendsto (fun j => correlation (D j) ω r t γ ξ (b j) a v z) f (𝓝 (u z))

def Samples (m : ℕ) (ω r t γ ξ : ℝ) (f : Filter ι) (D : ι → ℕ) (b : ι → ℝ)
    (T : Fin n → ℝ) (L : Space n) :=
  (∀ j, Tendsto (fun i => localStress (D i) m ω r t γ ξ (b i) j) f (𝓝 (T j))) ∧
  ∀ j k z s, Tendsto (fun i => localTime (D i) m ω r t γ ξ (b i) j k z s) f (𝓝 (L j k z s))

def phase (i : Fin n) (p : ℝ) (z : Point n) := Real.cos (p * z i)
def kernel (T : Fin n → ℝ) (L : Space n) (i j : Fin n) (p η : ℝ) :=
  T j - ∫ s in Set.Ioi (0:ℝ), Real.exp (-η*s) * ∑' z, phase i p z * L j j z s
def static (T : Fin n → ℝ) (L : Space n) (i j : Fin n) (p : ℝ) :=
  sInf (kernel T L i j p '' Set.Ioi 0)

def StaticLaw (T : Fin n → ℝ) (L : Space n) (c : ℝ) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    (∀ p s, Summable (fun z => phase i p z * L j j z s)) ∧
    (∀ p η, 0 < η →
      let w := fun z (s : ℝ) => Real.exp (-η*s) * (phase i p z * L j j z s)
      (∀ z, IntegrableOn (w z) (Set.Ioi 0)) ∧
      Summable (fun z => ∫ s in Set.Ioi (0:ℝ), ‖w z s‖) ∧
      c ≤ kernel T L i j 0 η ∧ kernel T L i j 0 η ≤ kernel T L i j p η) ∧
    (∀ p, Tendsto (kernel T L i j p) (𝓝[>] 0) (𝓝 (static T L i j p))) ∧
    Tendsto (static T L i j) (𝓝 0) (𝓝 (static T L i j 0)) ∧
    (∀ p, c ≤ static T L i j p)

/-- cofinite means escaping every finite set of lattice sites, in every direction. -/
def Cold (n m : ℕ) (ω r t γ ξ : ℝ) : Prop :=
  ∀ (X : Type) (f : Filter X) (D : X → ℕ) (b : X → ℝ), Joint f D b →
    (∃ g ≤ f, Joint g D b ∧ ∃ (C : Data n m) (T : Fin n → ℝ) (L : Space n),
      (∀ a v, PairLimit ω r t γ ξ g D b a v (C a v)) ∧ Samples m ω r t γ ξ g D b T L) ∧
    (∀ (a v : Fin m) (u : Point n → ℝ), PairLimit ω r t γ ξ f D b a v u →
      ∃ c, 0.006 * Real.exp (-4*r^2) ≤ c ∧ Tendsto u cofinite (𝓝 c)) ∧
    ∀ (T : Fin n → ℝ) (L : Space n), Samples m ω r t γ ξ f D b T L →
      StaticLaw T L (10^(-8:ℤ)*(m*J ω r t))

/-! ## Full real time and full traces

The Hilbert space of kernels is a direct sum of copies of Fock space.
Every operator acts on the first index. In the group law C+iS denotes
the complex linear extension, with norm tested on all inputs u+iv.
-/

abbrev Action (Ω : Type) := HS Ω →L[ℝ] HS Ω

def onBlock {Ω : Type} [DecidableEq Ω] (e : I → Ω) (A : Sq I) (u : HS Ω) :=
  padded e (A * Matrix.of fun i j => u (e i,e j))

section
variable {M : ℕ → Type} [∀ K, Fintype (M K)] [∀ K, DecidableEq (M K)]
    {Ω : Type} [DecidableEq Ω] (e : ∀ K, M K → Ω)

def Strong (A : ∀ K, Sq (M K)) (X : Action Ω) :=
  ∀ u : HS Ω, Tendsto (fun K => onBlock (e K) (A K) u) atTop (𝓝 (X u))

def GroupLaw (H : ∀ K, Sq (M K)) (C S : ℝ → Action Ω) : Prop :=
  (∀ s, Strong e (fun K => (wave (H K) s).map Complex.re) (C s) ∧
        Strong e (fun K => (wave (H K) s).map Complex.im) (S s)) ∧
  (∀ u, C 0 u = u ∧ S 0 u = 0) ∧
  (∀ s t u, C (s+t) u = C s (C t u) - S s (S t u) ∧
            S (s+t) u = S s (C t u) + C s (S t u)) ∧
  (∀ s u v, ‖C s u - S s v‖^2 + ‖S s u + C s v‖^2 = ‖u‖^2 + ‖v‖^2) ∧
  (∀ u, Continuous (fun s => C s u) ∧ Continuous (fun s => S s u)) ∧
  ∀ K (A : Sq (M K)),
    let u := padded (e K) A
    ∃ v, Tendsto (fun l => onBlock (e l) (H l) u) atTop (𝓝 v) ∧
      HasDerivAt (fun s => C s u) 0 0 ∧ HasDerivAt (fun s => S s u) v 0

end

def FullLaw (n d m : ℕ) (ω r t γ ξ : ℝ) : Prop :=
  let H := fun K => ham n d m K ω r t γ ξ
  let Ω := Basis (Site n d m)
  ∃ (C S : ℝ → Action Ω) (Q P : Action Ω) (D : Site n d m → Action Ω)
    (X Y : Fin n → Grid n d → Action Ω),
    GroupLaw loc H C S ∧
    Strong loc (fun K => totalCharge K (Site n d m)) Q ∧
    Strong loc (fun K => meanPair n d m K r) P ∧
    (∀ x, Strong loc (fun K => pair K r x) (D x)) ∧
    (∀ i x, Strong loc (fun K => (current m K r t ξ i x).map Complex.im) (X i x) ∧
      Strong loc (fun K => stress m K r t ξ i x) (Y i x)) ∧
    ∀ β, 0 < β →
      let Z := part m ω r t γ ξ β (0 : Field n d)
      ∃ G : HS Ω,
        Tendsto (fun K => padded (loc K) (NormedSpace.exp ((-(β/2)) • H K))) atTop (𝓝 G) ∧
        Z = ‖G‖^2 ∧ 0 < Z ∧ inner ℝ G (Q G) / Z = 0 ∧
        Tendsto (fun K => thermalAvg (H K) β ((meanPair n d m K r)ᵀ * meanPair n d m K r))
          atTop (𝓝 (‖P G‖^2/Z)) ∧
        (∀ (a b : Fin m) (z : Point n), correlation d ω r t γ ξ β a b z = inner ℝ (D (0,a) G) (D (red d z,b) G) / Z) ∧
        (∀ j, localStress d m ω r t γ ξ β j = inner ℝ G (Y j 0 G) / Z) ∧
        (∀ i j z s,
          let F : HS Ω → HS Ω := fun u => C s (X i (red d z) (S s u)) - S s (X i (red d z) (C s u))
          localTime d m ω r t γ ξ β i j z s = inner ℝ G (X j 0 (F G) - F (X j 0 G)) / Z) ∧
        ∀ (j : Fin n) (s : ℝ),
          part m ω r t γ ξ β (s • axis j (fun _ : Grid n d => 1)) =
          part m ω r t γ ξ β ((side d*s) • seam j d)


/-! ## Spin sectors and the spectral bottom

A complex trial vector consists of two real columns. We allow arbitrary
sequences of finite-support trials of asymptotic norm one. This tests
every finite section and the closed form. The ground state itself must
be a single normalized vector on the full countable basis.
-/

def magnetization {K : ℕ} (x : States I K) : ℝ :=
  ∑ z ∈ x.1, if z.2 then -1 else 1

def ladder (I : Type) [DecidableEq I] [Fintype I] (K : ℕ) (b : Bool) :=
  ∑ i : I, (create order (i,b) * (create order (i,!b))ᵀ) ⊗ₖ (1 : Sq (Baths I K))

def Singlet {K : ℕ} (v : States I K → ℝ) : Prop :=
  ∀ b, ladder I K b *ᵥ v = 0

abbrev TestSpace (I : Type) := ∀ K, (States I K → ℝ) → Prop
def Sector (I : Type) (q : ℝ) : TestSpace I :=
  fun _ v => ∀ j, v j ≠ 0 → magnetization j = q
def OddSpace (I : Type) : TestSpace I := fun _ v => ∀ j, v j ≠ 0 → Odd j.1.card
def SpinSpace (I : Type) [Fintype I] [DecidableEq I] : TestSpace I :=
  fun _ v => (∀ j, v j ≠ 0 → Even j.1.card) ∧ ∀ w, Singlet w → w ⬝ᵥ v = 0

def Energies (H : ∀ K, Sq (States I K)) (P : TestSpace I) : Set ℝ :=
  {e | ∃ k : ℕ → ℕ, ∃ u v : ∀ i, States I (k i) → ℝ,
      (∀ i, P (k i) (u i) ∧ P (k i) (v i)) ∧
      Tendsto (fun i => u i ⬝ᵥ u i + v i ⬝ᵥ v i) atTop (𝓝 1) ∧
      Tendsto (fun i => u i ⬝ᵥ (H (k i) *ᵥ u i) + v i ⬝ᵥ (H (k i) *ᵥ v i))
        atTop (𝓝 e)}

def restrictWave (v : Basis I → ℝ) (K : ℕ) : States I K → ℝ := v ∘ loc K
def residue (H : ∀ K, Sq (States I K)) (v : Basis I → ℝ) (y : ℝ) (K : ℕ) :=
  let u := restrictWave v K
  let w := H K *ᵥ u - y • u
  w ⬝ᵥ w

def Attained (H : ∀ K, Sq (States I K)) (y : ℝ) : Prop :=
  ∃ v : Basis I → ℝ, HasSum (fun x => v x ^ 2) 1 ∧
    (∀ K, Singlet (restrictWave v K)) ∧ Tendsto (residue H v y) atTop (𝓝 0)

def Gap (n d m : ℕ) (ω r t γ ξ : ℝ) : Prop :=
  let H := fun K => ham n d m K ω r t γ ξ
  ∃ T y : ℝ, IsGreatest (Set.range (rowSum (n:=n) (d:=d) (m:=m) γ ξ t)) T ∧
    0 ≤ T ∧ T ≤ 1024 * t ∧
    let σ := 1/2 - 16*T
    0.49 ≤ σ ∧ Attained H y ∧
    IsGLB (Energies H (fun _ _ => True)) y ∧
    IsGLB (Energies H (Sector _ 0)) y ∧
    (∀ q, y + σ * |q| ∈ lowerBounds (Energies H (Sector _ q))) ∧
    y + σ ∈ lowerBounds (Energies H (OddSpace _)) ∧
    y + σ * 2 ∈ lowerBounds (Energies H (SpinSpace _))

def Crystal (n m : ℕ) (ω r γ : ℝ) : Prop :=
  ∀ ξ t : ℝ, 0 < ξ → ξ ≤ 10^(-16:ℤ) → 0 < t → t ≤ 10^(-50:ℤ) →
    0 < J ω r t ∧ Cold n m ω r t γ ξ ∧
    ∀ d : ℕ, 2 ≤ d → Even d →
      Geometry n d m t γ ξ ∧ Gibbs n d m ω r t γ ξ ∧
      Normalization n d m r t ξ ∧ Dynamics n d m ω r t γ ξ ∧
      FullLaw n d m ω r t γ ξ ∧ Gap n d m ω r t γ ξ

/-- Fixed periodic Euclidean crystals. At all fixed positive temperatures
with βJ ≥ 100, the cubic boxes have a macroscopic uniform bare-pair mode
and volume-independent positive winding and transverse stiffness. In two
and three dimensions every joint cold local limit has pointwise pair order
and positive static transverse response. Both spin gaps hold in every box.
The last three conjuncts concern the unit-frequency extension. -/
theorem mirror_lattice :
    Oscillators ∧ CAR ∧ Joint atTop (fun i : ℕ => 2*(i+1)) (fun i => (i:ℝ)+1) ∧
    Warm 3 1024 (1/32) (31/10) 0.0038 ∧
    Crystal 3 3 1024 (1/32) (31/10) ∧ Crystal 2 4 1024 (1/32) 4 ∧
    Warm 32 1 1 6 0.00003 ∧
    Crystal 3 32 1 1 6 ∧ Crystal 2 32 1 1 4 := by
  sorry

end Mirror
