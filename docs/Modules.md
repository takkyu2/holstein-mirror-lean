# Module Map and Provenance

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proof](../Solution.lean) · [Proof guide](Proof.md) ·
[Verification](Verification.md) · [Finite diagnostics](../checks/README.md)

The repository contains **571 Lean 4.36.0 `module` files** (`48,005` physical
lines):

* **3 top-level entry files:** [`Challenge.lean`](../Challenge.lean) (independent
  statement importing only 11 pinned `Mathlib` submodules; 556 lines, 27,419
  bytes), [`Solution.lean`](../Solution.lean) (public proof of
  `Mirror.mirror_lattice`, importing `Mirror.Examples` and never importing
  `Challenge.lean`), and [`Axioms.lean`](../Axioms.lean) (29 named `#print axioms`
  checkpoints).
* **432 modules in [`Mirror/`](../Mirror/):** the Hubbard–Holstein model,
  displaced oscillator basis, mirror-lattice reflection positivity, two-time
  infrared bounds, Schrieffer–Wolff effective exchange, full-Fock cutoff
  removal, 3D positive-temperature condensation and stiffness, 2D/3D joint
  zero-temperature pointwise ODLRO, real-time unitary dynamics, Ward-identity
  optical stiffness lower bound, uniform single-electron and spin gaps, and
  specification matching.
* **136 modules in [`Plaquette/`](../Plaquette/):** reusable model-independent
  linear algebra, finite CAR occupation-basis representations, bipartite tensor
  products, reflection-positivity cones, finite time-ordered heat traces,
  crossing-history combinatorics, and 3D discrete flow bounds.

Every module in `Mirror/` and `Plaquette/` belongs to the import closure of
`Solution.lean` (`569` modules total in the proof closure; only `Challenge.lean`
and `Axioms.lean` lie outside it).

## Thematic map of `Mirror/` (432 modules)

| Stage | Representative modules | Role |
| --- | --- | --- |
| Specification and matching | `Specification`, `MatchAtoms`, `MatchFace`, `MatchModel`, `MatchHeat`, `MatchTrace`, `CurrentUnits`, `MatchTime`, `MatchGroup`, `MatchFull`, `MatchSpin`, `MatchGap`, `MatchStatic`, `WarmCase`, `Examples` | Mirrors `Challenge.lean` definitions identically and certifies every conjunct of `Mirror.mirror_lattice` for all four crystal families. |
| Oscillators and virtual transfer | `Modes`, `Oscillator`, `Propagation`, `Coefficients`, `TimeKernel` | Displaced number-basis recursion $W(r)$, orthogonality, original-basis atomic eigenvalue equation, untruncated integrals $C_\mp$, and numerical margins for $(\omega, g) = (1024, 32)$ and $(1, 1)$. |
| Mirror geometry, CAR, and finite sections | `Geometry`, `Reflect`, `PairSigns`, `Model`, `Basic`, `Change`, `Glide`, `Arcs`, `Network`, `Mesh`, `Actual` | $\pi$-flux signed lattice, reflection across arbitrary cuts, particle–hole glide symmetry ($\langle Q_{\mathrm{tot}} \rangle = 0$), and finite-section Hamiltonians. |
| Two-time reflection positivity and infrared bound | `Bath`, `Fold`, `Join`, `Blocks`, `Beam`, `Sheet`, `KernelCar`, `KernelCost`, `Tags`, `Carry`, `Pins`, `Infrared`, `Bins`, `Riemann`, `Windows`, `Green` | Finite-cutoff reflection positivity with symmetric and weak orbital channels, two-time CAR boundary estimate, sampled infrared bound $\le 0.251 / (m J \ell)$, and 3D Green diagonal bound $\le 0.2825$. |
| Equal-time transfer and effective exchange | `Chain`, `Boltzmann`, `Moment`, `Local`, `Short`, `Contact`, `Quartet`, `Pack`, `Near`, `SplitTime`, `First`, `Pulse`, `Timeline`, `Stripe`, `Frame`, `Wrap`, `Batches`, `Atomic`, `Units`, `Levels`, `Tail`, `Detach`, `Discard`, `Amplitude`, `Passage`, `Outside`, `Fixed`, `Sharp`, `Smear`, `Probe`, `Reset`, `Weights`, `Many`, `Variance`, `Cubic` | Discrete time-average inequality, padded-window trace comparison uniform in phonon rank, and 3D condensation criterion. |
| Schrieffer–Wolff rotation, moments, and 3D condensate | `Selectors`, `Denominator`, `Enter`, `Trip`, `Rungs`, `Return`, `Virtual`, `Axes`, `Exchange`, `System`, `Edge`, `On`, `Vicinity`, `Dynamic`, `Sandwich`, `High`, `Budget`, `Sparse`, `Symmetry`, `Factor`, `Reference`, `Disconnect`, `Cold`, `Aligned`, `Trial`, `Price`, `Resolved`, `Score`, `Pole`, `Bend`, `BendMatch`, `Calm`, `Mixed`, `Virial`, `Respond`, `Qubit`, `Bell`, `Star`, `Odd`, `CellEnergy`, `Rows`, `Torque`, `CellCost`, `Budget3D`, `SpinOrder`, `Restore`, `MeanPair`, `Density`, `CutOrder` | One-site excitation bound $q_i \le (2 \times 10^5 t)^2$, orthogonal rotation with cubic remainder, thermal variational bound, Bell-star and odd-cell bounds, and 3D physical pair condensate lower bounds ($0.0038$ and $0.00003$). |
| Full-Fock cutoff removal and 3D stiffness | `Basis`, `Hilbert`, `Tower`, `Compression`, `Strong`, `KernelSum`, `Semigroup`, `Dominated`, `FockTheory`, `Condensate`, `Remainder`, `StateBound`, `Origin`, `Slab`, `Collective`, `LongTime`, `Plates`, `Tally`, `Rays`, `Overlaps`, `Detect`, `Proximity`, `Eight`, `FirstMoment`, `Twice`, `Defect`, `Transform`, `Directed`, `CutTrace`, `Witness`, `Duplex`, `TripleLimit`, `Handed`, `Wall`, `Arithmetic`, `Gauge`, `Holonomy`, `ComplexCap`, `FieldDomain`, `Normal`, `Partition`, `Curvature`, `Force`, `Stiffness`, `Thermal` | Full-Fock Hilbert–Schmidt heat semigroup, generator recovery, real-analytic Peierls free energy, two-cut pair winding detection, and 3D winding/transverse stiffnesses $\ge 10^{-34} m J$ for $\beta \le L$. |
| 2D/3D zero-temperature pointwise ODLRO | `Fraction`, `Series`, `PathCount`, `WalkBound`, `Residue`, `Reach`, `WalkGram`, `CrossCost`, `RowSum`, `Budget2D`, `TimeReverse`, `Reversed`, `MixedClock`, `Broad`, `Balance`, `Recollect`, `Planar`, `Stability`, `LocalSinglet`, `Each`, `BareGlide`, `Coordinates`, `JointLimit`, `PlaneSignal`, `CubeSignal`, `Signal`, `Flat`, `PointCriterion`, `OrbitalPrice`, `Fine`, `Resolution`, `Readout`, `Lists`, `PointOrder` | Finite-degree 2D walk smearing, antisymmetric orbital suppression, compactness along arbitrary joint filters, and cofinite pointwise convergence $\ge 0.006 e^{-4 r^2}$ in 2D and 3D. |
| Real-time dynamics and Ward optical stiffness | `Waves`, `Lieb`, `Separation`, `Currents`, `Abel`, `Response`, `Clamp`, `Uncut`, `EquiLine`, `StrongCore`, `Differentiate`, `Unitary`, `KernelTrace`, `Samples`, `Spatial`, `H33`, `Monotone`, `Matsubara`, `Peak`, `StaticLimit`, `WardFinite`, `GaussianBound`, `SmearRT`, `SlowRT`, `CarryAbel`, `ConvexPower`, `GatherY`, `BlurLoss`, `ReserveY`, `ChargeReach`, `SlipRT`, `SignedProbe`, `ChargePair`, `DensityLower`, `FocusClock`, `DyadRT`, `RodPotential`, `RodPrice`, `TrialLower`, `AlongBox`, `BoxOverlap`, `OverlapStep`, `NormLimit`, `RodSpatial`, `Optical`, `H3` | Cutoff-uniform Lieb–Robinson bounds, full-space unitary group, Matsubara minimum at $p = 0$, Ward identity with Gaussian-filtered skew pair probes, bipolar rod potential, and equality of static transverse and optical stiffnesses $\ge 10^{-8} m J$. |
| Single-electron and non-singlet spin gaps | `Single`, `Marked`, `Track`, `Strand`, `TwoRoutes`, `SpinReset`, `Powers`, `Exclude`, `Ladder`, `LadderBlock`, `SpinSubspace`, `SpinFloor`, `CoreGap`, `Gap`, `Trapping`, `Floors`, `ColumnLimit`, `HouseBound`, `Attain` | Marked single-occupancy Euler expansion ($\sigma = 1/2 - 16 T \ge 0.49$), non-singlet even-sector gap $2\sigma$, and full-Fock singlet ground-state attainment with vanishing Galerkin residual. |

## Thematic map of `Plaquette/` (136 modules)

| Group | Representative modules | Role |
| --- | --- | --- |
| Finite CAR and signed basis algebra | `Fock`, `CAR`, `Wedge`, `Embed`, `Join`, `Holes`, `Relocation`, `Port`, `Signed`, `SignedAngle`, `TwoBody`, `TwoHalves`, `Bound`, `OpSize`, `Laws`, `Vector` | Real occupation-basis creation/annihilation matrices, signed particle–hole permutations, bipartite tensor embeddings, and Schur/operator-norm bounds. |
| Periodic cuts, reflections, and 3D flow | `CycleBox`, `CutGrid`, `FluxSign`, `Facet`, `Dirichlet`, `HalfCost`, `HalfCharge`, `Infrared`, `Potential`, `LineFlow`, `OneCurrent`, `LineEnergy`, `CubeGrid`, `CubeAxes`, `CubeCharge`, `CubeShare`, `River`, `EnergyFlow` | Bond-centered periodic cuts, finite maximum principle for Dirichlet reflection bounds, discrete Poisson equation, and explicit 3D torus flow bounding the Green diagonal. |
| General heat-trace, rotation, and entropy lemmas | `ProductLimit`, `Pressure`, `SymmetricPart`, `TraceBoard`, `Shift`, `Gauge`, `ComplexBounds`, `Tangent`, `TracePower`, `Tape`, `HeatWord`, `TraceCost`, `HeatChange`, `HeatGap`, `Splice`, `TimeCost`, `Thermo`, `TwoPoint`, `Entropy`, `Peierls`, `Reserve`, `Spectral`, `Lie`, `Rotate`, `Rotate3`, `ProbeCalc`, `Tails` | Model-independent matrix exponentials, Lie product limit, trace tangent and entropy inequalities, local commutator expansions, and normalized heat-word norms. |
| Time-ordered histories and winding Fourier cone | `Paths`, `Jets`, `Marked`, `Strobing`, `ScanPair`, `TagCost`, `TagFactor`, `TagMatrix`, `SurfacePair`, `SourceLimit`, `FourLabels`, `FourFits`, `EightLabels`, `OctetLimit`, `Covar`, `TwoSides`, `ArcList`, `PlaneCut`, `Planes`, `FaceFloor`, `FaceRise`, `PlaneCov`, `LineLoss`, `PhaseSquare`, `Transit`, `SineProbe`, `SineCost`, `SeamBudget`, `TwoCut`, `PathSum`, `CoupledBanks`, `PathGrade`, `Placed`, `LabelBudget`, `BlockBudget`, `MixSize`, `ParallelPair`, `WaveLimit`, `MirrorExp`, `DyadicCost`, `WindSum`, `WindGate`, `WindLimit`, `ClockRow`, `ThermalBand`, `OffCenter`, `MidModes`, `HeatBand` | General finite-time crossing-history combinatorics, eight-label trace bounds, spatial reflection cones with complex channel fugacities, and dyadic finite-angle curvature inequalities. |

## Scripts and independent diagnostics

* [`scripts/verify.sh`](../scripts/verify.sh), [`scripts/verify.py`](../scripts/verify.py),
  [`scripts/measure.py`](../scripts/measure.py), [`scripts/compare.sh`](../scripts/compare.sh),
  and [`scripts/env.sh`](../scripts/env.sh): Linux x86-64 single-pass clean
  verification, 4,774-declaration axiom audit, resource sampling, and
  dual-kernel Lake Comparator replay (`con-ron --jobs=2 --verified` and Lean's
  default kernel).
* [`scripts/check.py`](../scripts/check.py): cross-platform offline static
  contract, Palomar v0.4 metadata, license, Lean source, and SHA-256 input
  manifest validator (`python3 -B scripts/check.py --manifest`).
* [`scripts/dev.py`](../scripts/dev.py): optional Linux incremental developer
  helper (unused by `scripts/verify.sh`).
* [`checks/`](../checks/README.md): five deterministic Python diagnostic
  programs (`cuts.py`, `lattice.py`, `bond.py`, `spectrum.py`, `rod.py`) and
  their captured `.out` reference transcripts. None supplies any premise to Lean.

## Provenance

* All mathematical theorems, proofs, and specifications in this repository are
  authored by Kou Misaki under Apache-2.0 and developed with OpenAI Codex in
  Lean 4.36.0 / Mathlib v4.36.0.
* Generic finite-dimensional matrix, trace-reflection, and Lie product-limit
  utilities in `Plaquette/{Pressure,ProductLimit,Shift,SymmetricPart,TraceBoard}.lean`
  descend from the author's companion Apache-2.0 repositories
  [`quantum-bkt-lean`](https://github.com/takkyu2/quantum-bkt-lean) and
  [`square-xxz-lean`](https://github.com/takkyu2/square-xxz-lean).
* Reusable finite-dimensional CAR, crossing-history, and discrete-flow helpers
  in `Plaquette/` were extracted and generalized from the author's private
  Apache-2.0 development workspace, with all model-specific dependencies removed
  so that this standalone repository depends solely on Lean 4.36.0 and the nine
  pinned packages in [`lake-manifest.json`](../lake-manifest.json).
* No theorem from external research literature is assumed as an axiom; all
  analytical, spectral, and combinatorial arguments are proved from first
  principles inside the 569-module proof closure.
