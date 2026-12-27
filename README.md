# Superconducting Order and Superfluid Stiffness in Half-Filled Finite-Frequency Hubbard–Holstein Models

Consider the half-filled Hubbard–Holstein model with repulsive on-site
interaction $U = 1$, chemical potential $\mu = 0$, and one untruncated
finite-frequency quantum harmonic oscillator per spinful electron site
($g^2 = \omega$, $r = g/\omega$) on periodic $n$-dimensional hypercubic cell
lattices $\Lambda = (\mathbb{Z}/L\mathbb{Z})^n$ ($n \in \lbrace 2, 3 \rbrace$)
of side length $L = 2(d + 1) = 4k + 2$ ($d \ge 2$ even, $k \ge 1$). Each cell
$x \in \Lambda$ carries $m$ spinful electronic orbitals $a \in \lbrace 0, \dots, m - 1 \rbrace$
and sites $i = (x, a)$. Writing $n_{i\sigma} = c_{i\sigma}^\dagger c_{i\sigma}$,
$Q_i = n_{i\uparrow} + n_{i\downarrow} - 1$, and $d_i = c_{i\downarrow} c_{i\uparrow}$
for the physical (undressed) on-site electronic pair annihilator, the grand-canonical
Hamiltonian in an external Peierls bond field $A$ (measured in **pair** phase
units, so each single-electron hop acquires phase $e^{\pm \mathrm{i} A_e / 2}$) is

$$
H(A)
  = \sum_i \Bigl[
      \bigl(n_{i\uparrow} - \tfrac{1}{2}\bigr)\bigl(n_{i\downarrow} - \tfrac{1}{2}\bigr)
      + \omega\, b_i^\dagger b_i
      + g\, Q_i (b_i + b_i^\dagger)
      + \tfrac{3}{4}
    \Bigr]
    - t \sum_{e = (i, j),\thinspace \sigma} w_e \bigl(
        e^{\mathrm{i} A_e / 2} c_{j\sigma}^\dagger c_{i\sigma}
        + e^{-\mathrm{i} A_e / 2} c_{i\sigma}^\dagger c_{j\sigma}
      \bigr).
$$

Inside each cell $x$, every unordered orbital pair $a < b$ has signed hopping
amplitude $w_e = p_x \sqrt{\gamma / m}$ with $p_x = (-1)^{\sum_j x_j}$ and
$A_e = 0$. Between neighboring cells $x$ and $x + e_j$, every pair of orbitals
$(a, b)$ is coupled with $\pi$-flux sign $s_j(x) = (-1)^{\sum_{i < j} x_i}$ and
positive channel matrix $(1 + \xi \delta_{ab}) / \sqrt{m}$ ($0 < \xi \le 10^{-16}$,
$0 < t \le 10^{-50}$), carrying a common link phase $A_j(x)$. Every finite
section is formulated in the charge-conditional displaced oscillator basis
$W_i(r Q_i)$ up to phonon level $K$, and the oscillator cutoff $K \to \infty$
is removed at fixed box, temperature, field, and real time before any
thermodynamic or zero-temperature limit.

Writing $C_-$ (`transfer ω r`) and $C_+$ (`backtrack ω r`) for the exact
untruncated two-oscillator virtual pair-transfer and backtracking amplitudes

$$
C_\mp
  = \sum_{n_1, n_2 = 0}^\infty
    \frac{\langle n_1 \rvert W(r) \lvert 0 \rangle \langle n_2 \rvert W(-r) \lvert 0 \rangle
          \langle n_1 \rvert W(\mp r) \lvert 0 \rangle \langle n_2 \rvert W(\pm r) \lvert 0 \rangle}
         {1 + \omega(n_1 + n_2)}
  = \int_0^\infty e^{-u - 2 r^2 \mp 2 r^2 e^{-\omega u}}\, \mathrm{d}u,
$$

with anisotropy $\Delta = C_+ / C_- > 1$ (`ratio ω r`) and effective pair-transfer
scale $J = C_- t^2$, this standalone Lean 4.36.0 / Mathlib v4.36.0
formalization proves all three superconducting and spectral pillars
simultaneously across four fixed finite-frequency crystal families in a single
unconditional target theorem [`Mirror.mirror_lattice`](Solution.lean#L17):

| Dimension $n$ | Sites per cell $m$ | Intracell coupling $\gamma$ | $(\omega, g, r)$ | $C_-$ | $\Delta = C_+/C_-$ | 3D condensate bound ($T > 0$, $\beta J \ge 100$) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $3$ | $3$ | $31/10$ | $(1024, 32, 1/32)$ | $> 0.996$ | $< 1.01$ | $\ge 0.0038$ |
| $2$ | $4$ | $4$ | $(1024, 32, 1/32)$ | $> 0.996$ | $< 1.01$ | $T = 0$ local limits only |
| $3$ | $32$ | $6$ | $(1, 1, 1)$ | $e^{-2}(1 - e^{-2})/2$ | $e^2 < 8$ | $\ge 0.00003$ |
| $2$ | $32$ | $4$ | $(1, 1, 1)$ | $e^{-2}(1 - e^{-2})/2$ | $e^2 < 8$ | $T = 0$ local limits only |

**1. Positive-temperature superconducting pair condensation and superfluid stiffness in 3D (`Warm`).**
For both three-dimensional models at every fixed inverse temperature $\beta$
with $\beta J \ge 100$ and every allowed period $L = 4k + 2 \ge 6$, in the
untruncated full-Fock grand-canonical Gibbs state (whose mean total charge
$\langle Q_{\mathrm{tot}} \rangle = 0$ vanishes identically), the uniform physical
pair operator $P = (m L^3)^{-1} \sum_{x, a} d_{xa}$ satisfies
$\langle P^\dagger P \rangle \ge 0.0038$ at $(m, \omega) = (3, 1024)$ and
$\langle P^\dagger P \rangle \ge 0.00003$ at $(m, \omega) = (32, 1)$. Moreover,
whenever $\beta \le L$ (in particular, for all sufficiently large $L$ at any
fixed $\beta$), letting $F_L(A) = -\beta^{-1} \log Z_L(A)$ denote the full
free energy, $A^{\mathrm{seam}}_a$ place unit pair phase on one periodic seam
normal to axis $a$, and $A^f_a$ place an arbitrary profile $f$ constant along
axis $a$ on $a$-links, both the normalized winding stiffness and every static
transverse-profile stiffness satisfy

$$
\Upsilon_L
  = \frac{1}{L} \left.\frac{\mathrm{d}^2}{\mathrm{d}s^2} F_L(s A^{\mathrm{seam}}_a)\right\vert_{s = 0}
  \ge 10^{-34} m J,
\qquad
\left.\frac{\mathrm{d}^2}{\mathrm{d}s^2} F_L(s A^f_a)\right\vert_{s = 0}
  \ge \Upsilon_L \sum_{x \in \Lambda} f(x)^2.
$$

**2. Joint zero-temperature superconducting ODLRO and static transverse = optical stiffness in 2D and 3D (`Cold`).**
For all four models (2D and 3D, high frequency and unit frequency), after
removing the oscillator cutoff $K \to \infty$ at each fixed box and temperature,
take any proper joint limit filter along which $L = 2(d + 1) \to \infty$ (with
even $d$) and $\beta \to \infty$ at arbitrary relative rates. Every such filter
admits a common refinement on which all off-site physical pair correlations,
local stresses, and real-time current commutators converge. For **every**
locally convergent pair-correlation limit and every orbital pair $(a, b)$, the
correlation converges uniformly along the cofinite filter (as $z$ leaves every
finite subset of $\mathbb{Z}^n$) to a strictly positive constant:

$$
\lim_{z \to \infty} \langle d_{0a}^\dagger d_{zb} \rangle \ge 0.006\, e^{-4 r^2}.
$$

Likewise, for **every** locally convergent stress and real-time current
commutator limit $(T, L)$ and every distinct pair of coordinate axes $i \ne j$,
the damped imaginary-frequency transverse response kernel

$$
K_j(p e_i, \mathrm{i}\eta)
  = T_j - \int_0^\infty e^{-\eta s} \sum_{z \in \mathbb{Z}^n} \cos(p z_i)\, L_{jj}(z, s)\,\mathrm{d}s
$$

converges absolutely (both spatially and in real time) for every $\eta > 0$,
satisfies $10^{-8} m J \le K_j(0, \mathrm{i}\eta) \le K_j(p e_i, \mathrm{i}\eta)$,
has a static limit $K_j^{\mathrm{st}}(p) = \lim_{\eta \downarrow 0} K_j(p e_i, \mathrm{i}\eta) \ge 10^{-8} m J$
for every real $p$, and obeys equality of the static transverse and optical limits:

$$
\lim_{p \to 0} \lim_{\eta \downarrow 0} K_j(p e_i, \mathrm{i}\eta)
  = \lim_{\eta \downarrow 0} K_j(0, \mathrm{i}\eta)
  \ge 10^{-8} m J.
$$

**3. Uniform single-electron and spin gaps in every finite box (`Gap`).**
At zero external field on every allowed box of all four models, writing
$T = \max_i \sum_{e \ni i} \lvert t w_e \rvert \le 1024 t$ and
$\sigma = 1/2 - 16 T \ge 0.49$, the grand-canonical ground-state energy $y$
(the common infimum over all finite-support complex trial sequences of
asymptotic unit norm, and over the zero-magnetization sector) is attained by a
single normalized vector in the full countable electron–phonon Fock basis whose
finite-section restrictions are spin singlets and whose Galerkin residual norm
tends to zero. Uniformly in box size and phonon rank:

* every sector of fixed spin imbalance $q = N_\uparrow - N_\downarrow$ has
  energy lower bound $y + \sigma \lvert q \rvert$;
* every odd-electron state has energy lower bound $y + \sigma$;
* every even-electron state orthogonal to all spin singlets has energy lower
  bound $y + 2\sigma$.

[Independent specification](Challenge.lean) · [Proof](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Module map and provenance](docs/Modules.md) ·
[Verification](docs/Verification.md) · [Finite diagnostics](checks/README.md) ·
[Metadata](formalization.yaml) · [Citation](CITATION.cff)

## Verified target and specification structure

[comparator.json](comparator.json) registers the single comparison target
`Mirror.mirror_lattice` for Lake Comparator. [Challenge.lean](Challenge.lean)
(556 physical lines, 27,419 bytes, within Palomar's 1,000-line / 100 KiB limit)
imports only 11 pinned `Mathlib` submodules and states the complete model,
cutoff-removal laws, dynamics, and limiting observables from first principles,
with one intentional `sorry` slot on `Mirror.mirror_lattice`.
[Solution.lean](Solution.lean) proves `Mirror.mirror_lattice` from
[`Mirror/`](Mirror/) (432 modules) and [`Plaquette/`](Plaquette/) (136 modules)
without importing `Challenge.lean`, contains zero `sorry` placeholders across
all 569 proof-closure modules, and depends solely on Lean's three standard
axioms (`propext`, `Classical.choice`, and `Quot.sound`).

| Component in `Challenge.lean` | Mathematical content | Primary proof entry points |
| --- | --- | --- |
| [`Oscillators`](Challenge.lean#L68), [`Atomic`](Challenge.lean#L53) | Exact original-basis oscillator eigenvalue equation with $U = 1, g^2 = \omega$, shift orthogonality, undressed pair overlap $e^{-2r^2}$, integral representation of $C_\mp$, and bounds at $(\omega, g) = (1024, 32)$ and $(1, 1)$. | [MatchAtoms](Mirror/MatchAtoms.lean), [Oscillator](Mirror/Oscillator.lean), [Coefficients](Mirror/Coefficients.lean) |
| [`CAR`](Challenge.lean#L176), [`Geometry`](Challenge.lean#L134) | Canonical anticommutation relations, simple signed hopping graph, $\pi$-flux around every intercell plaquette, positive-definite seam channel matrix, and exact reflection sign identities across both cuts. | [MatchAtoms](Mirror/MatchAtoms.lean), [MatchFace](Mirror/MatchFace.lean), [Reflect](Mirror/Reflect.lean) |
| [`Gibbs`](Challenge.lean#L297), [`HeatLaw`](Challenge.lean#L284) | Removal of the phonon cutoff $K \to \infty$ at fixed box and field: full-Fock-space Hilbert–Schmidt heat semigroup, unconditional trace and generator recovery, real-analytic free energy, vanishing mean total charge, and convergence of pair correlations. | [MatchTrace](Mirror/MatchTrace.lean), [FockTheory](Mirror/FockTheory.lean), [Partition](Mirror/Partition.lean) |
| [`Normalization`](Challenge.lean#L361), [`Dynamics`](Challenge.lean#L367), [`FullLaw`](Challenge.lean#L453) | First and second Peierls phase derivatives match current and stress; cutoff-removed strongly continuous unitary group $e^{\mathrm{i} s H}$ on the full kernel Hilbert space; full-space thermal vector formulas for charge, pair density, correlations, stress, and real-time current commutators; uniform-field to seam-twist holonomy $L s$. | [CurrentUnits](Mirror/CurrentUnits.lean), [MatchTime](Mirror/MatchTime.lean), [MatchGroup](Mirror/MatchGroup.lean), [MatchFull](Mirror/MatchFull.lean) |
| [`Warm`](Challenge.lean#L316) | 3D positive-temperature physical pair condensate density ($\ge 0.0038$ at $m = 3, \omega = 1024$; $\ge 0.00003$ at $m = 32, \omega = 1$) at $\beta J \ge 100$ for all allowed $L$, plus winding and static transverse stiffnesses $\ge 10^{-34} m J$ for $\beta \le L$. | [WarmCase](Mirror/WarmCase.lean), [Thermal](Mirror/Thermal.lean), [CutOrder](Mirror/CutOrder.lean), [Stiffness](Mirror/Stiffness.lean) |
| [`Cold`](Challenge.lean#L410), [`StaticLaw`](Challenge.lean#L397) | Existence of joint refinements along every proper filter $(L, \beta) \to (\infty, \infty)$ (even $d$), pointwise cofinite physical pair ODLRO $\ge 0.006 e^{-4r^2}$ for every orbital pair, absolute convergence of the damped transverse kernel, and $\lim_{p \to 0} \lim_{\eta \downarrow 0} K_j(p e_i, \mathrm{i}\eta) = \lim_{\eta \downarrow 0} K_j(0, \mathrm{i}\eta) \ge 10^{-8} m J$. | [MatchStatic](Mirror/MatchStatic.lean), [PointOrder](Mirror/PointOrder.lean), [H3](Mirror/H3.lean), [StaticLimit](Mirror/StaticLimit.lean) |
| [`Gap`](Challenge.lean#L522), [`Attained`](Challenge.lean#L518) | Full-space spin-singlet ground-state attainment with vanishing Galerkin residual, plus uniform finite-box lower bounds $\sigma \lvert q \rvert$ (magnetization $q$), $\sigma$ (odd electron number), and $2\sigma$ (even non-singlets) with $\sigma = 1/2 - 16 T \ge 0.49$. | [MatchGap](Mirror/MatchGap.lean), [Gap](Mirror/Gap.lean), [Attain](Mirror/Attain.lean) |
| [`mirror_lattice`](Challenge.lean#L548) | Unifies `Oscillators`, `CAR`, an explicit nonvacuous joint filter witness, both 3D `Warm` bounds, and `Crystal` (all geometry, full-Fock Gibbs/dynamics, `Cold`, and `Gap` laws) across all four crystal families. | [Solution](Solution.lean#L17), [Examples](Mirror/Examples.lean) |

## How the proof works

The formal proof spans 432 domain-specific modules in [`Mirror/`](Mirror/) and
136 reusable matrix, CAR, and reflection-positivity helpers in
[`Plaquette/`](Plaquette/), organized into seven stages:

1. **Exact oscillator transform, mirror geometry, and two-time infrared bound.**
   [`Mirror/Oscillator.lean`](Mirror/Oscillator.lean) and
   [`Mirror/Coefficients.lean`](Mirror/Coefficients.lean) prove the displaced
   number-basis identities and exact virtual integrals $C_\mp$ without phonon
   truncation. [`Mirror/Reflect.lean`](Mirror/Reflect.lean) and
   [`Mirror/Beam.lean`](Mirror/Beam.lean) establish reflection positivity across
   arbitrary cuts through the $\pi$-flux multi-orbital lattice, keeping both the
   symmetric orbital-sum channel and all $m$ weak like-orbital channels
   ($\xi > 0$). [`Mirror/KernelCar.lean`](Mirror/KernelCar.lean),
   [`Mirror/KernelCost.lean`](Mirror/KernelCost.lean), and
   [`Mirror/Windows.lean`](Mirror/Windows.lean) establish a finite-cutoff
   two-time fermionic infrared bound with Dirichlet coefficient
   $0.251 / (m J \ell)$ on $\ell = 65536 N \le \beta$.
2. **Cutoff-uniform comparison to equal-time observables and effective link exchange.**
   A one-site decoupling bound ([`Mirror/Cold.lean`](Mirror/Cold.lean)) yields
   excitation probability $q_i \le (2 \times 10^5 t)^2$ uniformly in phonon rank
   $K$. Using padded heat windows and one-site matrix-unit projections
   ([`Mirror/Discard.lean`](Mirror/Discard.lean), [`Mirror/Reset.lean`](Mirror/Reset.lean)),
   the two-time form is transferred to equal-time transverse pair operators with
   volume- and cutoff-uniform error. A Schrieffer–Wolff orthogonal rotation
   ([`Mirror/Exchange.lean`](Mirror/Exchange.lean), [`Mirror/Sandwich.lean`](Mirror/Sandwich.lean),
   [`Mirror/Score.lean`](Mirror/Score.lean)) yields the variational inequality
   $\sum_{ij} w_{ij}^2 (1 + \Delta z_{ij} - 2 x_{ij}) \le 0.0101\, m V$.
   Bell-projector star bounds and intracell odd-charge positivity (for $m = 3$)
   ([`Mirror/Star.lean`](Mirror/Star.lean), [`Mirror/Rows.lean`](Mirror/Rows.lean))
   feed into a discrete time-average inequality ([`Mirror/Moment.lean`](Mirror/Moment.lean))
   and an explicit 3D torus divergence-free flow ([`Mirror/Green.lean`](Mirror/Green.lean))
   to certify macroscopic physical pair condensation in 3D ([`Mirror/CutOrder.lean`](Mirror/CutOrder.lean)).
3. **Full-Fock-space cutoff removal and 3D positive-temperature stiffness.**
   Hilbert–Schmidt compression monotonicity and a cutoff-independent trace-class
   majorant ([`Mirror/Compression.lean`](Mirror/Compression.lean),
   [`Mirror/Dominated.lean`](Mirror/Dominated.lean), [`Mirror/FockTheory.lean`](Mirror/FockTheory.lean))
   construct the untruncated heat semigroup, its generator, real-analytic
   Peierls free energies, and exact half filling at $\mu = 0$
   ([`Mirror/Glide.lean`](Mirror/Glide.lean), [`Mirror/Partition.lean`](Mirror/Partition.lean)).
   Long-time slab correlations across two parallel reflection cuts detect pair
   winding at angle $O((m \beta J L)^{-1/2})$ without differentiating a Trotter
   limit ([`Mirror/Plates.lean`](Mirror/Plates.lean), [`Mirror/Defect.lean`](Mirror/Defect.lean),
   [`Mirror/Witness.lean`](Mirror/Witness.lean)), and a three-matrix arithmetic
   reflection inequality transfers the winding bound to arbitrary static
   transverse profiles ([`Mirror/Arithmetic.lean`](Mirror/Arithmetic.lean),
   [`Mirror/Stiffness.lean`](Mirror/Stiffness.lean)).
4. **Two-dimensional and three-dimensional joint zero-temperature pointwise ODLRO.**
   In 2D, finite-degree random-walk smearing polynomials separate the infrared
   mode from a long-walk residue without any 2D positive-temperature divergence
   ([`Mirror/WalkBound.lean`](Mirror/WalkBound.lean), [`Mirror/Planar.lean`](Mirror/Planar.lean)).
   Antisymmetric orbital-pair stability ([`Mirror/LocalSinglet.lean`](Mirror/LocalSinglet.lean),
   [`Mirror/Each.lean`](Mirror/Each.lean)) transfers the signal to every orbital
   pair $(a, b)$. Compactness over arbitrary joint filters yields local limits,
   and an orbital-difference infrared estimate drives all spatial gradients to
   zero at infinity, proving uniform cofinite convergence to a constant
   $\ge 0.006 e^{-4r^2}$ ([`Mirror/Lists.lean`](Mirror/Lists.lean),
   [`Mirror/PointOrder.lean`](Mirror/PointOrder.lean)).
5. **Full-Fock real-time unitary dynamics and imaginary-frequency current kernel.**
   Interaction-picture Lieb–Robinson bounds independent of the unbounded atomic
   generator ([`Mirror/Lieb.lean`](Mirror/Lieb.lean), [`Mirror/Response.lean`](Mirror/Response.lean))
   yield cutoff- and volume-uniform spatial decay of current commutators at
   fixed imaginary frequency $\eta > 0$. Heat-polynomial approximation constructs the
   strongly continuous unitary group $e^{\mathrm{i} s H}$ on the full kernel
   Hilbert space ([`Mirror/Unitary.lean`](Mirror/Unitary.lean),
   [`Mirror/KernelTrace.lean`](Mirror/KernelTrace.lean)), and Matsubara-harmonic
   reflection proves $K_j(0, \mathrm{i}\eta) \le K_j(p e_i, \mathrm{i}\eta)$
   ([`Mirror/Peak.lean`](Mirror/Peak.lean), [`Mirror/StaticLimit.lean`](Mirror/StaticLimit.lean)).
6. **Ward identity, Gaussian-filtered pair probe, and optical lower bound.**
   A finite-volume Ward identity equates the screened density form to the
   gradient current response ([`Mirror/WardFinite.lean`](Mirror/WardFinite.lean)).
   Inserting a slowly varying Gaussian-filtered skew pair average built from the
   pointwise ODLRO signal ([`Mirror/BlurLoss.lean`](Mirror/BlurLoss.lean),
   [`Mirror/ReserveY.lean`](Mirror/ReserveY.lean), [`Mirror/DensityLower.lean`](Mirror/DensityLower.lean))
   and testing on a bipolar rectangular rod profile of aspect $W \ge R^3$ whose
   Dirichlet cost is controlled by a longitudinal primitive and single-clock
   transverse reflection ([`Mirror/RodPotential.lean`](Mirror/RodPotential.lean),
   [`Mirror/TrialLower.lean`](Mirror/TrialLower.lean)) yields
   $K_j(0, \mathrm{i}\eta) \ge 10^{-8} m J$ uniformly in $\eta > 0$ as
   $R \to \infty$ after the joint local limit ([`Mirror/Optical.lean`](Mirror/Optical.lean),
   [`Mirror/H3.lean`](Mirror/H3.lean)).
7. **Uniform single-electron and non-singlet spin gaps.**
   A marked single-occupancy expansion of powers of the shifted Euler kernel
   ([`Mirror/Strand.lean`](Mirror/Strand.lean), [`Mirror/TwoRoutes.lean`](Mirror/TwoRoutes.lean),
   [`Mirror/Powers.lean`](Mirror/Powers.lean)) excludes low-energy eigenstates
   from single-electron and non-singlet sectors uniformly in box size and phonon
   rank with $\sigma = 1/2 - 16 T \ge 0.49$ ([`Mirror/SpinSubspace.lean`](Mirror/SpinSubspace.lean),
   [`Mirror/Gap.lean`](Mirror/Gap.lean)), while an oscillator trapping bound
   extracts a normalized full-Fock singlet ground state with vanishing Galerkin
   residual ([`Mirror/Trapping.lean`](Mirror/Trapping.lean),
   [`Mirror/Attain.lean`](Mirror/Attain.lean)).

See [docs/Proof.md](docs/Proof.md) for the detailed mathematical guide and
[docs/Modules.md](docs/Modules.md) for the complete module map and provenance.

## Scope and non-claims

To keep the formal claims transparent, the following questions lie outside the
scope of `Mirror.mirror_lattice`:

* **Canonical ensembles and ground-state winding:** all thermal bounds are
  grand canonical at $\mu = 0$ (where exact half filling is proved). No
  fixed-particle-number canonical theorem and no zero-temperature finite-box
  ground-state winding curvature bound are asserted.
* **2D positive temperature and finite-temperature hard gaps:** no
  positive-temperature 2D condensation is claimed, and the spin/single-electron
  gaps in `Gap` are ground-sector variational lower bounds at zero external
  field rather than hard spectral gaps at positive temperature.
* **Threshold sharpness, single-orbital lattices, and dynamical photons:**
  the thresholds $t \le 10^{-50}$, $\xi \le 10^{-16}$, $\beta J \ge 100$,
  $10^{-34}$, and $10^{-8}$ are sufficient bounds rather than critical values;
  no claim is made for one-site-per-cell lattices or dynamical electromagnetic
  fields.

## Independent finite diagnostics

Five deterministic Python checks in [`checks/`](checks/README.md) (no random
seeds; completely separate from Lean and supplying no premise to the proof)
independently verify the lattice sign and reflection conventions, $\pi$-flux
and channel pivots in exact rational arithmetic, 175-digit two-site virtual
splittings at $t = 10^{-50}$, Peierls derivatives, Ward identities, and spin
sectors on a test triangle, and periodic Poisson / integer gradient overlaps
through $R = 1024$.

## Verification

Verification requires Lean 4.36.0 and the pinned Mathlib v4.36.0 specified in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json),
together with Git, Bash, `elan`, and Python 3.12+ (plus `bubblewrap` and
Palomar's `con-ron` on Linux for [`scripts/compare.sh`](scripts/compare.sh)).
Offline static and manifest verification requires only Python 3:

```sh
python3 -B scripts/check.py --manifest
sha256sum -c --quiet docs/verification/sources.sha256
```

For full verification on a Linux x86-64 host, fetch the pinned Mathlib objects
for the direct imports once and run a single clean verification pass (which
builds all modules once, audits all 4,774 named declarations, and runs
[`scripts/compare.sh`](scripts/compare.sh) with both Lean's default kernel
and `con-ron --jobs=2 --verified`):

```sh
set -euo pipefail
source scripts/env.sh
mapfile -t imports < <(awk '
  $1=="import" && $2~/^Mathlib\./ {print $2}
  $1=="public" && $2=="import" && $3~/^Mathlib\./ {print $3}
' Challenge.lean Mirror/*.lean Plaquette/*.lean | sort -u)
lake exe cache get "${imports[@]}"
VERIFY_JOBS=4 ./scripts/verify.sh
```

On 27 December 2026 on an x86-64 Linux host, the single clean pass completed in
`380.75 s` (`228.84 s` build and 4,774-declaration axiom audit + `151.88 s`
export and dual-kernel comparison, exit status `0`), with both
`con-ron --jobs=2 --verified` (`62,532` accepted declarations) and Lean's
default kernel accepting the identical exported solution. See
[docs/Verification.md](docs/Verification.md) for measured timings, memory
statistics, export checksums, and input fingerprints.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License 2.0](LICENSE). Under the author's
research direction and specification review, OpenAI Codex designed and
implemented the Lean proofs, independent finite diagnostics, verification
scripts, and documentation. Generic finite-dimensional matrix and trace
utilities in `Plaquette/{Pressure,ProductLimit,Shift,SymmetricPart,TraceBoard}.lean`
descend from the author's companion Apache-2.0 repositories
[`quantum-bkt-lean`](https://github.com/takkyu2/quantum-bkt-lean) and
[`square-xxz-lean`](https://github.com/takkyu2/square-xxz-lean); all fermionic
CAR, displaced-oscillator, Hubbard–Holstein, cutoff-removal, stiffness, and
spin-gap formalizations are self-contained here. The checks recorded here
constitute a local self-assessment rather than independent peer review.

Citation metadata is provided in [CITATION.cff](CITATION.cff), and
[formalization.yaml](formalization.yaml) follows Palomar's v0.4 layout (in the
JSON subset of YAML). The manual GitHub Actions workflow
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
invokes `PalomarRegistry/PalomarSubmission` on `palomar-standard-v1` to run a
mechanical preflight check once the repository is public.
