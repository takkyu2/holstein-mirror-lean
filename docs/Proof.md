# Mathematical Proof Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proof](../Solution.lean) · [Module map](Modules.md) ·
[Verification](Verification.md) · [Finite diagnostics](../checks/README.md)

This guide summarizes the mathematical architecture proving
[`Mirror.mirror_lattice`](../Solution.lean#L17) directly from the finite-section
definitions in [`Challenge.lean`](../Challenge.lean) and
[`Mirror/Specification.lean`](../Mirror/Specification.lean).

## 1. Displaced oscillator basis and exact virtual amplitudes

At each site $i = (x, a)$, the local atomic Hamiltonian at $U = 1$, $\mu = 0$,
and $g^2 = \omega$ ($r = g / \omega$) is

$$
h_i^{\mathrm{orig}}
  = \bigl(n_{i\uparrow} - \tfrac{1}{2}\bigr)\bigl(n_{i\downarrow} - \tfrac{1}{2}\bigr)
    + \omega\, b_i^\dagger b_i
    + g\, Q_i (b_i + b_i^\dagger)
    + \tfrac{3}{4},
\qquad
Q_i = n_{i\uparrow} + n_{i\downarrow} - 1.
$$

Conjugating by the charge-conditional displacement $W_i(r Q_i)$ with matrix
elements $\langle n \rvert W(r) \lvert j \rangle = e^{-r^2/2} p_j(r, n) / \sqrt{j!\, n!}$
diagonalizes the local Hamiltonian to
$h_i = \omega\, b_i^\dagger b_i + \tfrac{1}{2} (n_{i\uparrow} - n_{i\downarrow})^2$
([`Mirror/Oscillator.lean`](../Mirror/Oscillator.lean),
[`Mirror/MatchAtoms.lean`](../Mirror/MatchAtoms.lean)). Each creation operator
$c_{i\sigma}^\dagger$ acquires a displacement factor $W_i(r)$, and the physical
(undressed) electronic pair annihilator $d_i = c_{i\downarrow} c_{i\uparrow}$ acquires the
untruncated product $W_i(-r) W_i(-r)$ (`bareShift`, summing over all
intermediate oscillator levels $n \in \mathbb{N}$ before projecting onto
$\lbrace 0, \dots, K \rbrace$), whose vacuum-to-vacuum matrix element is
$e^{-2 r^2}$ ([`Mirror/Short.lean`](../Mirror/Short.lean)).

For two successive single-electron hops on a bond, integrating over all
intermediate two-oscillator levels $(n_1, n_2) \in \mathbb{N}^2$ with energy
denominator $1 + \omega(n_1 + n_2)$ gives the pair-transfer and backtracking
amplitudes

$$
C_\mp
  = \sum_{n_1, n_2 = 0}^\infty
    \frac{\langle n_1 \rvert W(r) \lvert 0 \rangle \langle n_2 \rvert W(-r) \lvert 0 \rangle
          \langle n_1 \rvert W(\mp r) \lvert 0 \rangle \langle n_2 \rvert W(\pm r) \lvert 0 \rangle}
         {1 + \omega(n_1 + n_2)}
  = \int_0^\infty e^{-u - 2 r^2 \mp 2 r^2 e^{-\omega u}}\, \mathrm{d}u
$$

([`Mirror/Propagation.lean`](../Mirror/Propagation.lean)). Setting $J = C_- t^2$
and $\Delta = C_+ / C_- > 1$, [`Mirror/Coefficients.lean`](../Mirror/Coefficients.lean)
certifies $C_- > 0.996$, $\Delta < 1.01$ at $(\omega, g, r) = (1024, 32, 1/32)$,
and exact closed forms $C_- = e^{-2}(1 - e^{-2})/2$,
$C_+ = (1 - e^{-2})/2$, $\Delta = e^2 < 8$ at $(\omega, g, r) = (1, 1, 1)$.

## 2. Mirror geometry, particle–hole glide, and two-time infrared bound

On $\Lambda = (\mathbb{Z}/L\mathbb{Z})^n$ with $L = 2(d + 1) = 4k + 2$
($d \ge 2$ even), the intracell sign $p_x = (-1)^{\sum_j x_j}$ and intercell
$\pi$-flux sign $s_j(x) = (-1)^{\sum_{i < j} x_i}$ define a simple signed
graph whose plaquette flux is $-1$ around every coordinate square
([`Mirror/Geometry.lean`](../Mirror/Geometry.lean),
[`Mirror/Arcs.lean`](../Mirror/Arcs.lean)). Translating by one cell along any
axis, exchanging particles and holes with an alternating sign, and reversing
all oscillators preserves the zero-field Hamiltonian at every cutoff $K$ while
reversing total charge $Q_{\mathrm{tot}}$, proving exact half filling
$\langle Q_{\mathrm{tot}} \rangle = 0$ without assuming bipartiteness
([`Mirror/Change.lean`](../Mirror/Change.lean), [`Mirror/Glide.lean`](../Mirror/Glide.lean)).

Cutting perpendicular to any axis $i$ between layers $o - 1$ and $o$ (and at
the antipodal cut $o + d$ and $o + d + 1$, using evenness of $d$), the mirror
sign $\rho_x = (-1)^l s_i(x)$ folds the finite section into two identical
halves joined across both faces by the positive-definite channel matrix
$t (\mathbf{1}\mathbf{1}^\top + \xi I) / \sqrt{m}$
([`Mirror/Reflect.lean`](../Mirror/Reflect.lean),
[`Mirror/Fold.lean`](../Mirror/Fold.lean),
[`Mirror/Beam.lean`](../Mirror/Beam.lean),
[`Mirror/Sheet.lean`](../Mirror/Sheet.lean)).

Because the Hamiltonian contains only single-electron hopping, reflection
positivity acts directly on **two-time** pair insertions built from orbital-sum
operators $a_{x\sigma}^\pm$ in time bins of width $\delta$:

$$
\mathcal{B}_w(f)
  = \sum_{x, \alpha, \alpha', p = \pm 1}
    f_x w_{\alpha\alpha'} p\, a_{x\uparrow}^p(\alpha) a_{x\downarrow}^p(\alpha').
$$

Using CAR on the boundary transmission modes, the face commutator identity
([`Mirror/KernelCar.lean`](../Mirror/KernelCar.lean),
[`Mirror/KernelCost.lean`](../Mirror/KernelCost.lean)) retains mixed contractions
sharing a single time label as negative semidefinite squares, yielding the
finite-cutoff Dirichlet infrared bound

$$
Q_w(\mathcal{L} v)
  \le \frac{2 m}{\delta^2 t^2} \Bigl(\sum_{\alpha, \alpha'} w_{\alpha\alpha'}^2\Bigr)
      \sum_{x, j} (v_x - v_{x + e_j})^2
$$

for every real potential $v$ ([`Mirror/Infrared.lean`](../Mirror/Infrared.lean)).
Sampling $N$ windows of length $s = 65536$ ($N s \le \beta$) with
$M(u) = \exp[-u/2 - r^2(1 + e^{-\omega u})]$ gives Dirichlet coefficient at
most $0.251 / (m J N s)$ uniformly in $K$ ([`Mirror/Bins.lean`](../Mirror/Bins.lean),
[`Mirror/Riemann.lean`](../Mirror/Riemann.lean),
[`Mirror/Windows.lean`](../Mirror/Windows.lean)).

## 3. Cutoff-uniform reduction to equal time and 3D pair condensation

To remove the time separation without incurring any factor growing with phonon
rank $K$, one detaches all hopping edges incident on a single site $i$
($\lVert B_i \rVert \le 4096 t$) and compares the partition function against a
decoupled one-site oscillator retaining half of $h_i$
([`Mirror/Disconnect.lean`](../Mirror/Disconnect.lean),
[`Mirror/Cold.lean`](../Mirror/Cold.lean)). This yields the cutoff- and
volume-uniform excitation bound $q_i = \langle 1 - P_i \rangle \le (2 \times 10^5 t)^2$,
where $P_i$ projects onto the local oscillator vacuum with zero or two
electrons. Padding every non-adjacent window pair by $s / 2$ of free heat on
both sides suppresses excited local states via exact matrix-unit identities
([`Mirror/Discard.lean`](../Mirror/Discard.lean),
[`Mirror/Amplitude.lean`](../Mirror/Amplitude.lean),
[`Mirror/Reset.lean`](../Mirror/Reset.lean)), transferring $Q_w(f)$ to the
equal-time averaged correlation $C_N(\sum_x f_x A'_x, \sum_x f_x A'_x)$ up to
$10^{-12} (\sum_x \lvert f_x \rvert)^2$.

A Schrieffer–Wolff orthogonal conjugation $e^{t S} H e^{-t S}$ with local
resolvent generators $S_e = M_e - M_e^\top$ produces the exact second-order
link operator $-W_e = w_e^2 [B_K (Z_i Z_j - 1) - C_K (X_i X_j - Y_i Y_j)] P_e$
with cubic error bounded linearly in the edge count ([`Mirror/Exchange.lean`](../Mirror/Exchange.lean),
[`Mirror/Sandwich.lean`](../Mirror/Sandwich.lean)). Testing against an aligned
product trial state ($P_i = X_i = 1$) constructed directly in Fock space
([`Mirror/Aligned.lean`](../Mirror/Aligned.lean),
[`Mirror/Price.lean`](../Mirror/Price.lean)) gives the thermal variational bound

$$
\sum_{ij\text{ edge}} w_{ij}^2 (1 + \Delta z_{ij} - 2 x_{ij}) \le 0.0101\, m V
$$

([`Mirror/Score.lean`](../Mirror/Score.lean)). Combining Bell-projector star
bounds $\sum_{j \sim i} \langle B_j \rangle \le D + 1$
([`Mirror/Bell.lean`](../Mirror/Bell.lean), [`Mirror/Star.lean`](../Mirror/Star.lean))
with the intracell odd-charge inequality $Z_* \ge (1 - 3\epsilon) V$ for $m = 3$
([`Mirror/Odd.lean`](../Mirror/Odd.lean)) bounds the intracell transverse
moment from below ($X_* / U_* \ge 0.44, 0.433, 0.3801$ across the four rows,
[`Mirror/Rows.lean`](../Mirror/Rows.lean)) and bounds the linearly corrected
double commutator $D$ from above ([`Mirror/Respond.lean`](../Mirror/Respond.lean),
[`Mirror/Budget3D.lean`](../Mirror/Budget3D.lean)).

A discrete time-average inequality
$(2 a - a^2) G(F) - (a^2 N s / 4) D(F) \le C_N(F, F)$
([`Mirror/Chain.lean`](../Mirror/Chain.lean),
[`Mirror/Moment.lean`](../Mirror/Moment.lean)) combined with an explicit 3D
torus current of squared norm $\le 0.2825$ ([`Plaquette/EnergyFlow.lean`](../Plaquette/EnergyFlow.lean),
[`Mirror/Green.lean`](../Mirror/Green.lean)) places a macroscopic weight in the
uniform mode ([`Mirror/Cubic.lean`](../Mirror/Cubic.lean)). Restoring the physical
pair annihilator $P = e^{-2 r^2} L_- + R$ via charge neutrality and $R^\top R \ge 0$
proves $\langle P^\dagger P \rangle \ge 0.0038$ ($m = 3, \omega = 1024$) and
$\ge 0.00003$ ($m = 32, \omega = 1$) uniformly in $L$ and eventually in $K$
([`Mirror/Restore.lean`](../Mirror/Restore.lean),
[`Mirror/CutOrder.lean`](../Mirror/CutOrder.lean)).

## 4. Cutoff removal and 3D positive-temperature stiffness

At fixed box, temperature, and Peierls field $A$, Galerkin compression
monotonicity gives $\lVert E_M(s) - E_K(s) \rVert_2^2 \le Z_M(2 s) - Z_K(2 s)$
in the real Hilbert–Schmidt space $\ell^2(\Omega^2)$, while a cutoff-independent
trace-class majorant $Z_K(s) \le e^{16 s \lvert t \rvert b} [4 / (1 - e^{-s\omega})]^{m V}$
yields strong convergence to an unconditional full-Fock heat semigroup whose
right derivative at $0$ recovers $-H$ on every finite block
([`Mirror/Compression.lean`](../Mirror/Compression.lean),
[`Mirror/Dominated.lean`](../Mirror/Dominated.lean),
[`Mirror/Semigroup.lean`](../Mirror/Semigroup.lean),
[`Mirror/Origin.lean`](../Mirror/Origin.lean)). Extending complex fields into a
strip yields real-analytic free energies $F_L(s A)$ after cutoff removal
([`Mirror/ComplexCap.lean`](../Mirror/ComplexCap.lean),
[`Mirror/Normal.lean`](../Mirror/Normal.lean),
[`Mirror/Partition.lean`](../Mirror/Partition.lean)).

For 3D stiffness under $\beta \le L$, two parallel cuts detect pair-charge
winding across a slab: long-time transverse reflection shows that parallel
layers correlate at level $\ge 0.003$ while their difference is bounded by
$2 u^2$ with $u^2 = (m \beta J L)^{-1}$ ([`Mirror/Slab.lean`](../Mirror/Slab.lean),
[`Mirror/LongTime.lean`](../Mirror/LongTime.lean),
[`Mirror/Plates.lean`](../Mirror/Plates.lean)). An eight-label crossing
estimate yields a finite-angle partition-function loss at angle $40000 u$
([`Mirror/Eight.lean`](../Mirror/Eight.lean),
[`Mirror/Defect.lean`](../Mirror/Defect.lean),
[`Mirror/Witness.lean`](../Mirror/Witness.lean)), which passes via dyadic
doubling to the zero-angle free-energy curvature $\Upsilon_L \ge 10^{-34} m J$
without differentiating a Trotter limit ([`Mirror/Force.lean`](../Mirror/Force.lean),
[`Mirror/Stiffness.lean`](../Mirror/Stiffness.lean)). A three-matrix arithmetic
reflection inequality transfers $\Upsilon_L$ to arbitrary static transverse
profiles $f$ ([`Mirror/Duplex.lean`](../Mirror/Duplex.lean),
[`Mirror/Arithmetic.lean`](../Mirror/Arithmetic.lean),
[`Mirror/Thermal.lean`](../Mirror/Thermal.lean)).

## 5. Two-dimensional and three-dimensional joint zero-temperature ODLRO

In two dimensions, the single-site Green function diverges logarithmically with
$L$, so positive-temperature condensation is replaced by a finite-range
decomposition using the first $N + 1$ terms of the binomial random-walk series
([`Mirror/Fraction.lean`](../Mirror/Fraction.lean),
[`Mirror/WalkBound.lean`](../Mirror/WalkBound.lean),
[`Mirror/Residue.lean`](../Mirror/Residue.lean)). The low-momentum piece has
uniform Dirichlet energy $\le 0.33$ while the remainder is a convex combination
of walks of length $N + 1$ to $2 N + 1$, giving a lower bound $\ge 0.007$ on
the residue-averaged pair correlation whenever $\beta J \ge 10^{14} (N + 1)^2$,
$\beta \ge 2 \times 10^7$, and $d \ge 2 N + 2$ ([`Mirror/Budget2D.lean`](../Mirror/Budget2D.lean),
[`Mirror/Planar.lean`](../Mirror/Planar.lean)).

To upgrade cell-averaged signals to every individual orbital pair $(a, b)$,
[`Mirror/LocalSinglet.lean`](../Mirror/LocalSinglet.lean) and
[`Mirror/Each.lean`](../Mirror/Each.lean) bound the two-orbital antisymmetric
projector by $10^{-10}$ for $\beta J \ge 10^{17}$, forcing every orbital pair
to agree with the cell average up to $5 \times 10^{-5}$. Compactness extracts a
common refinement along every proper joint filter $(L, \beta) \to (\infty, \infty)$
([`Mirror/Signal.lean`](../Mirror/Signal.lean)). Finally, an orbital-difference
infrared bound using the weak channel $\xi > 0$ forces the spatial difference
$\langle d_{0a}^\dagger d_{(z + e_i) b} \rangle - \langle d_{0a}^\dagger d_{zb} \rangle$
to vanish along the cofinite filter, yielding uniform convergence in every
direction to a constant $\ge 0.006 e^{-4 r^2}$
([`Mirror/OrbitalPrice.lean`](../Mirror/OrbitalPrice.lean),
[`Mirror/Lists.lean`](../Mirror/Lists.lean),
[`Mirror/PointCriterion.lean`](../Mirror/PointCriterion.lean),
[`Mirror/PointOrder.lean`](../Mirror/PointOrder.lean)).

## 6. Real-time dynamics, Ward identity, and equality of static and optical stiffnesses

In the interaction picture removing the unbounded on-site atomic term,
induction on edge distance proves a Lieb–Robinson locality bound independent of
volume and phonon rank ([`Mirror/Lieb.lean`](../Mirror/Lieb.lean),
[`Mirror/Response.lean`](../Mirror/Response.lean)). Heat-polynomial
approximation constructs the strongly continuous unitary group
$e^{\mathrm{i} s H} = C(s) + \mathrm{i} S(s)$ on the full kernel Hilbert space
and identifies the cutoff-removed stress and real-time current commutators
([`Mirror/Clamp.lean`](../Mirror/Clamp.lean),
[`Mirror/Unitary.lean`](../Mirror/Unitary.lean),
[`Mirror/KernelTrace.lean`](../Mirror/KernelTrace.lean)).

At every fixed imaginary frequency $\eta > 0$, spatial and temporal sums converge
absolutely in every joint local limit, and Matsubara-harmonic reflection proves
$K_j(0, \mathrm{i}\eta) \le K_j(p e_i, \mathrm{i}\eta)$ for $i \ne j$ and all
$p \in \mathbb{R}$ ([`Mirror/H33.lean`](../Mirror/H33.lean),
[`Mirror/Matsubara.lean`](../Mirror/Matsubara.lean),
[`Mirror/Peak.lean`](../Mirror/Peak.lean)). Monotonicity in $\eta$ plus
continuity in $p$ at fixed $\eta > 0$ implies that any $\eta$-uniform lower
bound $K_j(0, \mathrm{i}\eta) \ge c$ automatically forces existence of
$K_j^{\mathrm{st}}(p) = \lim_{\eta \downarrow 0} K_j(p e_i, \mathrm{i}\eta) \ge c$
and $\lim_{p \to 0} K_j^{\mathrm{st}}(p) = K_j^{\mathrm{st}}(0) = \lim_{\eta \downarrow 0} K_j(0, \mathrm{i}\eta)$
([`Mirror/StaticLimit.lean`](../Mirror/StaticLimit.lean)).

To establish $K_j(0, \mathrm{i}\eta) \ge 10^{-8} m J$, a finite-box Ward
identity equates the screened density form $D_\eta(Q_f)$ to the gradient
current response ([`Mirror/WardFinite.lean`](../Mirror/WardFinite.lean)). Using
pointwise ODLRO to build a Gaussian-filtered skew pair average $M$ that moves
slowly in real time and retains correlation $\ge 0.01$ with every orbital pair
([`Mirror/SmearRT.lean`](../Mirror/SmearRT.lean),
[`Mirror/BlurLoss.lean`](../Mirror/BlurLoss.lean),
[`Mirror/ReserveY.lean`](../Mirror/ReserveY.lean)), a Cauchy–Schwarz comparison
bounds $D_\eta(Q_f)$ below in terms of the two-time infrared cost $p$ of $f$
([`Mirror/DensityLower.lean`](../Mirror/DensityLower.lean)). Testing on a
bipolar rectangular rod of longitudinal scale $R$ and transverse width
$W = 2^{R^3}$ (with Dirichlet cost $\le 4 R^5 V_\perp$ from an explicit
longitudinal primitive and single-clock transverse reflection lower bound)
gives $D_\eta(Q_f) / (4 R V_\perp) \ge 10^{-8} m J$ eventually along the joint
filter ([`Mirror/FocusClock.lean`](../Mirror/FocusClock.lean),
[`Mirror/RodPotential.lean`](../Mirror/RodPotential.lean),
[`Mirror/TrialLower.lean`](../Mirror/TrialLower.lean)). Sending $R \to \infty$
after the joint local limit converges the normalized gradient overlaps to
$\delta_{ij} \delta_{kj}$, yielding $K_j(0, \mathrm{i}\eta) \ge 10^{-8} m J$
for every $\eta > 0$ ([`Mirror/NormLimit.lean`](../Mirror/NormLimit.lean),
[`Mirror/Optical.lean`](../Mirror/Optical.lean), [`Mirror/H3.lean`](../Mirror/H3.lean)).

## 7. Uniform single-electron and non-singlet spin gaps

At zero external field on every finite periodic box, mark single-occupancy
sites diagonally in the displaced basis and expand powers of the shifted Euler
kernel $(I - \tau H)^k$ only where marks mismatch across a time slice
([`Mirror/Single.lean`](../Mirror/Single.lean),
[`Mirror/TwoRoutes.lean`](../Mirror/TwoRoutes.lean),
[`Mirror/Strand.lean`](../Mirror/Strand.lean)). Controlling row sums by the
maximum incident absolute hopping $T = \max_i \sum_{e \ni i} \lvert t w_e \rvert \le 1024 t$
excludes every eigenstate below $y + \sigma \lvert q \rvert$ ($\sigma = 1/2 - 16 T \ge 0.49$)
from spin-imbalance sector $q = N_\uparrow - N_\downarrow$ and below $y + \sigma$
from all odd-electron states ([`Mirror/Powers.lean`](../Mirror/Powers.lean),
[`Mirror/Exclude.lean`](../Mirror/Exclude.lean)). Acting with the electronic
spin-raising and lowering ladders (which commute with the zero-field
Hamiltonian) forces every even-electron state orthogonal to all spin singlets
above $y + 2\sigma$ ([`Mirror/Ladder.lean`](../Mirror/Ladder.lean),
[`Mirror/SpinSubspace.lean`](../Mirror/SpinSubspace.lean),
[`Mirror/Gap.lean`](../Mirror/Gap.lean)). Finally, an oscillator trapping bound
shows that lowest-energy finite-section singlets suffer no norm escape to high
phonon levels, converging along a diagonal subsequence to a normalized full-Fock
singlet with vanishing Galerkin residual norm ([`Mirror/Trapping.lean`](../Mirror/Trapping.lean),
[`Mirror/HouseBound.lean`](../Mirror/HouseBound.lean),
[`Mirror/Attain.lean`](../Mirror/Attain.lean)).
