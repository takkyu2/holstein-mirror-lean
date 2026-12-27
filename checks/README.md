# Independent finite tests

These programs are separate from Lean. None supplies a premise, parameter
estimate or witness to the proof. They use no random samples. The files
with suffix `.out` are the captured standard outputs. All inputs are in
the source except for the three command-line options of `cuts.py`.

Run from the project root on Linux, using the single-thread settings.
Python 3.12.3, NumPy 1.26.4, SciPy 1.11.4 and mpmath 1.2.1 were used
for the matrix tests. Keep Python assertions enabled.

```bash
set -euo pipefail
source scripts/env.sh
python3 -B checks/cuts.py --lengths 6 10 14 --sites 3 --terms 48
python3 -B checks/lattice.py
python3 -B checks/bond.py
python3 -B checks/spectrum.py
python3 -B checks/rod.py
```

## Reflection and phase conventions

- [cuts.py](cuts.py) ([output](cuts.out)) solves for the relative mirror
  signs from a signed adjacency table, starting at one point of one cut.
  Both faces must satisfy the crossing condition. In a permuted occupation
  order it compares the physical and folded hopping terms and checks both
  spin orders of a pair hop. Rational tail bounds enclose the virtual
  coefficients before they are rounded for display.
- [lattice.py](lattice.py) ([output](lattice.out)) checks every plaquette
  and both the translation with a hole transformation and the winding
  gauge on periods 6, 10 and 14. It compares the exponents of the link
  phases in units of half a pair angle. It counts the terms of the
  absolute row sum by distances. The pivots of the channel matrix
  $(1+\xi\delta_{ab})$ are computed as exact fractions.
  Binary64 rounds $1+10^{-16}$ to one and would lose the small channel.

## Virtual transfer at the stated hopping

[bond.py](bond.py) ([output](bond.out)) diagonalizes a single isolated
bond in the one-up, one-down sector with 175 decimal digits and
$t=10^{-50}$. It builds the displaced matrices by normal ordering
the exponential. The lowest two eigenvectors have respectively equal
and opposite signs at the two paired vacua. The quantities
$(E_1-E_0)/(4t^2)$ and $-(E_1+E_0)/(4t^2)$ agree with the two finite
virtual sums to within $2\times10^{-72}$ in this calculation.
This tests the sign and the factor of two from the spin orders.
The log separately reports the error relative to an uncut quadrature.
At unit frequency and $K=4$ the latter errors are still about
$1.4\times10^{-4}$ and $1.0\times10^{-3}$. A fixed low cutoff does
not give the theorem's constants.

## Current response and spin sectors

[spectrum.py](spectrum.py) ([output](spectrum.out)) builds the CAR
operators on a signed triangle and uses Laguerre polynomials for
the displacements. This graph and its hopping $2^{-12}$ are separate
diagnostic inputs. The larger hopping resolves the small response in
binary64. This computation makes no assertion about the triangle's
filling or phase diagram. It tests the following identities.

1. The two derivatives of the Peierls perturbation agree with the
   charge commutators and with centered differences. The compressed
   undressed pair uses the full intermediate oscillator space. Projecting
   between the two annihilators produces a detectable error.
2. Direct matrix exponentials give the same real-time commutator as
   the sine sum. A Sylvester equation in the occupation basis integrates
   the current with positive imaginary-frequency damping. Its response agrees with
   the energy-basis sum. The difference between stress and response
   agrees with the filtered density form at three damping rates.
3. The program checks every particle-number and magnetization block.
   The lowest energy on the orthogonal complement of the spin
   singlets at magnetization zero agrees with the lowest energy at
   nonzero even magnetization. The complement is computed from the
   electronic raising matrix using its Gram matrix.

## Spatial test for the optical bound

[rod.py](rod.py) ([output](rod.out)) directly constructs the charge
on 2D and 3D tori and solves the discrete Poisson equation using FFTs.
Its energy is below the bound from a longitudinal primitive.
The shifted gradient products computed on the torus also agree
exactly with integer differences of products of one-dimensional
correlations. The latter computation reaches $R=1024$, with the
smallest dyadic width $W\ge R^3$ at each scale. The log reports
maxima over all coordinate lags from $-3$ through $3$, including
mixed directions. The convergence as $R \to \infty$ used in the theorem
is proved for every fixed lag in [NormLimit](../Mirror/NormLimit.lean).

The residuals are diagnostics for the displayed software versions.
Low-order digits can vary with numerical libraries. Only the rational
and integer comparisons here are exact.
