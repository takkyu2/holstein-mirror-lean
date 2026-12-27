#!/usr/bin/env python3
"""Small, independent sign and normalization tests. No random inputs.

An unequal signed triangle, not a mirror box. The larger hopping makes
the two current insertions visible in binary64. This checks finite-rank
identities, not small-t asymptotic inequalities in the thermodynamic limit.
Use the environment from scripts/env.sh on the verification host.
"""
from itertools import product
from math import exp, factorial, sqrt
import sys

import numpy as np
import scipy
from scipy.linalg import eigh, expm, solve_sylvester
from scipy.special import eval_genlaguerre

SITES = range(3)
# A non-site-major CAR order. Spin +1 is up.
ORDER = [(1, -1), (0, 1), (2, -1), (2, 1), (0, -1), (1, 1)]
EDGES = [(0, 1, 1.125), (1, 2, -0.75), (2, 0, 0.9375)]
T = 2.0**-12
F = np.array([0.75, -0.5, 1.25])
BETA, TIME = 7.5, 0.731
RATES = (0.0375, 0.4, 3.0)
TESTS = [(1, 1), (1, 2), (1024, 1)]  # frequency, greatest occupation
STEP = 0.0002


def annihilate(mode):
    """Apply a single CAR annihilator to all bit strings."""
    m = ORDER.index(mode)
    a = np.zeros((64, 64))
    for s in range(64):
        if s & (1 << m):
            a[s ^ (1 << m), s] = (-1)**((s % (1 << m)).bit_count())
    return a


def displacement(r, k):
    """Independent Laguerre expression for a Weyl matrix."""
    w = np.empty((k+1, k+1))
    for a, b in product(range(k+1), repeat=2):
        low, high = sorted((a, b))
        z = r if a >= b else -r
        w[a, b] = (exp(-r*r/2)*sqrt(factorial(low)/factorial(high))
                   * z**(high-low) * eval_genlaguerre(low, high-low, r*r))
    return w


def maxabs(x):
    return np.max(np.abs(x), initial=0.)


def block(x, rows, cols=None):
    return x[np.ix_(rows, rows if cols is None else cols)]


def examine(omega, k):
    r = 1/sqrt(omega)
    length = (k+1)**3
    w = displacement(r, k)
    e = np.eye(k+1)
    shift = [np.kron(np.kron(w if i == 0 else e, w if i == 1 else e),
                     w if i == 2 else e) for i in SITES]
    bare = displacement(-2*r, k)
    via_unshifted = (displacement(r, 45)[:, :k+1].T
                     @ displacement(-r, 45)[:, :k+1])
    bare_error = maxabs(via_unshifted-bare)
    intermediate_error = maxabs(w.T @ w.T - bare)
    assert bare_error < 2e-14 and intermediate_error > 1e-5
    osc = omega*np.array([sum(t) for t in product(range(k+1), repeat=3)])
    car = {j: annihilate(j) for j in ORDER}
    occ = {(i, s): np.diag(a.T @ a) for (i, s), a in car.items()}
    n = np.array([occ[i, 1] + occ[i, -1] for i in SITES])
    total = n.sum(axis=0)
    singles = np.count_nonzero(n == 1, axis=0)
    spin = sum(s*x for (_, s), x in occ.items())
    raise_spin = sum(car[i, 1].T @ car[i, -1] for i in SITES)
    hops = [sum(car[j, s].T @ car[i, s] for s in (-1, 1)) for i, j, _ in EDGES]
    for e0 in hops:
        assert maxabs(raise_spin @ e0 - e0 @ raise_spin) == 0
        assert not np.any(e0 * (total[:, None]-total))
        assert not np.any(e0 * (spin[:, None]-spin))
    fock_charge = F @ (n-1)/2
    sigma = 0.5 - 16*T*max(sum(abs(wt) for i, j, wt in EDGES if a in (i, j))
                             for a in SITES)
    assert sigma > 0.49
    sectors = {}
    neutral_excited = np.inf
    err = np.zeros(6)
    # partition, stress, real time, sine, resolvents, eigen sums, density Ward sum
    data = np.zeros(4 + 3*len(RATES))
    dimensions = 0
    for count, q in sorted(set(zip(total.astype(int), spin.astype(int)))):
        rows = np.flatnonzero((total == count) & (spin == q))
        dimensions += len(rows)*length
        atom = np.diag(np.repeat(singles[rows]/2, length) + np.tile(osc, len(rows)))
        moves = [(T*wt*np.kron(block(op, rows), shift[j] @ shift[i].T), F[j]-F[i])
                 for op, (i, j, wt) in zip(hops, EDGES)]

        def ham(s):
            h = atom.astype(complex)
            for a, g in moves:
                d = np.exp(0.5j*s*g)*a
                h -= d+d.conj().T
            return h

        h = ham(0.).real
        finite_j = (ham(STEP)-ham(-STEP))/(2*STEP)
        # H(0) has diagonal entries of order omega. Each diagonal difference
        # vanishes exactly, so pair the subtractions before the division.
        finite_t = ((ham(STEP)-h)+(ham(-STEP)-h))/STEP**2
        cur = 0.5j*sum(g*(a.T-a) for a, g in moves)
        stress = sum((g/2)**2*(a+a.T) for a, g in moves)
        charge = np.repeat(fock_charge[rows], length)
        diff = charge[:, None]-charge
        err[:5] = np.maximum(err[:5], [
            maxabs(ham(1.875)-np.exp(1.875j*diff)*h),
            maxabs(cur - 1j*diff*h),
            maxabs(stress + diff**2*h),
            maxabs(finite_j-cur), maxabs(finite_t-stress)])
        vals, v = eigh(h)
        sectors[count, q] = vals[0]
        if q == 0 and 2 <= count <= 4:
            r2 = np.flatnonzero((total == count) & (spin == 2))
            plus = block(raise_spin, r2, rows)
            lam, z = eigh(plus.T @ plus)
            rot = np.kron(z[:, lam > 0.5], np.eye(length))
            ns = eigh(rot.T @ h @ rot, eigvals_only=True)[0]
            neutral_excited = min(neutral_excited, ns)
        rho = expm(-BETA*h)
        u = expm(1j*TIME*h)
        evolve = u @ cur @ u.conj().T
        err[5] = max(err[5], maxabs(u @ u.conj().T-np.eye(len(h))))

        def tr(x):
            return np.einsum('ij,ji->', rho, x)

        def comm(x):
            return tr(cur @ x - x @ cur).imag

        a = np.exp(-BETA*vals)
        weights = a[:, None]-a[None, :]
        diff_e = vals[None, :]-vals[:, None]
        strength = np.abs(v.T @ cur @ v)**2
        density = (v.T @ (charge[:, None]*v))**2
        data[:4] += (np.trace(rho), tr(stress).real, comm(evolve),
                     np.sum(weights*strength*np.sin(TIME*diff_e)))
        for ix, eta in enumerate(RATES):
            # Integrate the Heisenberg evolution by solving a Sylvester
            # equation in the occupation basis, independently of the modes.
            a0 = (eta/2)*np.eye(len(h)) - 1j*h
            integrated = solve_sylvester(a0, a0.conj().T, cur)
            kernel = weights*diff_e/(diff_e**2 + eta**2)
            data[4+3*ix:7+3*ix] += (
                comm(integrated), np.sum(kernel*strength), eta**2*np.sum(kernel*density))
    assert dimensions == 64*length
    base = min(sectors.values())
    odd = min(x for (c, q), x in sectors.items() if c % 2)
    even = min(x for (c, q), x in sectors.items() if c % 2 == 0 and q != 0)
    assert min(x for (c, q), x in sectors.items() if q == 0) == base
    assert all(x >= base+sigma*abs(q)-1e-10 for (c, q), x in sectors.items())
    assert abs(even-neutral_excited) < 1e-9 and odd-base > sigma and even-base > 2*sigma
    data /= data[0]
    stress, direct, sine = data[1:4]
    assert np.all(err < [1e-14, 1e-14, 1e-14, 5e-12, 5e-11, 2e-10])
    assert abs(direct-sine) < 2e-15 and direct > 1e-10
    print(f'omega={omega} K={k} dim={dimensions} sigma={sigma:.10g}')
    print(f'  bare residual={bare_error:.3e} extra projection error={intermediate_error:.3e}')
    print(f'  E0={base:.12g} gap_odd={odd-base:.12g} gap_even={even-base:.12g}'
          f' neutral_spin_mismatch={abs(even-neutral_excited):.3e}')
    print('  gauge, generator J, generator T, FD J, FD T, unitarity max errors',
          ' '.join(f'{x:.3e}' for x in err))
    print(f'  <T>={stress:.12g} L={direct:.12g} sine_error={abs(direct-sine):.3e}')
    previous = 0
    for eta, (res, modes, ward) in zip(RATES, data[4:].reshape(-1, 3)):
        assert abs(res-modes) < 2e-15 and abs(stress-res-ward) < 2e-15
        assert previous < ward < stress
        previous = ward
        print(f'  eta={eta:g} R={res:.12g} D={ward:.12g} resolvent_error={abs(res-modes):.3e}'
              f' Ward_error={abs(stress-res-ward):.3e}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    print('seed none, deterministic. Python', sys.version.split()[0],
          'NumPy', np.__version__, 'SciPy', scipy.__version__)
    print('signed triangle', EDGES, 't', T, 'f', F.tolist(), 'beta', BETA,
          'time', TIME, 'phase step', STEP)
    print('Finite-section diagnostics outside the mirror-lattice hopping and geometry.')
    for test in TESTS:
        examine(*test)
    print('PASS')
