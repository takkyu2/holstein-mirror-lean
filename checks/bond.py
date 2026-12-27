#!/usr/bin/env python3
"""High precision isolated bond, one up and one down. No effective Hamiltonian
is used in the eigensolve. Finite K, t=10^-50, different implementations
of the matrix, the two virtual sums and the uncut quadrature.
"""
from itertools import product
import sys
import mpmath as mp

DIGITS = 175
CUTOFFS = (1, 2, 4)
FREQUENCIES = (1024, 1)


def weyl(r, k):
    """Normal-ordered exponential in the occupation basis."""
    w = mp.matrix(k+1)
    for i, j in product(range(k+1), repeat=2):
        w[i, j] = mp.exp(-r*r/2)*mp.sqrt(mp.fac(i)*mp.fac(j))*mp.fsum(
            r**(i-a)*(-r)**(j-a)/(mp.fac(i-a)*mp.fac(j-a)*mp.fac(a))
            for a in range(min(i, j)+1))
    return w


def solve(w, k, t):
    # |x_up,y_down> = c^+_(x,up) c^+_(y,down)|vac>, hence all one-particle
    # moves have the same CAR sign. n,l are displaced number labels.
    r = mp.sqrt(mp.mpf(1)/w)
    shift = weyl(r, k)
    basis = list(product((0, 1), (0, 1), range(k+1), range(k+1)))
    number = {s: i for i, s in enumerate(basis)}
    h = mp.matrix(len(basis))
    for col, (x, y, n, l) in enumerate(basis):
        h[col, col] = int(x != y) + w*(n+l)
        for i, j in product(range(k+1), repeat=2):
            # Rightward moves only. Fill the reverse by transposition.
            amp = -t*shift[n, i]*shift[j, l]
            if x == 0:
                row = number[1, y, i, j]
                h[row, col] = h[col, row] = amp
            if y == 0:
                row = number[x, 1, i, j]
                h[row, col] = h[col, row] = amp

    ev, vec = mp.eigsy(h)
    lo, hi = number[0, 0, 0, 0], number[1, 1, 0, 0]
    assert vec[lo, 0]*vec[hi, 0] > mp.mpf('.49')
    assert vec[lo, 1]*vec[hi, 1] < -mp.mpf('.49')
    assert ev[0] < ev[1] <= 0 and ev[2] > mp.mpf('.99')
    # Each coefficient is counted twice, from the two spin orders.
    observed = [(ev[1]-ev[0])/(4*t*t), -(ev[1]+ev[0])/(4*t*t)]
    finite = [mp.exp(-2/mp.mpf(w))*mp.fsum(
        (s/mp.mpf(w))**(i+j)/(mp.fac(i)*mp.fac(j)*(1+w*(i+j)))
        for i, j in product(range(k+1), repeat=2)) for s in (-1, 1)]
    err = max(abs(x-y) for x, y in zip(finite, observed))
    assert err < mp.mpf('1e-60')
    return observed, err, len(basis)



if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    mp.mp.dps = DIGITS
    t = mp.mpf("1e-50")
    print("seed none, Python", sys.version.split()[0], "mpmath", mp.__version__,
          "digits", DIGITS, "t", mp.nstr(t))
    for w in FREQUENCIES:
        # Transform imaginary time to x in [0,1].
        exact = [mp.quad(lambda x: mp.exp((s*2*x**w-2)/w), [0, 1]) for s in (-1, 1)]
        ratio = exact[1]/exact[0]
        print("omega", w, "uncut C-, C+, ratio", *(mp.nstr(z, 30) for z in [*exact, ratio]))
        if w == 1:
            assert abs(ratio-mp.exp(2)) < mp.mpf("1e-130")
        else:
            assert 1 < ratio < mp.mpf("1.01")
        last = [mp.inf, mp.inf]
        for k in CUTOFFS:
            seen, error, dim = solve(w, k, t)
            diff = [abs(x-y) for x, y in zip(seen, exact)]
            assert all(a < b for a, b in zip(diff, last))
            print("  K", k, "dim", dim, "C-, C+ from levels",
                  *(mp.nstr(z, 25) for z in seen), "max discrepancy with finite sums",
                  mp.nstr(error, 5), "errors vs uncut", *(mp.nstr(z, 6) for z in diff))
            last = diff
    print("PASS")
