#!/usr/bin/env python3
"""Independent periodic Poisson and translated gradient checks for (37)-(38).

The exact integer tests compare direct torus data against 1D correlations.
The floating-point inversion tests the energy bound separately. The large
R examples use the fixed_lower theorem's freedom to take any power-of-two
width >= R**3. They do not try to numerically realize the asymptotic state.
"""
from functools import cache
from itertools import product
from math import prod
import sys

import numpy as np

SCALES = (1, 2, 3, 4, 8, 16, 64, 256, 1024)
RADIUS = 3


def overlaps(n, r, w):
    # Correlation of the profile with itself, differenced independently
    # on each of the two arguments. The support does not wrap at these lags.
    def tent(x):
        return max(0, r-abs(x-(r-1)))

    def g(x):
        return tent(x)-tent(x-2*r)

    @cache
    def corr(a, z):
        if a != 0:
            return max(0, w-abs(z))
        return sum(g(x+z)*g(x) for x in range(4*r))

    def coord(a, z, i, k):
        b = corr(a, z)
        if a == i == k:
            return 2*b-corr(a, z-1)-corr(a, z+1)
        if a == i:
            return corr(a, z+1)-b
        if a == k:
            return corr(a, z-1)-b
        return b

    return lambda i, k, z: prod(coord(a, lag, i, k) for a, lag in enumerate(z))


def direct(n, r, w, entry):
    # l=2(d+1) with even d >= 4r+w.
    d = 2*((4*r+w+1)//2)
    l = 2*(d+1)
    shape = (l,)*n
    a = np.arange(l)
    h = sum(np.roll((a < r).astype(np.int64), i) for i in range(r))
    g = h-np.roll(h, 2*r)
    f = g
    for _ in range(n-1):
        f = np.multiply.outer(f, a < w)
    v = w**(n-1)
    assert f.shape == shape and f.sum() == 0
    assert (f*f).sum() >= r**3*v and abs(f).sum() == 2*r*r*v
    grad = [np.roll(f, -1, axis=i)-f for i in range(n)]
    assert abs(grad[0]).sum() == (grad[0]**2).sum() == 4*r*v
    assert all(abs(g).sum()*r <= 4*v for g in grad[1:])
    for z in product(range(-1, 2), repeat=n):
        for i in range(n):
            shifted = np.roll(grad[i], tuple(-x for x in z), axis=tuple(range(n)))
            for k in range(n):
                assert int((shifted*grad[k]).sum()) == entry(i, k, z)

    # Invert the positive nearest-neighbour Laplacian, fixing the zero mode.
    rates = 4*np.sin(np.pi*a/l)**2
    eigen = sum(np.ix_(*(rates for _ in range(n))))
    eigen.flat[0] = 1
    modes = np.fft.fftn(f)/eigen
    modes.flat[0] = 0
    phi = np.fft.ifftn(modes).real
    lap = sum(2*phi-np.roll(phi, 1, i)-np.roll(phi, -1, i) for i in range(n))
    err = np.max(abs(lap-f))
    assert err < 1.e-11
    form = np.sum(f*phi)
    energy = sum(np.sum((np.roll(phi, -1, i)-phi)**2) for i in range(n))
    assert abs(energy-form) < 1.e-12*form
    assert 0 < form <= 4*r**5*v
    print(f"  direct L={l} Poisson max residual={err:.3e} energy/(4 R^5 V)={form/(4*r**5*v):.8f}")


def check(n, r):
    w = 2**(r**3-1).bit_length()
    scale = 4*r*w**(n-1)
    entry = overlaps(n, r, w)
    origin = (0,)*n
    assert entry(0, 0, origin) == scale
    lags = tuple(range(-RADIUS, RADIUS+1))
    main = other = 0
    for z in product(lags, repeat=n):
        x = entry(0, 0, z)
        assert abs(x) <= scale
        assert r*abs(x-scale) <= 2*sum(map(abs, z))*scale
        main = max(main, abs(x-scale))
        for i, k in product(range(n), repeat=2):
            if i == k == 0:
                continue
            x = entry(i, k, z)
            assert abs(x)*r <= 2*scale
            assert x == entry(k, i, tuple(-b for b in z))
            other = max(other, abs(x))
    print(f"n={n} R={r:4} W={w:10} max |B00-1|={main/scale:.8g} max other={other/scale:.8g}")
    if r <= 3:
        direct(n, r, w, entry)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    print("seed none, Python", sys.version.split()[0], "NumPy", np.__version__,
          "j=0, integer lag radius", RADIUS, "direct lag radius 1")
    for n, r in product((2, 3), SCALES):
        check(n, r)
    print("PASS")
