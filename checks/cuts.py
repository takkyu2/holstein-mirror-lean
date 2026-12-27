#!/usr/bin/env python3
"""Independent finite tests of the cuts and their fermion signs. No RNG."""
import argparse
from fractions import Fraction as Q
from itertools import product
from math import factorial


def cut_checks(dim, side):
    # Take the product of signs from the actual oriented adjacency table.
    assert side >= 6 and side % 4 == 2
    cells = list(product(range(side), repeat=dim))
    colour = {x: (-1)**sum(x) for x in cells}
    edges = {}
    for x in cells:
        for j in range(dim):
            y = tuple((z + (k == j)) % side for k,z in enumerate(x))
            assert (x, y) not in edges
            edges[x,y] = edges[y,x] = (-1)**sum(x[:j])
    directed = set(edges)
    counts = [0, 0, 0]
    for i in range(dim):
        for o in range(side):
            rank = {x: (x[i]-o) % side for x in cells}
            mirror = {x: tuple((2*o-1-z) % side if j == i else z
                               for j,z in enumerate(x)) for x in cells}
            left = {x for x in cells if rank[x] < side//2}
            assert left.isdisjoint(map(mirror.get, left)) and len(left)*2 == len(cells)
            # Recover r on the left by solving the relative-sign constraints
            # from ONE positively oriented seam site.
            root = tuple(o if j == i else 0 for j in range(dim))
            r = {root: edges[root,mirror[root]]}
            stack = [root]
            while stack:
                x = stack.pop()
                assert mirror[mirror[x]] == x and colour[x] == -colour[mirror[x]]
                counts[0] += 1
                for j,step in product(range(dim), (-1,1)):
                    y = tuple((z + step*(k == j)) % side for k,z in enumerate(x))
                    e = (mirror[x],mirror[y])
                    assert e in directed
                    if y in left:
                        val = -r[x]*edges[x,y]*edges[e]
                        if y not in r:
                            r[y] = val
                            stack.append(y)
                        assert r[y] == val
                        counts[1] += 1
                    else:
                        assert y == mirror[x] and r[x] == edges[x,y]
                        counts[2] += 1
            assert set(r) == left
            assert all(r[x] == (-1)**(rank[x]+sum(x[:i])) for x in left)
    return counts


def toggle(bits, m, up):
    """Fermion occupation-space operation (index 0 on the left)."""
    if bool(bits & (1<<m)) == up:
        return bits, 0
    return bits ^ (1<<m), (-1)**(bits & ((1<<m)-1)).bit_count()


def word(bits, ops):
    v = 1
    for m,up in reversed(ops):
        bits, a = toggle(bits, m, up)
        if not a:
            return 0,0
        v *= a
    return bits,v


def conjugation(nsite):
    # A genuine orbital mix, spin preserved. Nonsite-major physical order.
    n = 2*nsite
    modes = 2*n
    labels = [j for j in range(modes) if j%4 in (0,3)][::-1]
    labels += [j for j in range(modes) if j%4 not in (0,3)]
    assert len(labels) == modes
    mask = (1<<n)-1
    totals = [0,0]
    for gauge in (1,-1):
        # Obtain port signs by solving the signed one-electron equations,
        # starting in the physical state with only the right half filled.
        p = {0: (sum(1<<k for k in labels[n:]),1)}
        for u in range(1,1<<modes):
            i = u.bit_length()-1
            v = u ^ (1<<i)
            full,a = p[v]
            full,b = toggle(full, labels[i], i<n)
            assert b
            # (C†P) tensor I or P tensor (r C†), respectively.
            local = (-1)**(v & mask).bit_count()
            if i>=n:
                local *= gauge * (-1)**(v>>n).bit_count()
            elif i<n:
                local *= (-1)**(v & mask).bit_count()
            p[u] = full,a*b*local
        assert len(set(f for f,_ in p.values())) == 1<<modes
        for u,(full,a) in p.items():
            for i,j in product(range(n),repeat=2):
                if i%2 != j%2: continue
                for up in (True,False):
                    # Compare c†_i c_j with C†_i tensor C†_j etc.
                    ops = [(labels[i],1),(labels[n+j],0)]
                    if not up:
                        ops = [(labels[n+j],1),(labels[i],0)]
                    end,val = word(full,ops)
                    left,s = toggle(u&mask,i,up)
                    right,t = toggle(u>>n,j,up)
                    dst,c = p[left+(right<<n)]
                    assert val*a == gauge*c*s*t and (val == 0 or dst == end)
                    totals[0] += 1
                # For every Fock vector test both spin orders on i/2,j/2.
                if i%2: continue
                a0,b0,a1,b1 = labels[i],labels[n+j],labels[i+1],labels[n+j+1]
                pair = word(full,[(a0,1),(a1,1),(b1,0),(b0,0)])
                assert pair == word(full,[(a1,1),(b1,0),(a0,1),(b0,0)])
                assert pair == word(full,[(a0,1),(b0,0),(a1,1),(b1,0)])
                totals[1] += 2
    return totals


def interval_sign_terms(m):
    # Rigorous alternating-series enclosures. Constant 2a is 1.
    def eplus(x):
        assert 0 <= x <= 2
        v = sum(x**j/factorial(j) for j in range(m))
        return v,v + x**m/factorial(m)/(1-x/(m+1))
    for w in (1024,1):
        x = Q(2,w)
        J0 = denom = eplus(x)
        J = []
        for s in (-1,1):
            v = sum((x*s)**j/(factorial(j)*(1+j*w)) for j in range(m))
            tail = (denom[1]-denom[0])/(1+m*w)
            J.append(((v-tail)/J0[1],(v+tail)/J0[0]))
        lo,hi = J[1][0]/J[0][1],J[1][1]/J[0][0]
        assert lo > 1 and hi < (Q(101,100) if w==1024 else 8)
        if w==1:
            assert lo <= denom[1] and denom[0] <= hi
        assert all(h-l < Q(1,10**35) for l,h in [*J,(lo,hi)])
        print("omega",w,"C- %.15g C+ %.15g Delta %.15g (each width < 1e-35 before rounding)" %
              (J[0][0],J[1][0],lo))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lengths",nargs="+",type=int,required=True)
    parser.add_argument("--sites",type=int,required=True)
    parser.add_argument("--terms",type=int,required=True)
    args = parser.parse_args()
    print("seed none (exhaustive), lengths",args.lengths,"sites",args.sites,"terms",args.terms)
    for d,L in product((3,2),args.lengths):
        print("cuts d L",d,L,"cells, directed interior links, cut links",*cut_checks(d,L))
    print("occupation basis, link actions and spin orders",*conjugation(args.sites))
    interval_sign_terms(args.terms)
    print("PASS")
