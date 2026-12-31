#!/usr/bin/env python3
"""Finite checks of the doubly exponential IPL stage construction, n = 1,2.
Run with python3.9 or later, standard library only.
This verifies local clauses, both lifts, transfers P for the assigned names,
and bounded-budget witnesses on the proposed failed initial segment.
Supplement to Appendix C of The complexity of intuitionistic modal logic by modal depth.
Execute with python3 ik-round-check.py. No arguments or packages are required.
The proof for general n uses IPL interpolation, not implemented here.
"""
from collections import defaultdict
from itertools import product, combinations


def bits(m):
    while m:
        a = m & -m
        yield a.bit_length() - 1
        m ^= a


def join(xs):
    mask = 0
    for x in xs:
        mask |= x
    return mask


def require(ok, tag):
    if not ok:
        raise AssertionError(tag)


def check(n):
    L = 2**n
    N = 2**L
    Horizon = N+n-2
    # No infinite-budget component has an edge to a finite one.
    INF = Horizon+2
    forced = defaultdict(int)
    Sigma = tuple(product(range(2), repeat=2))

    def local(b, c):
        return (c[0] != c[1]) if b == (1, 0) else (c[0] == c[1])

    J = tuple((b, c) for b, c in product(Sigma, repeat=2) if local(b, c))
    words = [w for j in range(1, n+1) for w in product(range(2), repeat=j)]

    def number(w):
        return sum(b << i for i, b in enumerate(w))

    def letter(time, i):
        if time >= N-1:
            return (1, 1)
        return ((time >> i) & 1, ((time+1) >> i) & 1)

    index = {}
    labels = defaultdict(int)
    up, edges, cost = [], [], []

    def node(key, atoms, remaining, parent=None):
        i = index[key] = len(up)
        up.append(1 << i)
        edges.append(0)
        cost.append(remaining)
        for p in atoms:
            labels[p] |= 1 << i
        if parent is not None:
            up[index[parent]] |= 1 << i

    def link(u, v):
        edges[index[u]] |= 1 << index[v]

    def address(w):
        return [('m', i, b) for i, b in enumerate(w)] + (['mf'] if len(w) == n else [])

    full = [tuple(enumerate(w, 1)) for w in words]
    for k in range(Horizon+1):
        remaining = Horizon-k
        own = full
        if remaining < n:
            own = [tuple(zip(indices, vals)) for length in range(1,remaining+1)
                    for indices in combinations(range(1,n+1), length)
                    for vals in product(range(2), repeat=length)]
        for kind, lists in [('machine', [()]), ('own', own), ('opposite', full)]:
            opposite = kind == 'opposite'
            phase = (k%2) ^ int(opposite)
            for gamma in lists:
                comp = (k, (kind,gamma) if gamma else ())
                j = gamma[-1][0] if gamma else 0
                if gamma:
                    base = [('D', phase, j)] + [('g', i-1, b) for i, b in gamma]
                    if j == n:
                        if len(gamma) < n:
                            b = c = (0, 0)
                        else:
                            a = number(tuple(v for i,v in gamma))
                            time = 0 if opposite else k
                            b = letter(time, a)
                            c = letter(time, a+1) if a+1 < L else next(c for c in Sigma if local(b, c))
                        base.append(('R', b, c))
                    budget = INF if opposite or remaining>=n else remaining-len(gamma)
                else:
                    base = ['M', ('H', phase)]
                    budget = remaining
                start = len(up)
                for row in range(int(opposite),3):
                    attrs = [] if gamma else (
                        (['A'] if row else []) + (['t', 'zi', 'zo'] if row == 2 else []))
                    if not gamma and row == 2:
                        attrs += [('f', j) for j in range(1, n)]
                    node((comp, row, ()), base+attrs, budget,
                         None if row == int(opposite) else (comp, row-1, ()))
                    for w in words:
                        a = base+attrs+address(w)
                        if not gamma:
                            a += ['t'] + (['zi'] if row == 1 else ['zo'])
                            if len(w) == n:
                                a.append(('V', letter(k, number(w))))
                            if row == 1:
                                a += [('L', j) for j in range(1, len(w)+1)]
                                a += [('f', j) for j in range(1, len(w))]
                            else:
                                a += [('f', j) for j in range(1, n)]
                        node((comp, row, w), a, budget, (comp, row, w[:-1]))
                    if gamma:
                        prev = (k, (kind,gamma[:-1]) if len(gamma)>1 else ())
                        for w in [()] + words:
                            link((prev, row, w), (comp, row, w))
                if not opposite and remaining<n and len(gamma)==remaining:
                    for p in range(j+1,n+1):
                        for value in (0,1):
                            forced[phase,p,value] |= (1<<len(up))-(1<<start)
        # Dummy with a reflexive loop.
        for w in [()] + words:
            a = ['M', 'A', 't', 'zi', 'zo', ('H', 0), ('H', 1)]
            a += [('V', b) for b in Sigma] + address(w)
            key = ((k, None), 2, w)
            node(key, a, INF, ((k, None), 2, w[:-1]) if w else None)
            link(((k, ()), 2, w), key)
            link(key, key)
        if k:
            for w in [()] + words:
                for r, s in ((1, 0), (2, 1), (2, 2)):
                    link(((k-1, ()), r, w), ((k, ()), s, w))

    # Both relations are topologically ordered, except reflexive edges.
    for rel in (up, edges):
        for i in reversed(range(len(rel))):
            for j in bits(rel[i]):
                require(j >= i, 'Order')
                rel[i] |= rel[j]
    for i, succ in enumerate(edges):
        future_edges = join(edges[j] for j in bits(up[i]))
        for j in bits(succ):
            require(not (edges[j] & ~succ), 'Transitivity')
            require(not (up[j] & ~future_edges), 'B')
            require(all(edges[k] & up[j] for k in bits(up[i])), 'F')

    all_worlds = (1 << len(up)) - 1

    def imp(a, b):
        return sum(1 << i for i, c in enumerate(up) if not c & (a & ~b))

    def meet(xs):
        return all_worlds ^ join(all_worlds ^ x for x in xs)

    def persistence(name, m):
        require(all(not (up[i] & ~m) for i in bits(m)), ('Persistence', name))

    for p, mask in labels.items():
        persistence(p, mask)

    def entails(a, b, tag):
        require(not (a & ~b), (tag, list(bits(a & ~b))[:4]))

    # At nonterminal nodes use only targets with sufficient stage budget.
    lower = [(join(1 << j for j in bits(edges[i]) if cost[j] >= cost[i]-1)
              if cost[i] else 0) for i in range(len(up))]
    active = sum(1 << i for i, r in enumerate(cost) if r)
    for i in bits(active):
        future_edges = join(lower[j] for j in bits(up[i]))
        for j in bits(lower[i]):
            require(not (up[j] & ~future_edges), 'Budget B')
            require(all(lower[k] & up[j] for k in bits(up[i])), 'Budget F')

    def pre(a, rel):
        return sum(1 << i for i, suc in enumerate(rel) if a & suc)

    def box(a, global_rule=False):
        m = all_worlds if global_rule else imp(pre(~a, edges), 0)
        persistence('box', m)
        entails(m, all_worlds ^ pre(~(a & m), edges), 'Box transfer')
        entails(active & ~m, all_worlds ^ imp(pre(~a, lower), 0), 'Box witness')
        return m

    def dia(a, patch=0):
        m = pre(a, edges) | patch
        persistence('diamond', m)
        entails(pre(a | m, edges), m, 'Diamond transfer')
        entails(active & m, pre(a, lower), 'Diamond witness')
        return m

    x = labels
    M, A, t, mf, zi, zo = (x[p] for p in ['M', 'A', 't', 'mf', 'zi', 'zo'])
    W = imp(imp(A, t), t)
    patch = sum(1 << index[((Horizon, ()), 1, w)] for w in [()] + words)
    entails(M, x['H', 0] | x['H', 1], 'Phase')
    entails(M & x['H', 0] & x['H', 1], t, 'Exclusive')
    entails(M, W, 'Activation')
    entails(M & A, dia(M & W, patch), 'Step')
    entails(M & A & dia(M & t), t, 'Escape')
    for h in (0, 1):
        entails(M & A & x['H', h] & dia(M & x['H', h]), t, 'Toggle')

    entails(mf, box(mf), 'Full flag')
    for name in ('m', 'g'):
        for i in range(n):
            entails(x[name, i, 0] & x[name, i, 1], 0, 'Bit')
            for e in (0, 1):
                p = x[name, i, e]
                entails(p, box(p), 'Flag')
    for j in range(n):
        start = A if not j else x['L', j]
        fail = t if not j else x['f', j]
        after = zo if j+1 == n else x['f', j+1]
        for e in (0, 1):
            entails(M & start & imp(x['L', j+1] & x['m', j, e], after),
                    fail, 'Address')
    entails(M & x['L', n], mf, 'Complete')
    entails(M & mf, join(x['V', b] for b in Sigma), 'Exists letter')
    for b, c in product(Sigma, repeat=2):
        if b != c:
            entails(M & mf & x['V', b] & x['V', c], zi & zo, 'Unique letter')
        if b[1] != c[0]:
            entails(M & A & mf & x['V', b] & dia(M & x['V', c]), zo, 'Rewrite')
    entails(M & A & mf & dia(M & zi), zo, 'Incoming')

    def pair(i, b):
        return x['g', i, b[0]] & x['m', i, b[1]]

    eq = meet(pair(i, (0, 0)) | pair(i, (1, 1)) for i in range(n))
    first = pair(0, (0, 1)) | pair(0, (1, 0))
    last = join(pair(n-1, b) for b in Sigma if b != (1, 0))
    nxt = first & last & meet(join(pair(i, b) & pair(i+1, c)
                                    for b, c in J) for i in range(n-1))
    for h in (0, 1):
        H = x['H', h]
        for j in range(n):
            for e in (0, 1):
                d = dia(x['D', h, j+1] & x['g', j, e], forced[h,j+1,e])
                if j:
                    entails(x['D', h, j], d, 'Checker child')
                else:
                    entails(M & H, t | d, 'Checker root')
        d = x['D', h, n]
        entails(d, join(x['R', b, c] for b, c in J), 'Checker choice')
        for e in (0, 1):
            guard = d & meet(x['g', j, e] for j in range(n))
            entails(guard, join(x['R', b, c] for b, c in J if
                                (b != (1, 0) if e else b[0] != b[1])), 'Ends')
        for b, c in J:
            r = d & x['R', b, c]
            for e, mask in [(b, eq), (c, nxt)]:
                query = dia(r & mask)
                for z in (zi, zo):
                    entails(M & H & mf & query, z | x['V', e], 'Read')
    # All G clauses checked above. The global box is forced throughout.
    box(all_worlds, global_rule=True)
    base = index[((0, ()), 1, ())]
    require((M & ~t) & (1 << base), 'Root fails')
    require(len(up) == {1: 150, 2: 3878}[n], 'Component size')
    require(cost[base] == Horizon, 'Root budget')
    print(f'n={n}  worlds={len(up)}  edges={sum(len(list(bits(s))) for s in edges)}'
          f'  failed stage={Horizon}  all checks passed')


if __name__ == '__main__':
    for n in (1, 2):
        check(n)
