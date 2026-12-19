"""Finite checks of the missing-row tests and the sharing of flags.

No construction of the (enormous) set of operations in a centralizer is
attempted. The independent finite tests concern the witness structures.
"""
from itertools import product

if not __debug__:
    raise SystemExit("Run the checks with Python optimizations disabled.")


def square(m):
    D = list(range(m))
    base, alpha, beta = -1, -2, -3
    X = set(D+[base, alpha, beta])
    W = [({base}, {base}, 0), ({alpha}, {beta}, 1)]
    for i, j in product(range(2), repeat=2):
        factors = [X.copy(), X.copy()]
        factors[i].remove((alpha, beta)[i])
        factors[j].remove(0)
        W.append((*factors, 0))
    R = {(x, y, t) for L, H, t in W for x in L for y in H}
    assert R == {(x, y, int((x, y) == (alpha, beta)))
                 for x, y in product(X, repeat=2) if (x, y) != (0, 0)}
    sizes = [len(X), 2, len(W)] + [sum(len(w[l]) for w in W) for l in range(2)]
    k = 1+sum(n-1 for n in sizes)
    assert k == 9*m+27
    P = list(product(D, repeat=2))
    for d, e in P:
        cells = [((u+d) % m, (v+e) % m) for u, v in P]
        assert len(set(cells)) == m*m and (0, 0) in cells
    if m == 2:
        # Enumerate every box list. Compute the simultaneous possibilities
        # of the first and second output independently of the selector.
        def comb(col):
            for i, answer in enumerate((alpha, beta)):
                if all((v-z[i]) % m == col[0] and v in D for z, v in zip(P, col)):
                    return answer
            return base
        for w in product(range(6), repeat=4):
            possible = [{comb(col) for col in product(*(W[j][i] for j in w))}
                        for i in range(2)]
            if 0 in w:
                assert possible == [{base}, {base}]
            assert any(u >= possible[0] and v >= possible[1] and t == 0 for u, v, t in W)
        print('Square: all', 6**4, 'box lists lift.')
    print('Square m', m, '| pointed sizes', sizes, '| k', k, '| trial', m*m)


def tree(r):
    nodes = {}
    def divide(S, address):
        if len(S) == 1:
            nodes[address] = S
        else:
            divide(S[:len(S)//2], address+'0')
            divide(S[len(S)//2:], address+'1')
            nodes[address] = S
    divide(tuple(range(r)), '')
    return nodes


def marks(addr, width):
    depth = len(addr)
    color = (depth % 2)*2 + int(addr[-1:] == '1')
    bits = addr.ljust(width, '0')
    return tuple((kind, depth, color, ''.join(z for i, z in enumerate(bits)
                  if (i >> color) % 2 == bit)) for bit, kind in enumerate('ZU'))


def grid(r, m):
    nodes = tree(r)
    P = list(product(range(m), repeat=r))
    n = len(P)
    width = max(map(len, nodes))
    all_marks = {j: marks(j, width) for j in nodes}
    assert len(set(all_marks.values())) == len(nodes)
    shifts = {tuple((z[i]+d) % m for z in P): i for i in range(r) for d in range(m)}
    assert len(shifts) == r*m
    universe = (1 << n)-1
    full = {}
    for j, S in nodes.items():
        fibres = [sum(1 << i for i, z in enumerate(P) if tuple(z[a] for a in S) == w)
                  for w in product(range(m), repeat=len(S))]
        full[j] = [all(mask & fibre for fibre in fibres) for mask in range(1<<n)]
    pairs = 0
    for j, S in nodes.items():
        if len(S) == 1:
            continue
        for left, right in product(range(1<<n), repeat=2):
            # Parent with largest permitted q-set. Smaller ones cannot
            # turn a failed full-projection test into a success.
            assert not full[j][left | right] or full[j+'0'][left] or full[j+'1'][right]
            pairs += 1
    # Independent tests on the overlapping flag alphabets.
    out = {}
    for j, S in nodes.items():
        Z, U = all_marks[j]
        leaf = len(S) == 1
        for f in product((Z, U, 'V') if leaf else (Z, U), repeat=n):
            mask = sum(1 << i for i, z in enumerate(f) if z != Z)
            result = full[j][mask]
            if leaf and (Z not in f or U not in f):
                result = bool(mask)
            assert out.setdefault(f, result) == result
            if Z in f and U in f:
                assert all(kt != (Z, U) for k, kt in all_marks.items() if k != j)
    for (values, i) in shifts.items():
        j = next(k for k, S in nodes.items() if S == (i,))
        Z, U = all_marks[j]
        readout = tuple(Z if d == 0 else U if d == 1 else 'V' for d in values)
        assert not out[readout]
    assert full[''][universe] and sum(full['']) == 1
    print('Grid', r, 'x', m, '| places', n, '| q pairs', pairs, '| ordinary flags', len(out))


def names(r):
    nodes = tree(r)
    b = max(map(len, nodes))
    codes = {j: marks(j, b) for j in nodes}
    assert len(set(codes.values())) == len(nodes)
    for j in nodes:
        if j+'0' not in nodes:
            continue
        colors = {codes[k][0][2] for k in (j, j+'0', j+'1')}
        assert len(colors) == 3
        for kinds in product(range(2), repeat=3):
            missed = [t for t in range(16)
                      if all((t >> c) % 2 != v for c, v in zip(colors, kinds))]
            assert len(missed) == 2
    print('Address test', r, 'leaves |', len(nodes), 'nodes |',
          len({x for code in codes.values() for x in code}), 'different names')


def equalizers():
    # Random operations are unnecessary here. Exhaust all binary operations
    # on four letters, with 0 absorbing and image in {0,1}, such that
    # {0,2} and {0,3} are closed. Every permitted choice on mixed lists
    # must extend, including outputs illegal in both sets.
    sets = [{0, 2}, {0, 3}]
    letters = list(range(4))
    a = lambda x: (x, 0)
    maps = [a]+[(lambda x, L=L: (x, int(x not in L))) for L in sets]
    operations = conflicts = 0
    for values in product(range(2), repeat=9):
        def op(x, y):
            return 0 if not x or not y else values[(x-1)*3+y-1]
        if any(op(x, y) not in L for L in sets for x, y in product(L, repeat=2)):
            continue
        table = {}
        for f in maps:
            for x, y in product(letters, repeat=2):
                ans = f(op(x, y))
                assert table.setdefault((f(x), f(y)), ans) == ans
        for f, L in zip(maps[1:], sets):
            assert {x for x in letters if a(x) == f(x)} == L
        operations += 1
        conflicts += bool(op(2, 3) or op(3, 2))
    assert conflicts
    print('Two copies:', operations, 'extensions |', conflicts, 'with illegal mixed outputs')


if __name__ == '__main__':
    square(2)
    square(12)
    grid(2, 2)
    grid(3, 2)
    grid(2, 3)
    equalizers()
    names(231)
    names(32769)
