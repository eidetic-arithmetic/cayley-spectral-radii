"""Small exact tests complementing all_degrees_check.py. Run without -O."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import isqrt, prod


def markings():
    # (t, e) acts on the integer line by z ↦ t + (-1)^e z.
    types = []
    for d in range(2, 33):
        for a in range(d % 2, d + 1, 2):
            b = (d - a) // 2
            labels = [(j, True) for j in range(a)]
            labels += [(s * j, False) for j in range(1, b + 1) for s in [-1, 1]]
            assert (0, False) not in labels and len(set(labels)) == d
            inv = [(t if e else -t, e) for t, e in labels]
            assert set(inv) == set(labels)
            assert sum(x == y for x, y in zip(labels, inv)) == a
            assert (1, False) in labels or {(0, True), (1, True)} <= set(labels)
            assert (4 * (d - 1) == d ** 2) == (d == 2)
            types.append((a, b))
    assert set(types[:7]) == {(2, 0), (0, 1), (3, 0), (1, 1), (4, 0), (2, 1), (0, 2)}
    return len(types)


def twins():
    total = 0
    for n in range(6):
        for k in range(n + 1):
            for dom in combinations(range(n), k):
                for ran in permutations(range(n), k):
                    f, g = dict(zip(dom, ran)), dict(zip(ran, dom))
                    doubled = [f.get(i, i+n) for i in range(n)]
                    doubled += [g[i]+n if i in g else i for i in range(n)]
                    assert sorted(doubled) == list(range(2*n))
                    assert all(doubled[i] == j and doubled[n+j] == n+i for i, j in f.items())
                    total += 1
    return total


def prefixes():
    """Use the single-entry representation from Prefix.lean."""
    count = composite = 0
    for n in range(1, 7):
        for w in product([-2, -1, 1, 2], repeat=n):
            if any(a == -b for a, b in zip(w, w[1:])):
                continue
            x, y = 0, 1
            entries = [0]
            for letter in w:
                slope = abs(letter) - 1
                step = (6 if letter > 0 else -6) * (y - slope*x)
                x, y = x + step, y + slope*step
                assert abs(x) > abs(entries[-1])
                entries.append(x)
            diff = prod(abs(a-b) for a, b in combinations(entries, 2))
            m = next(j for j in range(2, diff.bit_length() + 8) if diff % j)
            assert len(set(x % m for x in entries)) == n + 1
            composite += any(m % j == 0 for j in range(2, isqrt(m)+1))
            count += 1
    assert composite
    # The converse implication for a composite modulus would be false.
    assert len({i % 6 for i in (0, 2, 3)}) == 3 and (2*3*1) % 6 == 0
    return count, composite


def windows():
    """Compare the overlap graph with actual conjugators in the regular action."""
    group = list(permutations(range(3)))
    mul = [[group.index(tuple(x[i] for i in y)) for y in group] for x in group]
    involutions = [a for a in range(1, 6) if mul[a][a] == 0]

    def overlap(s):
        graph = {(0, 0)}
        todo = [(0, 0)]
        while todo:
            x, y = todo.pop()
            for a, b in zip(s, s[1:]):
                z = mul[x][a], mul[y][b]
                if z not in graph:
                    graph.add(z)
                    todo.append(z)
        left, right = (len({p[i] for p in graph}) for i in (0, 1))
        return left == right == len(graph), left == right

    # Index 0 is identity. Conjugations act on every point of the regular set.
    perms = list(permutations(range(6)))
    valid = {(a, b): {j for j, p in enumerate(perms)
                      if all(p[mul[a][x]] == mul[b][p[x]] for x in range(6))}
             for a, b in product(involutions, repeat=2)}
    a, b = involutions[:2]
    assert len(valid[a, b]) == 48 and overlap((a, a, b, a)) == (False, True)
    assert overlap((a,)) == overlap((a, a)) == (True, True)
    good = bad = misleading = 0
    for length in range(1, 6):
        for s in product(involutions, repeat=length):
            ok, equal = overlap(s)
            possible = set(range(len(perms)))
            for pair in zip(s, s[1:]):
                possible &= valid[pair]
            assert bool(possible) == ok
            good += ok
            bad += not ok
            misleading += equal and not ok
    # Single-involution tuples use the restricted action of their C2 base.
    return good, bad, misleading


def rational_grid():
    total = 0
    for offsets in product([Q(1, 7), Q(1, 2), Q(6, 7)], repeat=5):
        r, a, d, c, s = [Q(i) + j for i, j in zip((0, 28, 45, 61, 100), offsets)]
        for x in (r+Q(1, 100), a, d, Q(53)-Q(1, 100), Q(53), Q(53)+Q(1, 100), c, s):
            for bit in (False, True):
                left = x <= 53
                lo, hi = (r, c) if left else (d if bit else a, s)
                assert lo < x <= hi and 4 * (hi-lo) <= 3 * (s-r)
                assert (x != d or left) and (x != c or not left)
                total += 1
    return total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    print("marking types", markings())
    print("doubled partial injections", twins())
    print("reduced paths and composite witnesses", prefixes())
    print("overlap tests (valid, invalid, equal orders but invalid)", windows())
    print("rational comparisons", rational_grid())
