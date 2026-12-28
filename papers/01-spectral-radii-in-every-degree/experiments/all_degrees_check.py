"""Independent finite diagnostics for all-degrees.tex. Run with Python 3.10+."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations, product
from math import factorial


IDENTITY = (1, 0, 0, 1)
BASIS = {1: (1, 3, 0, 1), -1: (1, -3, 0, 1),
         2: (1, 0, 3, 1), -2: (1, 0, -3, 1)}


def multiply(m, n):
    a, b, c, d = m
    e, f, g, h = n
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)


def reduce_matrix(m, modulus):
    return tuple(x % modulus for x in m)


def words(n, w=(), path=(IDENTITY,)):
    if not n:
        for m in range(2, 100*(len(w)+1)**3):
            points = tuple(reduce_matrix(a, m) for a in path)
            if len(set(points)) == len(path):
                yield w, m, points
                return
        raise AssertionError("prefix separation failed")
    for s in BASIS:
        if not w or s != -w[-1]:
            yield from words(n-1, w+(s,), path+(multiply(path[-1], BASIS[s]),))


def cuts(n, k, length):
    size, extra = divmod(n-(k-1)*length, k)
    assert size >= 1
    end = -length
    blocks = []
    for i in range(k):
        start = end + length
        end = start + size + (i < extra)
        blocks.append((start, end))
    assert end == n
    return blocks


def invert(label):
    return None if label is None else (label[0], -label[1])


def graph_check(n, k, length):
    """Build the whole graph of each class, including the reversed twin."""
    blocks = cuts(n, k, length)
    records = defaultdict(list)
    for w, m, points in words(n):
        key = (m, tuple((points[i], points[j]) for i, j in blocks),
               tuple(w[j:j+length] for _, j in blocks[:-1]))
        records[key].append((w, points))

    # Every entry of a word of length n is at most 4**n in absolute value.
    modulus = 2*4**n + 1

    def append(out, label):
        if label is None:
            return
        i, s = label
        m = out.pop()[1] if out and out[-1][0] == i else IDENTITY
        m = reduce_matrix(multiply(m, BASIS[s]), modulus)
        if m != IDENTITY:
            out.append((i, m))

    count = shared = repeated = 0
    for (_, ports, links), members in records.items():
        vertices, arrows = set(), {}

        def edge(x, s, y, label):
            vertices.update((x, y))
            assert arrows.setdefault((x, s), (y, label)) == (y, label)
            assert arrows.setdefault((y, -s), (x, invert(label))) == (x, invert(label))

        for w, points in members:
            for i, (a, b) in enumerate(blocks):
                for j in range(a, b):
                    edge((i, points[j]), w[j], (i, points[j+1]), (i, w[j]))
        for i, link in enumerate(links):
            path = [(i, ports[i][1])] + [(-1, i, j) for j in range(1, length)]
            path.append((i+1, ports[i+1][0]))
            for j, s in enumerate(link):
                edge(path[j], s, path[j+1], None)

        original = vertices.copy()
        for (x, s), (y, _) in list(arrows.items()):
            if s > 0:
                edge(("t", y), s, ("t", x), None)
        for x in original:
            for s in BASIS:
                if (x, s) not in arrows:
                    edge(x, s, ("t", x), None)
        for s in BASIS:
            assert {arrows[x, s][0] for x in vertices} == vertices
        assert len(arrows) == len(vertices)*len(BASIS)
        origin = (0, ports[0][0])
        destination = (k-1, ports[-1][1])
        labels = set()
        w0 = members[0][0]
        inverse_w0 = tuple(-s for s in reversed(w0))
        for w, _ in members:
            x, out = origin, []
            for s in w:
                x, label = arrows[x, s]
                append(out, label)
            assert x == destination
            assert [i for i, _ in out] == list(range(k))
            assert tuple(out) not in labels
            labels.add(tuple(out))
            for s in inverse_w0:
                x, label = arrows[x, s]
                append(out, label)
            assert x == origin and (out == []) == (w == w0)
            repeated += len(set(zip(w, w[1:]))) < n-1
            count += 1
        shared += len(members) > 1
    assert count == 4*3**(n-1) and shared and repeated
    return count, len(records), shared, repeated


def tensor_check():
    """Enumerate actual wreath group elements to check the right-action formula."""
    # C3 wr Sym(3). Local vectors have squared norm 1 after normalization.
    raw = [(2, 1, 2), (1, 2, 2), (2, 2, 1)]
    def score(x, y, c):
        return Q(sum(raw[x][b]*raw[y][(b+c) % 3] for b in range(3)), 9)

    def xi(perm, labels):
        val = 1
        for z in range(3):
            val *= raw[perm[z]][labels[z]]
        return val

    actions = list(product(permutations(range(3)), product(range(3), repeat=3)))
    for sigma, c in actions:
        expected = 1
        for x in range(3):
            expected *= score(x, sigma[x], c[x])
        actual = 0
        for pi, b in actions:
            tau = tuple(sigma[i] for i in pi)
            a = tuple((b[z]+c[pi[z]]) % 3 for z in range(3))
            actual += xi(pi, b)*xi(tau, a)
        assert Q(actual, factorial(3)*9**3) == expected
    return len(actions)**2


def energy_check():
    # Check squared normalized overlaps without taking irrational square roots.
    count = 0
    for length, denominator in product((3, 6, 17, 64, 97, 130), (2, 7, 101, 2**37)):
        def dot(i, j):
            return ((length-i)*(length-j)+i*j
                    + Q(i*(length-j)+j*(length-i), denominator))
        for i in range(length):
            assert (dot(i, i+1)**2 >=
                    (1-Q(8, length**2))**2 * dot(i, i)*dot(i+1, i+1))
            count += 1
    return count


def cuts_check():
    """Every pair has precisely one exact cut or one cut with a merge."""
    sizes = (3, 4, 5)
    syllables = [tuple((i, a) for a in range(1, h)) for i, h in enumerate(sizes)]

    def reduce_syllables(seq):
        out = []
        for i, a in seq:
            if out and out[-1][0] == i:
                a = (a + out.pop()[1]) % sizes[i]
            if a:
                out.append((i, a))
        return tuple(out)

    vs = [()]
    for length in range(1, 5):
        vs.extend(v for v in product(sum(syllables, ()), repeat=length)
                  if all(x[0] != y[0] for x, y in zip(v, v[1:])))
    hist = defaultdict(int)
    for w, v in product(product(*syllables), vs):
        h = reduce_syllables(w+v)
        c, merge = divmod(len(w)+len(v)-len(h), 2)
        assert reduce_syllables(w[len(w)-c:]+v[:c]) == ()
        if merge:
            i, a = w[-c-1]
            j, b = v[c]
            assert i == j and (a+b) % sizes[i] != 0
            assert h == w[:len(w)-c-1] + ((i, (a+b) % sizes[i]),) + v[c+1:]
        else:
            assert h == w[:len(w)-c] + v[c:]
        hist[c, merge] += 1
    assert len(hist) == 7
    return sum(hist.values()), len(hist)


def coding_check():
    count = 0
    for a, d, v in product((Q(27, 100), Q(33, 100)),
                           (Q(43, 100), Q(49, 100)),
                           (Q(60, 100), Q(65, 100))):
        for j in range(1, 101):
            x = Q(j, 100)
            choices = ([0] if x < v else []) + ([1, 2] if x > d else [])
            assert choices
            for choice in choices:
                lo, hi = [(0, v), (a, 1), (d, 1)][choice]
                assert lo < x <= hi and hi-lo < Q(3, 4)
                u_dies, v_dies = [(False, None), (True, False), (True, True)][choice]
                assert (0 if not u_dies else 1+int(v_dies)) == choice
                count += 1
    return count


if __name__ == "__main__":
    assert __debug__
    for params in ((8, 2, 2), (9, 2, 3), (10, 3, 2)):
        print("n,k,L", params, "words, classes, shared classes, repeated pairs",
              graph_check(*params))
    print("Wreath products", tensor_check(), "energy steps", energy_check())
    print("Syllable products and cuts", cuts_check(), "decoding choices", coding_check())
