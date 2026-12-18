"""Research reference for the proposed Williams SSE decision.

Use decide(A,B) or realizes(A,B,R), or run on JSON data [A,B]
or [A,B,R]. In the second form R is a prescribed integral rectangle, possibly signed.
It need not intertwine before the unspecified delay.
Run --self-test for the embedded bounded regression.
All arithmetic in the decision is exact.  The general bounds can be
astronomical.  Interruption or an exception gives no decision.
See the accompanying paper, especially §§11–13 and §§16–21.
"""

import json
import sys
from functools import lru_cache
from collections import Counter, deque
from fractions import Fraction as Q
from itertools import permutations, product
from math import gcd, lcm, isqrt, prod

# A record of branches exercised by the bounded regression only.
_testing = False
_stats = Counter()


def note(key):
    if _testing:
        _stats[key] += 1


# --- Exact matrices and lattices.  Rows are immutable tuples. ---


def mat(rows):
    return tuple(tuple(r) for r in rows)


def tab(n, m, f):
    return tuple(tuple(f(i, j) for j in range(m)) for i in range(n))


def eye(n):
    return tab(n, n, lambda i, j: int(i == j))


def zero(n, m):
    return ((0,) * m,) * n


def trans(A):
    return tuple(zip(*A))


def block(A, ii, jj):
    return tuple(tuple(A[i][j] for j in jj) for i in ii)


def diag(A, B):
    return tuple(u + (0,)*len(B[0]) for u in A) + tuple(
        (0,)*len(A[0]) + v for v in B)


def flat(A):
    return tuple(x for row in A for x in row)


def add(A, B):
    return tuple(tuple(x + y for x, y in zip(u, v, strict=True))
                 for u, v in zip(A, B, strict=True))


def scale(x, A):
    return tuple(tuple(x * y for y in u) for u in A)


def mul(A, B):
    if not A:
        return ()
    assert len(A[0]) == len(B) and B
    out = []
    for u in A:
        v = [0] * len(B[0])
        for x, row in zip(u, B, strict=True):
            if x:
                for j, y in enumerate(row):
                    if y:
                        v[j] += x * y
        out.append(tuple(v))
    return tuple(out)


def chain(A, *rest):
    for B in rest:
        A = mul(A, B)
    return A


def power(A, n):
    assert n >= 0
    out = eye(len(A))
    while n:
        if n & 1:
            out = mul(out, A)
        n >>= 1
        if n:
            A = mul(A, A)
    return out


def trace(A):
    return sum(row[i] for i, row in enumerate(A))


def is_int(A):
    return all(x.denominator == 1 for row in A for x in row)


def integral(A):
    if not is_int(A):
        raise ArithmeticError("nonintegral entry")
    return tuple(tuple(int(x) for x in row) for row in A)


def inverse(A):
    n = len(A)
    D = [list(u + v) for u, v in zip(A, eye(n))]
    for i in range(n):
        p = next((k for k in range(i, n) if D[k][i]), None)
        if p is None:
            return None
        D[i], D[p] = D[p], D[i]
        a = D[i][i]
        D[i] = [Q(x, a) for x in D[i]]
        for j in range(n):
            if i != j and D[j][i]:
                a = D[j][i]
                D[j] = [x - a*y for x, y in zip(D[j], D[i])]
    return mat(r[n:] for r in D)


def inv(A):
    B = inverse(A)
    if B is None:
        raise ArithmeticError("singular matrix")
    return B


def right_inverse(A):
    return mul(trans(A), inv(mul(A, trans(A))))


def left_inverse(A):
    return trans(right_inverse(trans(A)))


def clear_rows(A):
    """Clear denominators of independent equations separately."""
    return tuple(tuple(int(x*d) for x in u)
                 for u in A for d in (lcm(*(x.denominator for x in u)),))


def row_reduce(A):
    """Integer row Hermite reduction, recording a unimodular transformation.

    Return a basis H of the row lattice, lifts P with PA=H, and a
    full basis K of the integral kernel KA=0.  (P above K) is unimodular.
    """
    if not A:
        return (), (), ()
    n, m = len(A), len(A[0])
    D = [u + v for u, v in zip(integral(A), eye(n))]
    h = 0
    for j in range(m):
        p = next((i for i in range(h, n) if D[i][j]), None)
        if p is None:
            continue
        D[h], D[p] = D[p], D[h]
        for i in range(h + 1, n):
            while D[i][j]:
                q = D[h][j] // D[i][j]
                D[h], D[i] = D[i], tuple(x-q*y for x, y in zip(D[h], D[i]))
        if D[h][j] < 0:
            D[h] = tuple(-x for x in D[h])
        for i in range(h):
            q = D[i][j] // D[h][j]
            if q:
                D[i] = tuple(x-q*y for x, y in zip(D[i], D[h]))
        h += 1
        if h == n:
            break
    return (tuple(v[:m] for v in D[:h]), tuple(v[m:] for v in D[:h]),
            tuple(v[m:] for v in D[h:]))


def rows(A):
    return row_reduce(A)[0]


def columns(A):
    return trans(rows(trans(A)))


def kernel(A, n):
    """Integral solutions as rows x to A x^t=0 with n variables."""
    if not A:
        return eye(n)
    assert len(A[0]) == n
    return row_reduce(trans(clear_rows(A)))[2]


def positive_gcd_lift(a,b):
    """Return g,s,t with s*a+t*b=g=gcd(a,b), for a>=0 and b>0."""
    assert a>=0 and b>0
    s,t,x,y = 1,0,0,1
    while b:
        q,r = divmod(a,b)
        a,b,s,t,x,y = b,r,x,y,s-q*x,t-q*y
    return a,s,t


def single_congruence(h,d):
    """Upper triangular row basis of z.h divisible by d.

    At index i, g is gcd(d,h[i+1:]), and u expresses g on that
    suffix modulo d. Earlier coordinates of u are zero.
    """
    n = len(h)
    assert d>=1
    rows = [None]*n
    u = [0]*n
    g = d
    for i in range(n-1,-1,-1):
        a = h[i]%d
        q,s,t = positive_gcd_lift(a,g)
        row = [0]*n
        row[i] = g//q
        for j in range(i+1,n):
            row[j] = -(a//q)*u[j]%d
            u[j] = t*u[j]%d
        rows[i] = tuple(row)
        u[i] = s%d
        g = q
    return tuple(rows)


def rational_conditions(B):
    """A row basis C for all integral z with zB integral.
    The basis is upper triangular with reduced entries above pivots.
    """
    r = len(B)
    C = eye(r)
    for b in trans(B):
        z = flat(mul(C,trans((b,))))
        d = lcm(*(x.denominator for x in z))
        if d==1:
            continue
        h = tuple(int(x*d)%d for x in z)
        Y = list(mul(single_congruence(h,d),C))
        for j in range(r):
            p = Y[j][j]
            assert p>0
            for i in range(j):
                q = Y[i][j]//p
                if q:
                    Y[i] = tuple(a-q*b for a,b in zip(Y[i],Y[j],strict=True))
        C = tuple(Y)
    return C


def saturated_basis(A, n):
    """Integral basis of Q-rowspan(A) intersect Z^n, and a right inverse.

    Use the pivot coordinates of a rational echelon basis. Solve one
    congruence for each remaining column to enforce integrality.
    """
    D = [list(map(Q, v)) for v in A]
    pivots = []
    for j in range(n):
        r = len(pivots)
        i = next((i for i in range(r, len(D)) if D[i][j]), None)
        if i is None:
            continue
        pivots.append(j)
        D[r], D[i] = D[i], D[r]
        q = D[r][j]
        D[r] = [x/q for x in D[r]]
        for i in range(len(D)):
            if i != r and D[i][j]:
                q = D[i][j]
                D[i] = [x-q*y for x, y in zip(D[i], D[r])]
    r = len(pivots)
    if not r:
        return (), zero(n, 0)
    B = mat(D[:r])
    C = rational_conditions(B)
    R = integral(mul(C, B))
    E = eye(n)
    J = mul(trans(tuple(E[i] for i in pivots)), inv(C))
    assert mul(R, J) == eye(r)
    return R, J


def saturate(A, n):
    return saturated_basis(A, n)[0]


def in_span(target, generators):
    """Membership in the additive Z-span of the generator rows."""
    if not target:
        return True
    H = rows(generators)
    return rows(H + (target,)) == H


def vector_content(row):
    d = lcm(*(x.denominator for x in row))
    return Q(gcd(*(int(d*x) for x in row)), d)


def nonzero_vectors(n, bound):
    """Vectors in an integer box, without materializing a possibly huge range."""
    if n == 0:
        return
    v = [-bound] * n
    while True:
        if any(v):
            yield tuple(v)
        j = n - 1
        while j >= 0 and v[j] == bound:
            v[j] = -bound
            j -= 1
        if j < 0:
            return
        v[j] += 1


def intertwiners(L, R, forbidden=()):
    """Basis of all integral X with L_i X=X R_i and u X v=0."""
    n, m = len(L[0]), len(R[0])
    equations = []
    for A, B in zip(L, R, strict=True):
        for i in range(n):
            for j in range(m):
                a = [0] * (n*m)
                for k, x in enumerate(A[i]):
                    a[k*m+j] += x
                for k in range(m):
                    a[i*m+k] -= B[k][j]
                if any(a):
                    equations.append(tuple(a))
    for u, v in forbidden:
        a = tuple(x*y for x in u for y in v)
        if any(a):
            equations.append(a)
    return tuple(tuple(w[i*m:(i+1)*m] for i in range(n))
                 for w in kernel(tuple(equations), n*m))


def combine(coeffs, basis):
    n, m = len(basis[0]), len(basis[0][0])
    out = zero(n, m)
    for c, X in zip(coeffs, basis, strict=True):
        if c:
            out = add(out, scale(c, X))
    return out


# --- Directed graphs, phases and periodic points. ---


def read_matrix(A):
    if not isinstance(A,(tuple,list)) or not all(isinstance(u,(tuple,list)) for u in A):
        raise ValueError("a square matrix must be a list of rows")
    A = mat(A)
    if any(len(row) != len(A) for row in A):
        raise ValueError("matrix must be square")
    if any(type(x) is not int or x < 0 for x in flat(A)):
        raise ValueError("entries must be nonnegative integers")
    return A


def reach(A):
    """Reachability by paths of strictly positive length."""
    M = [[bool(x) for x in u] for u in A]
    for k, r in enumerate(M):
        for u in M:
            if u[k]:
                for j, x in enumerate(r):
                    if x:
                        u[j] = True
    return mat(M)


def remove_transients(A):
    """Use (11.1) with all strict predecessors in the first set."""
    while A:
        M = reach(A)
        i = next((i for i in range(len(A)) if not M[i][i]), None)
        if i is None:
            break
        note("transient elimination")
        L = tuple(h for h in range(len(A)) if M[h][i])
        R = tuple(h for h in range(len(A)) if h != i and not M[h][i])
        if not L or not R:
            A = block(A, L + R, L + R)
            continue
        C = block(A, L, L)
        X = add(mul(C, block(A, L, R)),
                mul(block(A, L, (i,)), block(A, (i,), R)))
        A = tuple(c + x for c, x in zip(C, X)) + tuple(
            (0,) * len(L) + d for d in block(A, R, R))
    return A


def orbit_counts(A):
    """b[1..m] up to the last missing period or 2, whichever is larger."""
    if A == ((1,),):
        raise ValueError("positive entropy needed")
    p, Ap = 1, A
    while min(flat(Ap)) < 2:
        Ap = mul(Ap, A)
        p += 1
    a = 1
    while 2**a < (a+1)*p:
        a += 1
    # Newton sums avoid forming every large power separately.
    chi = tuple(reversed(char_poly(A)))
    b, traces = [0], [0]
    last = 2
    for j in range(1, max(3, 2*p*a)):
        s = -j*chi[j] if j<len(chi) else 0
        s -= sum(chi[i]*traces[j-i] for i in range(1,min(j,len(chi))))
        traces.append(s)
        count = s - sum(d*b[d] for d in range(1, j) if j % d == 0)
        assert count >= 0 and count % j == 0
        b.append(count // j)
        if not count:
            last = max(last, j)
    return tuple(b[:last+1])


def cyclic_classes(A, I):
    """Compute the period by the gcd of all edge distance discrepancies."""
    dist = {I[0]: 0}
    todo = deque([I[0]])
    g = 0
    while todo:
        i = todo.popleft()
        for j in I:
            if A[i][j]:
                if j not in dist:
                    dist[j] = dist[i] + 1
                    todo.append(j)
                g = gcd(g, dist[i] + 1 - dist[j])
    assert g and len(dist) == len(I)
    return tuple(tuple(i for i in I if dist[i] % g == a) for a in range(g))


class Graph:
    """No vertex is outside the union of recurrent components."""

    def __init__(self, A):
        self.A = A
        M = reach(A)
        unseen = set(range(len(A)))
        self.components = []
        self.blocks = {}
        self.component_signatures = []
        while unseen:
            i = min(unseen)
            I = tuple(j for j in range(len(A)) if M[i][j] and M[j][i])
            assert i in I
            unseen.difference_update(I)
            phases = cyclic_classes(A, I)
            p = len(phases)
            self.components.append(phases)
            C = power(A, p)
            for ph in phases:
                self.blocks[ph] = block(C, ph, ph)
            P = self.blocks[phases[0]]
            # The trace sequence through the larger order will be
            # compared when pairing components.  This first filter is cheap.
            self.component_signatures.append((p, trace(P), trace(mul(P, P))))
        self.period = lcm(*(len(c) for c in self.components))
        self.phases = tuple(ph for comp in self.components for ph in comp)

    def prepare(self, L):
        self.L = L
        self.order = reach(power(self.A, L))
        self.rank = len(self.A)
        D = power(self.A, self.rank)
        self.M = saturate(D, self.rank)
        self.rank = len(self.M)
        J = right_inverse(self.M)
        self.T = integral(chain(self.M, self.A, J))
        self.S = power(self.T, L)
        # E is the Fitting projection in lattice coordinates.
        self.E = chain(D, J, inv(power(self.T, len(self.A))))
        assert mul(self.M, self.E) == eye(self.rank)
        assert mul(self.E, self.T) == mul(self.A, self.E)
        assert mul(self.T, self.M) == mul(self.M, self.A)


def same_spectrum(A, B):
    """Compare nonzero spectra by traces, including multiplicities."""
    C, D = A, B
    for j in range(max(len(A), len(B))):
        if trace(C) != trace(D):
            return False
        C, D = mul(C, A), mul(D, B)
    return True


def matchings(G, H):
    if len(G.components) != len(H.components):
        return
    left = G.components
    right = H.components
    for perm in permutations(range(len(right))):
        if any(G.component_signatures[i] != H.component_signatures[j]
               for i, j in enumerate(perm)):
            continue
        if any(not same_spectrum(G.blocks[left[i][0]], H.blocks[right[j][0]])
               for i, j in enumerate(perm)):
            continue
        for shifts in product(*(range(len(c)) for c in left)):
            pair = {u: right[j][(k+a) % len(c)]
                    for c, j, a in zip(left, perm, shifts)
                    for k, u in enumerate(c)}
            if all(G.order[u[0]][v[0]] == H.order[pair[u][0]][pair[v][0]]
                   for u in G.phases for v in G.phases):
                yield pair


def filtered_space(G, H, pair):
    """Integral maps on the saturated lattices before localization."""
    target_columns = trans(H.M)
    forbidden = ((G.E[i], target_columns[j])
                 for u in G.phases for v in G.phases
                 if not G.order[u[0]][v[0]]
                 for i in u for j in pair[v])
    return intertwiners([G.T], [H.T], forbidden)


def clear_map(G, H, U):
    """Clear an actual localized map; increase by multiples of L."""
    X = mul(G.E, U)
    a = (len(G.A) + len(H.A) + G.L - 1) // G.L
    X = mul(X, power(H.S, a))
    while not is_int(X):
        X = mul(X, H.S)
        a += 1
    return integral(mul(X, H.M)), a


def sign_bit(P, R):
    """0 for positive, 1 for negative, by §12.2."""
    while True:
        if all(x > 0 for r in R for x in r):
            return 0
        if all(x < 0 for r in R for x in r):
            return 1
        R = mul(P, R)


# --- Signed comparison, §18.  Use the forward row rectangle R. ---


def compress(A):
    """A signed path to the action on the stable saturated column image."""
    n = len(A)
    C, L, D, word = eye(n), eye(n), A, []
    while True:
        U, J = saturated_basis(trans(D), n)
        if len(U) == len(C[0]):
            break
        if not U:
            raise ValueError("compress requires nonnilpotent input")
        E, M = trans(U), trans(J)
        F = integral(mul(L, E))
        G = integral(chain(M, A, C))
        word.append((F, G))
        C, L = E, M
        D = mul(D, A)
    return C, integral(chain(L, A, C)), word


def signed_word(P, Q0, R, lag):
    """A word P to Q0 with product R times a power of Q0.

    Called only on nonnilpotent systems with a signed equivalence of
    the given lag and forward rectangle R.  The inverse rectangle need
    not be computed here.
    """
    note("signed word")
    C, A, left = compress(P)
    D, B, right = compress(Q0)
    U = integral(chain(left_inverse(C), R, D))
    assert mul(C, U) == mul(R, D) and mul(A, U) == mul(U, B)
    V = inv(U)
    if lag is None:
        lag = max(1,(positive_index(U)-1).bit_length())
    n = len(A)
    X, T = eye(n), eye(n)
    word = list(left)
    for _ in range(max(1, lag)):
        T = mul(T, A)
        final = is_int(mul(V, T))
        Y = U if final else dual_sum(U,V,T)
        F, G = integral(mul(inv(X), Y)), integral(chain(inv(Y), A, X))
        word.append((F, G))
        if final:
            break
        X = Y
    else:
        raise ArithmeticError("signed equivalence lag was insufficient")
    word.extend((G, F) for F, G in reversed(right))
    current, action = P, eye(len(P))
    for F, G in word:
        assert mul(F, G) == current
        current, action = mul(G, F), mul(action, F)
    assert current == Q0 and action == mul(R, power(Q0, len(right)))
    return word


def parity(R, S):
    """Three-term level-two formula, valid for signed entries."""
    n, m = len(R), len(S)
    v = 0
    for i in range(n):
        for k in range(m):
            x = R[i][k]
            v += (x*(x-1)//2) * S[k][i]**2
            if not x % 2:
                continue
            for j in range(i+1, n):
                for h in range(k+1):
                    if h < k:
                        v += x*S[k][i]*R[j][h]*S[h][j]
                    v += x*S[k][j]*R[j][h]*S[h][i]
    return v % 2


def prime_divisors(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def sg_modulus(j):
    m = j
    for p in prime_divisors(j):
        d = p
        while d <= j:
            m *= p
            d *= p
    return m


def rotate(v, h):
    return v[h:] + v[:h]


def orbit_images(R, S, d):
    """Yield each source orbit minimum and its image before realignment."""
    n, m = len(R), len(S)

    def exits(i):
        for j in range(n):
            for k in range(m):
                if R[i][k] and S[k][j]:
                    for a in range(R[i][k]):
                        for b in range(S[k][j]):
                            yield (i, j, k, a, b)

    for start in range(n):
        path, stack = [], [exits(start)]
        while stack:
            edge = next(stack[-1], None)
            if edge is None:
                stack.pop()
                if path:
                    path.pop()
                continue
            if len(path)+1 < d:
                path.append(edge)
                stack.append(exits(edge[1]))
                continue
            if edge[1] != start:
                continue
            w = tuple(path + [edge])
            if all(w < rotate(w, h) for h in range(1, d)):
                # (r_i,s_i) -> (s_i,r_{i+1})
                z = tuple((x[2], y[2], x[1], x[4], y[3])
                          for x, y in zip(w, rotate(w, 1)))
                yield w, z


def sg_count(R, S, j):
    """Use the exact residue modulus and lexicographic orbit counts."""
    m = sg_modulus(j)
    R, S = (mat(tuple(x % m for x in r) for r in A) for A in (R, S))
    value = 0
    for _, z in orbit_images(R, S, j):
        value -= min(range(j), key=lambda h: rotate(z, h))
    d = j
    while d % 2 == 0:
        d //= 2
        # The generator lists source orbits in increasing order.
        images = [min(rotate(z, k) for k in range(d))
                  for _, z in orbit_images(R, S, d)]
        positions = {w: i for i, w in enumerate(sorted(images))}
        assert len(positions) == len(images)
        perm = [positions[w] for w in images]
        seen = set()
        for i in range(len(perm)):
            if i not in seen:
                seen.add(i)
                h = perm[i]
                while h not in seen:
                    value += j // 2
                    seen.add(h)
                    h = perm[h]
    return value % j


def third(R, S):
    """Third sign-gyration sum for signed factors in O(n^3 m) operations.

    Level three has no contribution from orbit permutations.  In the
    two-constant-vertex case the r-track shifts, the s-track stays put.
    See the companion derivation for the tie rules and orbit sums.
    """
    note("third coordinate")
    n, m = len(R), len(S)
    R = mat(tuple(x % 9 for x in row) for row in R)
    S = mat(tuple(x % 9 for x in row) for row in S)
    value = 0
    hi = zero(n, n)
    for k in range(m-1, -1, -1):
        mid = tab(n, n, lambda i,j: R[i][k]*S[k][j])
        ge = add(hi, mid)
        col_tail = 0
        for u in range(n-1, -1, -1):
            r, s = R[u][k], S[k][u]
            b = r*s
            # Both vertex triples constant.
            value += s*(r**3-r)//3
            # Only the k-triple constant. Then the source minimum has
            # i0 < i1,i2, or i0 = i1 < i2 (a weak label comparison).
            value += b*col_tail*col_tail + b*(b+1)//2*col_tail
            col_tail += b
            # Only the i-triple constant. The target's minimal vertex
            # must repeat for a contribution, now with strict comparison.
            value += b*(b-1)//2*hi[u][u]
            # Both nonconstant. Source minimal at 0 exactly for
            # i0 <= i1, i0 < i2. Target minimal at 2 gives +1, at 1 gives -1.
            for v in range(u,n):
                c, d = ge[u][v], hi[u][v]*R[v][k]
                if not (c or d):
                    continue
                for w in range(u+1,n):
                    value += c*hi[v][w]*mid[w][u] - d*S[k][w]*ge[w][u]
        hi = ge
    return value % 3


def word_value(word, j):
    if j == 2:
        return sum(parity(R, S) for R, S in word) % 2
    if j == 3:
        return sum(third(R, S) for R, S in word) % 3
    return sum(sg_count(R, S, j) for R, S in word) % j


# --- Successive pivots, §§19–20. Each series is an integer coefficient tuple.
# The stored coefficients run from degree 0 to m-1. Character coordinates
# run from degree 2 through m. The two kinds of arrays are kept separate.


def term(m, i=0, a=1):
    return tuple(a if j==i else 0 for j in range(m))


def negative(x):
    return tuple(-u for u in x)


def difference(x, y):
    return tuple(u-v for u,v in zip(x,y,strict=True))


def convolution(x, y):
    m = len(x)
    assert len(y)==m
    z = [0]*m
    for i,a in enumerate(x):
        if a:
            for j in range(m-i):
                z[i+j] += a*y[j]
    return tuple(z)


@lru_cache(maxsize=2048)
def reciprocal(x):
    assert x[0]==1
    v = [1]
    for j in range(1,len(x)):
        v.append(-sum(x[i]*v[j-i] for i in range(1,j+1)))
    return tuple(v)


def logarithm(x, y, h):
    """h times L_y(x) of §20. h is divisible by 1,...,m."""
    m = len(x)
    z = convolution(x,y)
    assert not z[0]
    v = x
    out = [0]*m
    for j in range(1,m+1):
        if not any(v):
            break
        c = h//j
        for i,a in enumerate(v):
            out[i] += c*a
        v = convolution(v,z)
    return tuple(out)


@lru_cache(maxsize=4096)
def digits(x, y, first):
    """Integral coefficients of x for addition u+v-yuv."""
    m = len(x)
    assert first in (0,1) and (not x[0] if first else not y[0])
    h = lcm(*range(1,m+1))
    rem = list(logarithm(x,y,h))
    result = []
    for i in range(first,m):
        if not rem[i]:
            continue
        a,s = divmod(rem[i],h)
        assert not s
        w = logarithm(term(m,i),y,h)
        for j in range(i,m):
            rem[j] -= a*w[j]
        result.append((i,a))
    assert not any(rem)
    return tuple(result)


def residual(x):
    return tuple(a%d for d,a in enumerate(x,2))


def acc(out, v, scale=1):
    for i,a in enumerate(v):
        out[i] = (out[i]+scale*a)%(i+2)


@lru_cache(maxsize=8192)
def symbol(a,b):
    """Relative Dennis-Stein symbol for 1-ab, by a triangular solve."""
    m = len(a)
    assert len(b)==m and not a[0]*b[0]
    if not any(a) or not any(b):
        return (0,)*(m-1)
    if a[0]:
        return residual(negative(symbol(b,a)))
    out = [0]*(m-1)
    for i,x in digits(a,b,1):
        for k,y in digits(b,term(m,i),0):
            if k and i+k<=m:
                out[i+k-2] += x*y*k
    return residual(out)


def unit_symbol(a,b):
    assert a[0]==b[0]==1
    I = term(len(a))
    if a==I or b==I:
        return (0,)*(len(a)-1)
    return symbol(a,convolution(difference(I,b),reciprocal(a)))


def swap_value(a,b,c,d):
    """Class of D_21 / D_12 in the specified two slots."""
    assert a[0]==d[0]==1 and not b[0]*c[0]
    if not any(b) or not any(c):
        return unit_symbol(a,d)
    det = difference(convolution(a,d),convolution(b,c))
    x = symbol(negative(b),convolution(c,reciprocal(det)))
    y = unit_symbol(a,convolution(det,reciprocal(a)))
    return residual(tuple(u+v for u,v in zip(x,y,strict=True)))


def pivot_step(R,S,m):
    """Ordinary inverse-column comparison value. The totals for an open
    word also require the two separate endpoint costs below.
    """
    assert m>=2
    n,l = len(R),len(S)
    scalar = [[0]*l for _ in range(l)]
    I = term(m)
    out = [0]*(m-1)
    for i,r in enumerate(R):
        u = [S[k][i] for k in range(l)]
        # Current Schur matrix in order Y_0, ..., Y_(l-1), X_i.
        T = [[(int(k==h),-scalar[k][h])+(0,)*(m-2) for h in range(l)]
             + [term(m,1,-u[k])] for k in range(l)]
        T.append([term(m,0,-a) for a in r]+[I])
        for k in range(l):
            a = T[k][k]
            acc(out,swap_value(a,T[k][l],T[l][k],T[l][l]))
            nonzero = [h for h in range(k+1,l+1) if any(T[k][h])]
            for j in range(k+1,l+1):
                if any(T[j][k]):
                    v = convolution(T[j][k],reciprocal(a))
                    for h in nonzero:
                        T[j][h] = difference(T[j][h],convolution(v,T[k][h]))
        for k,x in enumerate(u):
            if x:
                for h,y in enumerate(r):
                    scalar[k][h] += x*y
    return tuple(out)


def orbit_rows(A,m):
    """Largest-vertex counts by leading principal traces."""
    result = []
    old = [0]*(m+1)
    for k in range(1,len(A)+1):
        B = tuple(row[:k] for row in A[:k])
        X = eye(k)
        counts = [0]*(m+1)
        for j in range(1,m+1):
            X = mul(X,B)
            x = trace(X)-sum(d*counts[d] for d in range(1,j) if j%d==0)
            counts[j],s = divmod(x,j)
            assert not s and counts[j]>=old[j]
        result.append(difference(counts,old))
        old = counts
    return tuple(result)


def endpoint_cost(A,m):
    """Inversions in decreasing vertex order, stable sort by period."""
    z = [difference(term(m),term(m,j)) for j in range(m+1)]
    tail = [0]*(m+1)
    out = [0]*(m-1)
    for row in orbit_rows(A,m):
        for a in range(2,m):
            if row[a]:
                for b in range(1,min(a,m-a+1)):
                    if tail[b]:
                        acc(out,unit_symbol(z[a],z[b]),row[a]*tail[b])
        for a in range(1,m+1):
            tail[a] += row[a]
    return tuple(out)


def pivot_value(A,B,word,m):
    """For a forward sequence, value of the product of R's on columns,
    from B to A. Interpret only modulo the periodic relations.
    """
    note("successive pivots")
    out = list(difference(endpoint_cost(A,m),endpoint_cost(B,m)))
    for R,S in word:
        acc(out,pivot_step(R,S,m))
    return residual(out)


def word_coordinates(P,Q0,word,degrees):
    if all(j<=3 for j in degrees):
        return tuple(word_value(word,j) for j in degrees)
    v = pivot_value(P,Q0,word,max(degrees))
    return tuple(v[j-2] for j in degrees)


class Test:
    """Perron signs and remaining periodic coordinates in a single lattice.

    Coordinates with a period-j orbit are killed by the rotations.
    Exchanges give the other generator rows, one per eligible orbit length.
    """

    def __init__(self, G):
        self.marks = []
        self.moduli = [2] * len(G.phases)
        extra = []
        for comp in G.components:
            phase = comp[0]
            P = G.blocks[phase]
            if P == ((1,),):
                continue
            b = orbit_counts(P)
            jlist = tuple(j for j in range(2, len(b)) if b[j] == 0)
            if not jlist:
                continue
            k = len(self.moduli)
            self.marks.append((phase, len(comp), jlist))
            self.moduli.extend(jlist)
            for d in range(1, len(b)):
                if b[d] >= 2:
                    rel = {}
                    for h, j in enumerate(jlist):
                        x, rem = divmod(j, d)
                        if rem == 0 and x >= 2 and x & (x-1) == 0:
                            rel[k+h] = j // 2
                    if rel:
                        extra.append(rel)
        n = len(self.moduli)
        self.relations = tab(n, n, lambda i, j: self.moduli[i] if i == j else 0)
        self.relations += tuple(tuple(row.get(i, 0) for i in range(n))
                                for row in extra)

    def contains(self, target, others=()):
        # The sign-flip convention is 0 for +, 1 for -.  Negating the
        # fixed tuple does not affect membership in an additive subgroup.
        return in_span(target, self.relations + tuple(others))

    def value(self, G, H, pair, X):
        R, a = clear_map(G, H, X)
        S, b = clear_map(H, G, inv(X))
        lag = (a+b)*G.L
        assert mul(G.A, R) == mul(R, H.A)
        assert mul(H.A, S) == mul(S, G.A)
        assert mul(R, S) == power(G.A, lag) and mul(S, R) == power(H.A, lag)
        value = [sign_bit(G.blocks[u], block(R, u, pair[u])) for u in G.phases]
        for u, p, degrees in self.marks:
            v = pair[u]
            P, Q0 = G.blocks[u], H.blocks[v]
            # The column map of the forward row rectangle is the inverse
            # of the word's forward column action, giving +SG in the quotient.
            w = signed_word(P, Q0, block(R, u, v), lag // p)
            value.extend(word_coordinates(P, Q0, w, degrees))
        return tuple(value)


# --- Lattice isomorphism and stabilizers in semisimple orders. ---


def op_bound(M):
    # Either the Frobenius bound or sqrt(max row sum * max column sum)
    # suffices to bound the Euclidean operator norm.
    a = max(sum(abs(x) for x in r) for r in M)
    b = max(sum(abs(x) for x in c) for c in trans(M))
    x = min(a*b, sum(y*y for r in M for y in r))
    return max(1, 1 + isqrt(max(0, x-1)))


def graph_bound(regular, L, R):
    """Integer upper bound in §17, sufficient for BOTH input bases."""
    r, s = len(L[0]), len(regular)
    C = max(map(op_bound, regular))
    C0 = max(map(op_bound, L+R))
    gamma = tab(s, s, lambda i, j: trace(mul(regular[i], regular[j])))
    from math import ceil
    T = max(1, ceil(s*C*C0*sum(map(abs, flat(inv(gamma))))))
    B = max(r*C, T*T)
    return (1+isqrt(r**r))*max(C*B**r, (2*B)**r)


def bounded_changes(r, N):
    if r == 2:
        # In dimension two the inverse bound follows from det = +/-1.
        box = range(-N, N+1)
        for a in box:
            for c in box:
                if gcd(a, c) != 1:
                    continue
                for e in (1, -1):
                    if a == 0:
                        b = -e*c
                        for d in box:
                            yield ((a,b),(c,d)), ((e*d,-e*b),(-e*c,e*a))
                    else:
                        m = abs(a)
                        k = (-e*pow(c, -1, m)) % m if m > 1 else 0
                        for b in range(-N+(k+N) % m, N+1, m):
                            d = (e + b*c)//a
                            if -N <= d <= N:
                                yield ((a,b),(c,d)), ((e*d,-e*b),(-e*c,e*a))
        return
    for v in nonzero_vectors(r*r, N):
        P = tuple(v[i*r:(i+1)*r] for i in range(r))
        Pi = inverse(P)
        if Pi is not None and is_int(Pi) and max(map(abs, flat(Pi))) <= N:
            yield P, integral(Pi)


def change_graph(regular, L, R, aut):
    """Search the finite graph from L. Return a map R to L, or loop generators."""
    note("finite integral graph")
    r = len(L[0])
    N = graph_bound(regular, L, R)
    if _testing and (r > 2 or N > 64):
        raise RuntimeError("unplanned large general lattice graph during regression")
    todo = deque([L])
    paths = {L: eye(r)}
    gens = set()
    while todo:
        A = todo.popleft()
        if not aut and A == R:
            return (paths[A],)
        for P, Pi in bounded_changes(r, N):
            B = tuple(chain(Pi, X, P) for X in A)
            if any(abs(x) > N for X in B for row in X for x in row):
                continue
            Q0 = mul(paths[A], P)
            if B not in paths:
                paths[B] = Q0
                todo.append(B)
            elif aut:
                gens.add(integral(mul(Q0, inv(paths[B]))))
    return tuple(sorted(gens)) if aut else ()


def invertible_member(space):
    """An exact test for a rational isomorphism in a matrix space."""
    if not space:
        return None
    for T in space:
        if inverse(T) is not None:
            return T
    # A nonzero determinant polynomial of degree r cannot vanish
    # on a grid with more than r points in each variable.
    r = len(space[0])
    for v in nonzero_vectors(len(space), (r+1)//2):
        T = combine(v, space)
        if inverse(T) is not None:
            return T
    return None


def scalar_projectors(end):
    """Joint eigenspaces when the rational commutant is split commutative.

    Return None to use the general algorithm if the shortcut does not apply.
    All eigenvalues of an integral matrix which are rational are integers.
    """
    if any(mul(A, B) != mul(B, A) for A in end for B in end):
        return None
    n = len(end[0])
    spaces = [eye(n)]
    for A in end:
        R = max(sum(abs(x) for x in row) for row in A)
        new = []
        for W in spaces:
            d = len(W[0])
            Y = chain(left_inverse(W), A, W)
            I = eye(d)
            if Y == scale(Y[0][0], I):
                new.append(W)
                continue
            total = 0
            for x in range(-R, R+1):
                null = kernel(add(Y, scale(-x, I)), d)
                if null:
                    new.append(mul(W, trans(null)))
                    total += len(null)
                    if total == d:
                        break
            if total < d:
                return None
        spaces = new
    U = trans(tuple(v for W in spaces for v in trans(W)))
    Ui, k, result = inv(U), 0, []
    for W in spaces:
        d = len(W[0])
        result.append(mul(W, Ui[k:k+d]))
        k += d
    assert k == n
    return result


def determinant_abs(U):
    H = rows(U)
    assert len(H) == len(U)
    return prod(row[i] for i, row in enumerate(H))


def integer_roots(a, b, c):
    """Distinct integer roots of a z^2 + b z + c with a nonzero."""
    assert a
    d = b*b - 4*a*c
    if d >= 0 and isqrt(d)**2 == d:
        for n in {-b-isqrt(d), -b+isqrt(d)}:
            if n % (2*a) == 0:
                yield n//(2*a)


def quadratic_maps(L, R, T, end, aut):
    """Intertwiners with nonsplit rank-two commutant.

    Work in a basis of the FULL integral Hom lattice. The determinant is
    a constant times a power of a primitive integral binary quadratic form.
    For positive discriminant use the periods of both continued fractions.
    """
    note("quadratic field")
    r, I = len(T), eye(len(T))
    basis = end if aut else intertwiners(L, R)
    H, K = basis
    Y = mul(K, inv(H))
    t, v = mul((flat(mul(Y, Y)),), right_inverse((flat(Y), flat(I))))[0]
    assert mul(Y, Y) == add(scale(t, Y), scale(v, I)) and r % 2 == 0
    A = lcm(t.denominator, v.denominator)
    B, C = int(t*A), -int(v*A)
    D = B*B - 4*A*C
    assert gcd(A, B, C) == 1 and (D < 0 or isqrt(D)**2 != D)
    if determinant_abs(H) != A**(r//2):
        return ()
    solutions = set()

    def include(x, y):
        assert abs(A*x*x + B*x*y + C*y*y) == 1
        P = combine((x,y), basis)
        assert determinant_abs(P) == 1
        assert all(mul(U, P) == mul(P, V) for U, V in zip(L, R))
        solutions.add(P)
        return (P,)

    if D < 0:
        bound = isqrt((4*A)//(-D))
        for y in range(-bound, bound+1):
            for x in integer_roots(A, B*y, C*y*y-1):
                result = include(x, y)
                if not aut:
                    return result
    else:
        if aut:
            coordinates = right_inverse(tuple(map(flat, basis)))
            one = trans(integral(mul((flat(I),), coordinates)))
        for branch in (-1, 1):
            # F(M(v,u)) = a v^2 + b vu + c u^2. Select the root
            # (-b + e sqrt(D))/(2a). M has consecutive convergents as columns.
            M = eye(2)
            seen = {}
            a, b, c, e = A, B, C, branch
            while (a,b,c,e) not in seen:
                seen[a,b,c,e] = M
                for v in (-1, 0, 1):
                    for w in (-1, 1):
                        for u in integer_roots(c, b*v, a*v*v-w):
                            x, y = flat(mul(M, ((v,), (u,))))
                            result = include(x, y)
                            if not aut:
                                return result
                # Exact floor for either sign of the denominator.
                sign = 1 if a > 0 else -1
                root = isqrt(D) if e == sign else -isqrt(D)-1
                h = (-sign*b + root)//(2*abs(a))
                M = mul(M, ((h,1),(1,0)))
                a, b, c, e = a*h*h+b*h+c, 2*a*h+b, a, -e
            if aut:
                # The repeated state acts by orientation-preserving norm
                # isometry, hence by multiplication by its value on 1.
                U = integral(mul(M, inv(seen[a,b,c,e])))
                assert U[0][0]*U[1][1]-U[1][0]*U[0][1] == 1
                include(*flat(mul(U, one)))
    return tuple(sorted(solutions))


def integral_maps(regular, L, R, aut=False):
    """Matrices P in GL_r(Z) with L_i P=P R_i.

    For aut=True take L=R and return generators. Otherwise return
    an empty tuple on failure or one witness in a singleton tuple.
    """
    r = len(L[0])
    if r != len(R[0]):
        return ()
    if not aut and L == R:
        return (eye(r),)
    T = eye(r) if aut else invertible_member(intertwiners(L, R))
    if T is None:
        return ()
    end = intertwiners(L, L)
    if len(end) == 2:
        I = eye(r)
        E = next(Y for Y in end if Y != scale(Y[0][0], I))
        a, b = integral(mul((flat(mul(E, E)),),
                            right_inverse((flat(E), flat(I)))))[0]
        D = a*a + 4*b
        assert D and mul(E, E) == add(scale(a, E), scale(b, I))
        if D < 0 or isqrt(D)**2 != D:
            return quadratic_maps(L, R, T, end, aut)
        d = isqrt(D)
        P = scale(Q(1, 2*d), add(scale(2, E), scale(d-a, I)))
        pieces = (P, add(I, scale(-1, P)))
    else:
        pieces = scalar_projectors(end)
        if pieces is None:
            return change_graph(regular, L, R, aut)
    note("split commutant")
    # Every rational isomorphism is sum_i c_i E_i T. Unimodularity
    # forces c_i E_i T Z^r = E_i Z^r, so any nonzero projected row
    # gives |c_i| by the gcd of its coordinates.
    terms = []
    for E in pieces:
        ET = mul(E, T)
        i = next(i for i, u in enumerate(E) if any(u))
        terms.append(scale(vector_content(E[i])/vector_content(ET[i]), ET))
    solutions = []
    for signs in product((1, -1), repeat=len(terms)):
        P = combine(signs, terms)
        if not is_int(P):
            continue
        P = integral(P)
        Pi = inverse(P)
        if Pi is None or not is_int(Pi):
            continue
        assert all(mul(A, P) == mul(P, B) for A, B in zip(L, R))
        if not aut:
            return (P,)
        solutions.append(P)
    return tuple(solutions)


def mod_kernel(A, p):
    """Basis of a nullspace over the prime field."""
    n = len(A[0])
    D = [list(u) for u in A]
    pivots = []
    for j in range(n):
        h = len(pivots)
        i = next((i for i in range(h, len(D)) if D[i][j] % p), None)
        if i is None:
            continue
        D[i], D[h] = D[h], D[i]
        q = pow(D[h][j], -1, p)
        D[h] = [x*q % p for x in D[h]]
        for i in range(len(D)):
            if i != h:
                q = D[i][j]
                D[i] = [(x-q*y) % p for x, y in zip(D[i], D[h])]
        pivots.append(j)
    vectors = []
    for j in range(n):
        if j not in pivots:
            v = [0]*n
            v[j] = 1
            for i, h in enumerate(pivots):
                v[h] = -D[i][j] % p
            vectors.append(tuple(v))
    return tuple(vectors)


def lines_ker(A, p):
    K = mod_kernel(A, p)
    for i in range(len(K)):
        for code in range(p**i):
            v = K[i]
            for j in range(i):
                code, b = divmod(code, p)
                v = tuple((x+b*y) % p for x, y in zip(v, K[j]))
            yield trans((v,))


def neighbors(actions, S):
    """Generate a connected refinement of the graph in Lemma 12.2.

    For each line in ker(S mod p), adjoin the orbit of v/p.  To move
    down do this in the dual module, then dualize back.
    """
    n = len(S)
    H = rows(S)
    index = prod(row[i] for i, row in enumerate(H))
    assert len(H) == n and index > 0
    seen = set()
    for p in prime_divisors(index):
        for dual in (False, True):
            A = tuple(map(trans, actions)) if dual else actions
            for v in lines_ker(trans(S) if dual else S, p):
                generators = scale(p, eye(n)) + tuple(flat(mul(a, v)) for a in A)
                P = scale(Q(1, p), trans(rows(generators)))
                if dual:
                    P = trans(inv(P))
                if P not in seen:
                    seen.add(P)
                    note("lattice neighbor")
                    yield P


class Order:
    """A full order of integral matrices localized at the central matrix s."""

    def __init__(self, basis, s):
        self.basis = basis
        self.s = s
        self.n = len(s)
        F = tuple(map(flat, basis))
        self.coord = right_inverse(F)
        times = tuple(tuple(self.vec(mul(a, b)) for b in basis) for a in basis)
        reg = tuple(map(trans, times))
        m = len(basis)
        gram = tab(m, m, lambda i, j: trace(mul(reg[i], reg[j])))
        # Map x to x*Gram. The integral image, in its Hermite basis,
        # is the order modulo the rational radical.
        H, lifts, self.radical = row_reduce(gram)
        assert H
        project = integral(mul(gram, right_inverse(H)))
        assert mul(lifts, project) == eye(len(H))
        self.bar_coord = mul(self.coord, project)
        self.lifts = tuple(combine(u, basis) for u in lifts)
        self.regular = tuple(trans(tuple(self.bar(mul(a, b)) for b in self.lifts))
                             for a in self.lifts)
        self.one = trans((self.bar(eye(self.n)),))
        self.S = combine(self.bar(s), self.regular)
        assert all(mul(L, self.S) == mul(self.S, L) for L in self.regular)
        if self.radical:
            note("nonzero radical")

    def vec(self, X):
        return integral(mul((flat(X),), self.coord))[0]

    def bar(self, X):
        return integral(mul((flat(X),), self.bar_coord))[0]

    def lift(self, x):
        """Lift a column vector of the localized quotient to a matrix."""
        k = 0
        while not is_int(x):
            x = mul(self.S, x)
            k += 1
        X = combine(flat(integral(x)), self.lifts)
        return mul(X, inv(power(self.s, k))) if k else X

    def lattice(self, e):
        """The left ideal Lambda*e in the quotient, together with e."""
        v = trans((self.bar(e),))
        M = trans(rows(tuple(flat(mul(L, v)) for L in self.regular)))
        return M, v

    def vertex(self, N):
        J = left_inverse(N)
        A = tuple(integral(chain(J, a, N)) for a in self.regular)
        S = integral(chain(J, self.S, N))
        assert all(mul(a, N) == mul(N, x) for a, x in zip(self.regular, A))
        return N, J, A, S

    def traverse(self, e=None, f=None):
        """If e,f given, yield one lift giving an equivalence, if any.

        Otherwise yield semisimple unit generators lifted to the order.
        The matrices on a vertex are actions on column coordinates.
        A left-module map restricted to the lattice is extended rationally.
        """
        units = e is None
        if units:
            M, v = eye(len(self.regular)), self.one
            for P in integral_maps(self.regular, self.regular, self.regular, True):
                yield self.lift(mul(P, v))
        else:
            M, v = self.lattice(e)
            F, _ = self.lattice(f)
            _, _, target, _ = self.vertex(F)
            if len(M[0]) != len(F[0]):
                return
        classes = [self.vertex(M)]
        q = 0
        while q < len(classes):
            N, J, A, S = classes[q]
            q += 1
            note("semisimple lattice class")
            if not units:
                witness = integral_maps(self.regular, target, A)
                if witness:
                    x = chain(F, witness[0], J, v)
                    yield chain(e, self.lift(x), f)
                    return
            for B in neighbors(A, S):
                candidate = self.vertex(mul(N, B))
                _, Ci, C, _ = candidate
                for D, _, operators, _ in classes:
                    phi = integral_maps(self.regular, operators, C)
                    if phi:
                        if units:
                            yield self.lift(chain(D, phi[0], Ci, v))
                        break
                else:
                    classes.append(candidate)

    def units(self):
        """A finite list that generates every finite image, Lemma 12.3."""
        yield from self.traverse()
        J = tuple(combine(u, self.basis) for u in self.radical)
        current = J
        while current:
            note("radical layer")
            for x in current:
                yield add(eye(self.n), x)
            products = tuple(self.vec(mul(x, y)) for x in current for y in J)
            power_basis = saturate(products, len(self.basis))
            assert len(power_basis) < len(current)
            current = tuple(combine(u, self.basis) for u in power_basis)


# --- Matching, localizing and testing the joint image. ---


def localized(X, S):
    """Decide whether X*S^i is integral for some i by finite residues."""
    d = lcm(*(x.denominator for x in flat(X)))
    Y = integral(scale(d, X))
    seen = set()
    while True:
        Y = mat(tuple(x % d for x in u) for u in Y)
        if not any(flat(Y)):
            return True
        if Y in seen:
            return False
        seen.add(Y)
        Y = mul(Y, S)


def spans(X, basis):
    if not basis:
        return not any(flat(X))
    B = tuple(map(flat, basis))
    return chain((flat(X),), right_inverse(B), B) == (flat(X),)


def corner(G, H, a, b, ab, ba):
    """Find a localized isomorphism using equivalent idempotents."""
    note("two-object order")
    r = G.rank
    assert r == H.rank
    I, O = eye(r), zero(r, r)
    raw = tuple(diag(x, O) for x in a) + tuple(diag(O, y) for y in b)
    raw += tuple(tuple(O[i]+x[i] for i in range(r)) + zero(r, 2*r) for x in ab)
    raw += tuple(zero(r, 2*r) + tuple(y[i]+O[i] for i in range(r)) for y in ba)
    order = Order(raw, diag(G.S, H.S))
    E = next(order.traverse(diag(I, O), diag(O, I)), None)
    if E is None:
        return None
    X = block(E, range(r), range(r, 2*r))
    Y = inv(X)
    assert spans(X, ab) and spans(Y, ba)
    assert localized(X, H.S) and localized(Y, G.S)
    return X


def candidate_maps(space, r):
    """Optional accelerators only. The complete existence test is corner()."""
    I = eye(r)
    if spans(I, space):
        yield I
    yield from space
    if len(space) > 1:
        yield combine((1,)*len(space), space)
        if len(space) <= 4:
            for v in product((-1, 0, 1), repeat=len(space)):
                if any(v):
                    yield combine(v, space)


def matching_test(G, H, pair, test):
    note("phase matching")
    ab = filtered_space(G, H, pair)
    if not ab:
        return False
    rev = {v: u for u, v in pair.items()}
    ba = filtered_space(H, G, rev)
    if not ba:
        return False
    base = None
    for X in candidate_maps(ab, G.rank):
        Y = inverse(X)
        if Y is not None and spans(Y, ba) and localized(Y, G.S):
            base = test.value(G, H, pair, X)
            if test.contains(base):
                note("direct action")
                return True
            break

    who = {u: u for u in G.phases}
    a = filtered_space(G, G, who)
    if base is None:
        b = filtered_space(H, H, {v: v for v in H.phases})
        X = corner(G, H, a, b, ab, ba)
        if X is None:
            return False
        base = test.value(G, H, pair, X)
        if test.contains(base):
            return True

    note("joint finite image")
    image = []
    # The joint image kills all unipotents by the determinant formula.
    for W in Order(a, G.S).traverse():
        image.append(test.value(G, G, who, W))
        if test.contains(base, image):
            return True
    return False


def small_prime_self_zero(C, p):
    """Sufficient condition for vanishing in the prime coordinate p=2 or 3.

    Check det(I-tC)=(1-qt)F^p with p^2 dividing q.  The product formula
    for automorphisms of a cyclic module works without comaximality.
    """
    assert p in (2,3)
    d, a = len(C), C[0]
    if (d-1) % p or not a[-1] or C[1:] != eye(d)[:-1]:
        return False
    low, high = 2, max(2, sum(a))
    while low <= high:
        q = (low+high)//2
        residual = 1
        for x in a:
            residual = q*residual - x
        if residual > 0:
            high = q-1
        elif residual < 0:
            low = q+1
        else:
            break
    else:
        return False
    if q % (p*p):
        return False
    g = [1]
    for x in a[:-1]:
        g.append(g[-1]*q-x)
    if q*g[-1] != a[-1]:
        return False

    def coefficients(F):
        w = [1]
        for _ in range(p):
            t = [0]*(len(w)+len(F)-1)
            for i,x in enumerate(w):
                for j,y in enumerate(F):
                    t[i+j] += x*y
            w = t
        return w

    F = [1]
    for k in range(1,(d-1)//p+1):
        w = coefficients(F)
        c = g[k] - (w[k] if k < len(w) else 0)
        if c % p:
            return False
        F.append(c//p)
    return coefficients(F) == g


# --- Optional irreducible-field certificates. See Section 18. ---


def char_poly(A):
    """Characteristic polynomial of A in increasing powers, exact."""
    n=len(A)
    B=E=eye(n)
    P=[1]
    for j in range(1,n+1):
        B=mul(B,A)
        c,r=divmod(-trace(B),j)
        assert not r
        P.append(c)
        B=add(B,scale(c,E))
    assert B==zero(n,n)
    return tuple(reversed(P))


def horner(P,x):
    s=0
    for a in reversed(P):
        s=s*x+a
    return s


def small_primes(l):
    return [i for i in range(2,l+1) if all(i%p for p in range(2,isqrt(i)+1))]


def simple_roots(P,bound):
    derivative=tuple(i*a for i,a in enumerate(P) if i)
    for p in small_primes(bound):
        for t in range(p):
            if horner(P,t)%p==0 and horner(derivative,t)%p:
                yield p,t


def multiply_polynomial(a,b,P):
    """Representative of a*b modulo the monic polynomial P."""
    n=len(P)-1
    z=[0]*(2*n-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:
                    z[i+j]+=x*y
    for j in reversed(range(n,len(z))):
        if z[j]:
            for i,p in enumerate(P[:-1]):
                z[j-n+i]-=p*z[j]
    return tuple(z[:n])


def times_polynomial(a,P):
    """Matrix of multiplication by a on the polynomial basis."""
    n=len(P)-1
    a=tuple(a)+(0,)*(n-len(a))
    cols=[]
    for _ in range(n):
        cols.append(a)
        a=tuple(x-a[-1]*y for x,y in zip((0,)+a[:-1],P[:-1]))
    return trans(cols)


def unit_candidate(P,fac):
    """Try a product of powers modulo P. Check integrality and norm."""
    n=len(P)-1
    one=(1,)+(0,)*(n-1)
    a=b=one
    for g,e in fac.items():
        y=g
        z=abs(e)
        while z:
            if z&1:
                if e>0:
                    a=multiply_polynomial(a,y,P)
                else:
                    b=multiply_polynomial(b,y,P)
            z>>=1
            if z:
                y=multiply_polynomial(y,y,P)
    D=times_polynomial(b,P)
    u=flat(mul(inv(D),trans((a,))))
    if lcm(*(t.denominator for t in u))>120:
        return
    assert multiply_polynomial(u,b,P)==a
    y=u
    for power_i in range(1,8):
        if all(t.denominator==1 for t in y):
            v=tuple(map(int,y))
            if positive_index(times_polynomial(v,P))==1:
                return v,power_i
            return
        y=multiply_polynomial(y,u,P)


def poly_trim(g):
    z=list(g)
    while z and z[-1]==0:
        z.pop()
    return tuple(z)


def poly_remainder(g,h,p=None):
    g=poly_trim(g)
    while len(g)>=len(h):
        c=Q(g[-1],h[-1]) if p is None else g[-1]*pow(h[-1],-1,p)%p
        z=list(g)
        for j,b in enumerate(h,len(g)-len(h)):
            z[j]-=c*b
            if p is not None:
                z[j]%=p
        g=poly_trim(z)
    return g


def field_at(P,p):
    """Monic reduction has no factor of degree at most half the degree."""
    n=len(P)-1
    f=tuple(x%p for x in P)
    t=(0,1)+(0,)*(n-2)
    h=t
    for _ in range(n//2):
        a,b,e=(1,),h,p
        while e:
            if e&1:
                a=tuple(x%p for x in multiply_polynomial(a,b,f))
            e>>=1
            if e:
                b=tuple(x%p for x in multiply_polynomial(b,b,f))
        h=a
        u,v=f,poly_trim((x-y)%p for x,y in zip(h,t))
        while v:
            u,v=v,poly_remainder(u,v,p)
        if len(u)>1:
            return False
    return True


def real_roots(P):
    """Sturm variations at both infinities for a square-free polynomial."""
    L=[P,tuple(i*x for i,x in enumerate(P) if i)]
    while len(L[-1])>1:
        L.append(tuple(-x for x in poly_remainder(L[-2],L[-1])))
    assert len(L[-1])==1

    def variations(t):
        s=[t**(len(h)-1)*h[-1]>0 for h in L]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return variations(-1)-variations(1)


def residue_maps(roots,p):
    """Homomorphisms to F_p obtained from one-dimensional eigenlines."""
    L=[]
    for q,t in roots:
        if (q-1)%p:
            continue
        h=(q-1)//p
        z=next(pow(x,h,q) for x in range(2,q) if pow(x,h,q)!=1)
        D={pow(z,i,q):i for i in range(p)}
        assert len(D)==p
        L.append((q,t,h,D))
    return L


def extend_residues(H,g,p,lines):
    v=[d[pow(horner(g,t),h,q)] for q,t,h,d in lines]
    for i in range(len(v)):
        a=v[i]
        if a:
            if i not in H:
                b=pow(a,-1,p)
                H[i]=[(x*b)%p for x in v]
                return True
            v=[(x-a*y)%p for x,y in zip(v,H[i])]
    return False


def order_vector(P,g,base):
    """Heuristic valuation labels. Check all candidate products exactly."""
    D=positive_index(times_polynomial(g,P))
    if not D:
        return
    v={}
    for p,ts in base.items():
        if D==1:
            return v
        if D%p:
            continue
        e=0
        while D%p==0:
            D//=p
            e+=1
        derivative=tuple(i*x for i,x in enumerate(P) if i)
        left=e
        for t in ts:
            if horner(g,t)%p:
                continue
            root=t
            step=p
            d=pow(horner(derivative,t),-1,p)
            a=1
            while a<e:
                root+=step*(-(horner(P,root)//step)*d%p)
                step*=p
                if horner(g,root)%step:
                    break
                a+=1
            v[p,t]=a
            left-=a
        if left:
            assert left>0
            v[p,-1]=left
    if 1<D<=1000000:
        v[D,-2]=1
        D=1
    return v if D==1 else None


def new_relation(H,g,v):
    """Sparse integral elimination. Discard very long relations."""
    z={g:1}
    v=v.copy()
    def subtract(x,y,c):
        for a,b in y.items():
            t=x.get(a,0)-c*b
            if t:
                x[a]=t
            elif a in x:
                del x[a]
    while v:
        i=max(v)
        if i not in H:
            H[i]=v,z
            return
        v0,z0=H[i]
        c=round(Q(v[i],v0[i]))
        subtract(v,v0,c)
        subtract(z,z0,c)
        if sum(map(abs,z.values()))>320:
            return
        if i in v:
            H[i]=v,z
            v,z=v0,z0
    return z


def reduce_powers(A):
    """Exact size reduction of the power basis using the given representation."""
    n=len(A)
    V=[flat(power(A,j)) for j in range(n)]
    B=list(eye(n))
    def data():
        dot=[[sum(x*y for x,y in zip(v,w)) for w in V] for v in V]
        R=[]
        M=[]
        for i in range(n):
            r=[]
            for j in range(i):
                x=dot[i][j]-sum(r[h]*M[j][h]*R[h] for h in range(j))
                r.append(Q(x,R[j]))
            R.append(dot[i][i]-sum(c*c*d for c,d in zip(r,R)))
            M.append(r)
        return M,R

    i=1
    while i<n:
        M,R=data()
        for j in reversed(range(i)):
            q=round(M[i][j])
            if q:
                for T in [B,V]:
                    T[i]=tuple(x-q*y for x,y in zip(T[i],T[j]))
                for h in range(j):
                    M[i][h]-=q*M[j][h]
                M[i][j]-=q
        if R[i]>=(Q(3,4)-M[i][i-1]**2)*R[i-1]:
            i+=1
        else:
            for T in [B,V]:
                T[i],T[i-1]=T[i-1],T[i]
            i=max(1,i-1)
    assert positive_index(B)==1
    return tuple(B)


def short_list(B,h):
    for u in product(range(-h,h+1),repeat=len(B)):
        if max(map(abs,u))==h and next(x for x in u if x)>0 and gcd(*u)==1:
            yield mul((u,),B)[0]


@lru_cache(maxsize=16)
def field_units(P,B,primes):
    """Discovery only. The columns of each recorded basis are checked
    via independent simple-root characters of the full centralizer.
    """
    n=len(P)-1
    assert abs(P[0])==1 and n==len(B)
    r=real_roots(P)
    assert r>=1 and (r+n)%2==0
    goals={p:(n+r)//2-int(p!=2) for p in primes}
    roots=list(simple_roots(P,251))
    lines={p:residue_maps(roots,p) for p in primes}
    base={q:[] for q in small_primes(251)}
    for q,t in roots:
        base[q].append(t)
    units=[]
    masks={p:{} for p in primes}
    selected={p:[] for p in primes}

    def accept(g):
        extended=False
        for p in primes:
            if extend_residues(masks[p],g,p,lines[p]):
                selected[p].append(g)
                assert len(masks[p])<=goals[p]
                extended=True
        if extended:
            units.append(g)

    def complete():
        return tuple(p for p in primes if len(masks[p])==goals[p])

    def result():
        # Certify every rank independently by a nonzero square minor.
        for p in primes:
            rows=[]
            for i in sorted(masks[p]):
                q,t,h,D=lines[p][i]
                rows.append(tuple(D[pow(horner(g,t),h,q)] for g in selected[p]))
            if len(rows)!=len(selected[p]) or positive_index(rows)%p==0:
                raise ArithmeticError("rank certificate failed")
        return tuple(units),complete()

    accept((-1,))
    accept((0,1))
    if complete()==primes:
        return result()
    H={}
    pool=[]
    for h in range(1,3):
        for g in short_list(B,h):
            v=order_vector(P,g,base)
            if v is not None:
                d=prod(q**e for (q,t),e in v.items())
                pool.append((d,g,v))
    checked=0
    for _,g,v in sorted(pool):
        rel=new_relation(H,g,v)
        if not rel:
            continue
        if checked>=3500:
            break
        checked+=1
        candidate=unit_candidate(P,rel)
        if candidate:
            accept(candidate[0])
            if complete()==primes:
                break
    return result()


def unit_word(A,g):
    """Give a single signed self-step with positive Perron action."""
    T=zero(len(A),len(A))
    for a in reversed(g):
        T=add(mul(A,T),scale(a,eye(len(A))))
    assert positive_index(T)==1
    if not perron_positive(A,T):
        T=scale(-1,T)
    U=integral(mul(inv(T),A))
    assert mul(T,U)==mul(U,T)==A
    return [(T,U)]


def cyclic_basis(A,j):
    v=eye(len(A))[j]
    cols=[v]
    for _ in range(1,len(A)):
        v=flat(mul(A,trans((v,))))
        cols.append(v)
    return trans(cols)


def unimodular_step(A,B):
    """Try the standard cyclic vectors. Verify any successful trial."""
    n=len(A)
    source={}
    for j in range(n):
        K=cyclic_basis(A,j)
        a=positive_index(K)
        if a:
            source.setdefault(a,[]).append(K)
    for j in range(n):
        L=cyclic_basis(B,j)
        a=positive_index(L)
        if a in source:
            V=inv(L)
            for K in source[a]:
                R=mul(K,V)
                if not is_int(R):
                    continue
                R=integral(R)
                if not perron_positive(A,R):
                    R=scale(-1,R)
                S=integral(mul(inv(R),A))
                assert mul(R,S)==A and mul(S,R)==B
                note("cyclic bases")
                return [(R,S)]


def row_partition(A):
    """Coarsest equitable partition, with deterministic color names."""
    n=len(A)
    old=(0,)*n
    h=1
    while True:
        sums=[]
        for i,row in enumerate(A):
            a=[0]*h
            for c,x in zip(old,row):
                a[c]+=x
            sums.append((old[i],tuple(a)))
        keys=sorted(set(sums))
        if len(keys)==h:
            C=tuple(a for i,a in keys)
            break
        names={a:i for i,a in enumerate(keys)}
        old=tuple(names[x] for x in sums)
        h=len(keys)
    # Give priority to the conventional ordering for a scalar companion.
    active=[i for i,r in enumerate(C) if sum(r)!=1]
    if len(active)==1 and h>1:
        a=active[0]
        order=[a]
        while len(order)<h:
            x=next((i for i,r in enumerate(C) if i not in order and
                    r[order[-1]]==1),None)
            if x is None:
                break
            order.append(x)
        if len(order)==h:
            C=block(C,order,order)
            names={j:i for i,j in enumerate(order)}
            old=tuple(names[x] for x in old)
    E=eye(h)
    U=tuple(E[i] for i in old)
    assert mul(A,U)==mul(U,C)
    return C,U


def incidence_word(A,C,U):
    """Signed word with product U for a constant-on-fibers subspace.

    The quotient must be nilpotent. Strip it by the saturated ranges of
    successive powers, using only coordinates outside this subspace.
    """
    n,d=len(A),len(C)
    assert mul(A,U)==mul(U,C)
    if n==d:
        return [] if U==eye(n) else [(U,mul(trans(U),A))]
    chosen={max(i for i,r in enumerate(U) if r[j]) for j in range(d)}
    jj=[k for k in range(n) if k not in chosen]
    F=tuple(v+tuple(int(i==j) for j in jj) for i,v in enumerate(U))
    G=integral(mul(inv(F),A))
    assert mul(F,G)==A
    W=[(F,G)]
    M=mul(G,F)
    N=tuple(row[d:] for row in M[d:])
    V=N
    P=L=eye(n-d)
    while len(M)>d:
        r=len(M)-d
        B,J=saturated_basis(trans(V),len(N))
        assert len(B)<r
        if not B:
            R,S=eye(d)+zero(r,d),M[:d]
        else:
            B,J=trans(B),trans(J)
            E=integral(mul(L,B))
            K=integral(chain(J,N,P))
            R=diag(eye(d),E)
            S=M[:d]+tuple((0,)*d+u for u in K)
            P,L,V=B,J,mul(V,N)
        assert mul(R,S)==M
        W.append((R,S))
        M=mul(S,R)
    assert M==C and chain(*(R for R,S in W))==U
    note("equitable incidence")
    return W


def cyclic_image_full(C,missing):
    """Sufficient scalar congruences giving all the missing coordinates."""
    d=len(C)
    if C[1:]!=eye(d)[:-1] or not C[0][-1]:
        return False
    f=(1,)+tuple(-a for a in C[0])
    if any(f[1:max(missing)+1]):
        return False
    for j in missing:
        y=[0]*j
        for i,x in enumerate(f):
            y[i%j]+=x*(-1)**(i//j)
        y[1]-=1
        if any(y):
            return False
    return True


def primary_scalar(e,p):
    """Multiply by the prime-to-p part of the exponent."""
    while e%p==0:
        e//=p
    return e


def spectral_annihilator(C,m,p):
    w=2 if p==2 and m>=4 else 1
    a=p**(w+1)
    return all(x%a**i==0 for i,x in
               enumerate(reversed(char_poly(C))) if i)


def primitive_class(C,b,v):
    """Given an ordered base isomorphism of class v, try certificates.

    One return. Transport the self-character from C. A failure to find
    enough units gives no conclusion on the untested primary parts.
    """
    if permitted_periods(v,b):
        note("trivial class")
        return True
    m=len(b)-1
    missing=tuple(i for i in range(2,m+1) if not b[i])
    for p in (2,3):
        if (p in missing and (p!=2 or b[1]<2) and v[p-2]%p and
            small_prime_self_zero(C,p)):
            note("nonzero parity with zero self-image" if p==2 else
                 "nonzero third with zero self-image")
            return False
    e=lcm(*missing)
    primes=[]
    for p in prime_divisors(e):
        z=primary_scalar(e,p)
        if not permitted_periods(tuple(z*x for x in v),b):
            if spectral_annihilator(C,m,p):
                note("primary obstruction")
                return False
            primes.append(p)
    assert primes
    if cyclic_image_full(C,missing):
        note("scalar surjection")
        return True
    if not 2<=len(C)<=7 or positive_index(C)!=1:
        return None
    P=char_poly(C)
    if not any(field_at(P,p) for p in small_primes(43)):
        return None
    # In a number field, signs and the residue tests give a rank bound.
    units,full=field_units(P,reduce_powers(C),tuple(primes))
    test=Test(Graph(C))
    base=(0,)+tuple(v[j-2] for j in missing)
    images=[]
    for g in units:
        u=word_coordinates(C,C,unit_word(C,g),missing)
        images.append((0,)+u)
    for p in primes:
        z=primary_scalar(e,p)
        if not test.contains(tuple(z*x for x in base),images):
            if p in full:
                note("field obstruction")
                return False
    if test.contains(base,images):
        note("field solution")
        return True
    return None


def primitive_shortcut(A,B):
    """Find easy signed equivalences and try deciding their characters."""
    n=len(A)
    if n==len(B) and 3<=n<=7 and positive_index(A):
        W=unimodular_step(A,B)
        if W:
            b=orbit_counts(A)
            missing=tuple(j for j in range(2,len(b)) if not b[j])
            if not missing:
                return True
            v=word_coordinates(A,B,W,tuple(range(2,len(b))))
            C=min((A,B),key=lambda X: sum(x*x for x in flat(X)))
            t=primitive_class(C,b,v)
            if t is not None:
                return t
    for P,Q0 in ((A,B),(trans(A),trans(B))):
        C,U=row_partition(P)
        D,V=row_partition(Q0)
        if C!=D or not same_spectrum(P,C):
            continue
        # The inclusions define ordered stationary isomorphisms. Their
        # cokernels are killed by a power of time on the quotients.
        if len(P)==len(C)==len(Q0):
            return True
        b=orbit_counts(C)
        if all(b[2:]):
            return True
        X=[] if P==C else incidence_word(P,C,U)
        Y=[] if Q0==C else incidence_word(Q0,C,V)
        levels=tuple(range(2,len(b)))
        v=word_coordinates(P,C,X,levels)
        w=word_coordinates(Q0,C,Y,levels)
        t=primitive_class(C,b,tuple(x-y for x,y in zip(v,w)))
        if t is not None:
            return t
    return None


def decide(A, B):
    """Return a Boolean. No bounded word-search fallback or timeout verdict."""
    A, B = read_matrix(A), read_matrix(B)
    if A == B:
        return True
    A, B = remove_transients(A), remove_transients(B)
    if not A or not B:
        return not A and not B
    if not same_spectrum(A, B):
        return False
    G, H = Graph(A), Graph(B)
    if len(G.phases) != len(H.phases):
        return False
    if len(G.phases) == 1 and A != ((1,),) and B != ((1,),):
        answer = primitive_shortcut(A, B)
        if answer is not None:
            return answer
    L = lcm(G.period, H.period)
    G.prepare(L)
    H.prepare(L)
    if G.rank != H.rank:
        return False
    test = Test(G)
    return any(matching_test(G, H, pair, test) for pair in matchings(G, H))


# --- Prescribed maps, Section 20. ---


def positive_index(A):
    """Absolute determinant by fraction-free elimination. Return zero if singular."""
    n = len(A)
    B = list(map(list,A))
    pivot = 1
    for j in range(n):
        i = next((h for h in range(j,n) if B[h][j]),None)
        if i is None:
            return 0
        B[j],B[i] = B[i],B[j]
        q = B[j][j]
        for k in range(j+1,n):
            a = B[k][j]
            for l in range(j+1,n):
                B[k][l],r = divmod(q*B[k][l]-a*B[j][l],pivot)
                assert not r
            B[k][j] = 0
        pivot = q
    return abs(pivot)


def dual_sum(U,V,T):
    """Column basis of U Z^r + T Z^r when V is the inverse of U.

    Its integral dual consists of the rows zV for integral z such
    that zVT is integral. Take the dual basis once more.
    """
    C = rational_conditions(mul(V,T))
    return integral(mul(U,inv(C)))


def recurrent_transport(A):
    """Remove sources, sinks and then other transients. Return P,F,G
    with P the result and F,G the two products in forward row convention.
    A nilpotent is signalled by the empty graph and two null values.
    """
    n = len(A)
    M = reach(A)
    if not any(M[i][i] for i in range(n)):
        return (),None,None
    F = G = eye(n)
    while True:
        n = len(A)
        allv = tuple(range(n))
        i = next((k for k in allv if not any(A[k]) or
                  not any(row[k] for row in A)),None)
        if i is not None:
            J = tuple(k for k in allv if k!=i)
            assert J
            if not any(A[i]):
                R = block(eye(n),allv,J)
                S = block(A,J,allv)
            else:
                R = block(A,allv,J)
                S = block(eye(n),J,allv)
            note("delete boundary")
        else:
            M = reach(A)
            i = next((k for k in allv if not M[k][k]),None)
            if i is None:
                return A,F,G
            L = tuple(k for k in allv if M[k][i])
            H = tuple(k for k in allv if k!=i and not M[k][i])
            assert L and H
            R = mat(tuple(int(r==k) for k in L)+tuple(A[r][j] for j in H)
                    for r in allv)
            S = mat(tuple(A[k][r] if r not in H else 0 for r in allv)
                    for k in L)+tuple(eye(n)[k] for k in H)
            note("delete internal")
        assert mul(R,S)==A
        A,F,G = mul(S,R),mul(F,R),mul(S,G)


def stable_coordinates(A):
    """Integral basis C and action T, with projection coordinate map Z.
    CZ is the rational Fitting projection.
    """
    n = len(A)
    D = power(A,n)
    Y,J = saturated_basis(trans(D),n)
    C,L = trans(Y),trans(J)
    T = integral(chain(L,A,C))
    assert mul(A,C)==mul(C,T)
    Z = chain(inv(power(T,n)),L,D)
    assert mul(Z,C)==eye(len(T)) and mul(Z,A)==mul(T,Z)
    return C,T,L,Z


def stable_pair(A,B,R):
    """Normalized rational maps, or None if the stationary map fails."""
    C,T,L,Z = stable_coordinates(A)
    D,P,M,Y = stable_coordinates(B)
    if len(T)!=len(P):
        return None
    U = integral(chain(L,R,D))
    assert mul(C,U)==mul(R,D) and mul(T,U)==mul(U,P)
    d = positive_index(U)
    if not d:
        note("rational singularity")
        return None
    V = inv(U)
    if not is_int(mul(V,power(T,max(1,(d-1).bit_length())))):
        note("finite cokernel")
        return None
    return chain(C,U,Y),chain(D,V,Z)


def phase_order(G):
    """A path length divisible by gcd(p,q) can be padded to one
    divisible by any common multiple, using the two recurrent ends.
    """
    p = {i:len(c) for c in G.components for i in c}
    result = {}
    masks = {}
    for i in G.phases:
        for j in G.phases:
            d = gcd(p[i],p[j])
            if d not in masks:
                masks[d] = reach(power(G.A,d))
            result[i,j] = masks[d][i[0]][j[0]]
    return result


def supported_pair(G,H,R,S):
    if len(G.phases)!=len(H.phases):
        return None
    u = {(i,j):any(R[a][b] for a in i for b in j)
         for i in G.phases for j in H.phases}
    v = {(j,i):any(S[b][a] for b in j for a in i)
         for i in G.phases for j in H.phases}
    pair = {}
    for i in G.phases:
        choices = [j for j in H.phases if u[i,j] and v[j,i]]
        if len(choices)!=1:
            return None
        pair[i] = choices[0]
    if len(set(pair.values()))!=len(H.phases):
        return None
    def successor(A):
        return {i:j for c in A.components for i,j in zip(c,c[1:]+c[:1])}
    g,h = successor(G),successor(H)
    if any(pair[g[i]]!=h[pair[i]] for i in G.phases):
        return None
    P,Q0 = phase_order(G),phase_order(H)
    for i in G.phases:
        for j in G.phases:
            if P[i,j]!=Q0[pair[i],pair[j]]:
                return None
            if not P[i,j] and (u[i,pair[j]] or v[pair[i],j]):
                return None
    return pair


def perron_positive(P,R):
    """Sign on a matched primitive return inducing a stationary isomorphism.

    Compute det(I-tP), adj(I-tP)1 and 1^T adj(I-tP) R 1 by the
    adjugate recurrence. Use rational bisection with a derivative test.
    """
    if min(flat(R))>=0:
        return any(flat(R))
    if max(flat(R))<=0:
        return False
    note("adjugate sign")
    n = len(P)
    E = eye(n)
    M = E
    chi = [1]
    y = []
    q = []
    L = [sum(row) for row in R]
    for j in range(1,n+1):
        y.append(tuple(map(sum,M)))
        q.append(sum(a*b for a,b in zip(map(sum,trans(M)),L)))
        M = mul(P,M)
        a,r = divmod(-trace(M),j)
        assert not r
        chi.append(a)
        M = add(M,scale(a,E))
    assert M==zero(n,n) and any(q)
    if all(x>=0 for x in q):
        return True
    if all(x<=0 for x in q):
        return False
    # Height bound for chi*q and a safe separation exponent.
    H = sum(map(abs,chi))*sum(map(abs,q))
    a = 2*n
    k = (1+H).bit_length()
    steps = 1+a*k+a*a*(k+1)
    B = sum(i*abs(x) for i,x in enumerate(q))
    vectors = trans(y)

    def value(poly,t):
        v = 0
        for z in reversed(poly):
            v = v*t+z
        return v

    lo,hi = Q(0),Q(1)
    note("bisection")
    for _ in range(steps):
        c = value(q,lo)
        if abs(c)>B*(hi-lo):
            return c>0
        t = (lo+hi)/2
        det = value(chi,t)
        if det and all(value(u,t)*det>=0 for u in vectors):
            lo = t
        else:
            hi = t
    c = value(q,lo)
    assert c
    return c>0


def permitted_periods(v,b):
    """Membership modulo rotations and exchanges.

    In the chain l,2l,4l,... with l odd, every eligible exchange
    switches all missing positions strictly after its own position.
    Therefore all missing positions sharing the same last available
    switch must have the same bit. Before the first switch it is zero.
    """
    bits = {0:False}
    for j,x in enumerate(v,2):
        if b[j]:
            continue
        if not x%j:
            bit = False
        elif j%2 or x%j!=j//2:
            return False
        else:
            bit = True
        d = j
        while d%2==0:
            d //= 2
            if b[d]>=2:
                break
        else:
            d = 0
        if bits.setdefault(d,bit)!=bit:
            return False
    return True


def fixed_primitive(P,Q0,R):
    if P==((1,),):
        return True
    b = orbit_counts(P if len(P)<=len(Q0) else Q0)
    m = len(b)-1
    if all(b[2:]):
        return True
    note("periodic action test")
    if set(R)==set(eye(len(Q0))):
        W = incidence_word(P,Q0,R)
    else:
        W = signed_word(P,Q0,R,None)
    v = word_coordinates(P,Q0,W,tuple(range(2,m+1)))
    return permitted_periods(v,b)


def read_action(A,B,R):
    """Check the dimensions and integer entries, allowing an initial defect."""
    if not isinstance(R,(tuple,list)) or not all(isinstance(u,(tuple,list)) for u in R):
        raise ValueError("R must be a list of rows")
    R = mat(R)
    if len(R)!=len(A) or any(len(row)!=len(B) for row in R):
        raise ValueError("R must have order len(A) by len(B)")
    if any(type(x) is not int for x in flat(R)):
        raise ValueError("R must be integral")
    return R


def realizes(A,B,R):
    """Decide if a positive word A to B has product R B^a at some a >= 0.
    R is any integral rectangle with its rows indexed by A, columns by B.
    """
    A,B = read_matrix(A),read_matrix(B)
    R = read_action(A,B,R)
    if A and B and mul(A,R)!=mul(R,B):
        # Every forward product intertwines A and B. Kernels for right
        # multiplication by powers of B stabilize by its order. Conversely
        # a successful word can always be extended by shifts at B.
        R = mul(R,power(B,len(B)))
        if mul(A,R)!=mul(R,B):
            note("persistent defect")
            return False
        note("defect removed")
    A,F,G = recurrent_transport(A)
    B,X,Y = recurrent_transport(B)
    if not A or not B:
        return not A and not B
    R = chain(G,R,X)
    assert mul(A,R)==mul(R,B)
    if not same_spectrum(A,B):
        return False
    I,J = Graph(A),Graph(B)
    pair0 = stable_pair(A,B,R)
    if pair0 is None:
        return False
    pair = supported_pair(I,J,*pair0)
    if pair is None:
        note("phase rejection")
        return False
    by_period = {}
    for comp in I.components:
        p = len(comp)
        if len(I.phases)==1:
            by_period[p] = R
        elif p not in by_period:
            a = p*((len(A)+p-1)//p)
            by_period[p] = mul(power(A,a),R)
        for i in comp:
            T = block(by_period[p],i,pair[i])
            P,Q0 = I.blocks[i],J.blocks[pair[i]]
            assert mul(P,T)==mul(T,Q0)
            if not perron_positive(P,T):
                note("perron rejection")
                return False
            if i==comp[0] and not fixed_primitive(P,Q0,T):
                note("periodic rejection")
                return False
    return True


# --- Bounded regression, distinct from the general decision. ---


def example_pair():
    """Orders nine and twenty-seven in Section 16, upper rows copied from the exact separation data."""
    P = [0,0,30,56,212,263,556,336,576]
    T = [
        [0,0,0,0,0,0,10,11,9,18,17,21,71,71,70,87,86,90,183,187,186,113,111,112,192,192,192],
        [0,0,0,0,0,0,9,10,11,19,18,19,71,69,72,86,88,89,185,185,186,112,112,112,192,192,192],
        [0,0,0,0,0,0,10,10,10,18,18,20,70,70,72,87,87,89,185,185,186,112,112,112,192,192,192],
    ]
    return mat(T) + eye(27)[:-3], (tuple(P),) + eye(9)[:-1]


def binary_type(A):
    # Up to permutation and transient deletion, trace and determinant
    # distinguish binary 2 by 2 graphs except the repeated unit root.
    # There, record whether the two fixed points are connected.
    t = trace(A)
    d = A[0][0]*A[1][1] - A[0][1]*A[1][0]
    return t, d, t == 2 and d == 1 and bool(A[0][1] or A[1][0])


def regression():
    global _testing
    if not __debug__:
        raise RuntimeError("use Python without -O for the regression")
    _testing = True
    try:
        return _run_regression()
    finally:
        _testing = False


def _run_regression():
    _stats.clear()
    report = {}
    samples = [mat((v[:2], v[2:])) for v in product((-1, 0, 1), repeat=4)]
    for A in samples:
        H, P, K = row_reduce(A)
        assert mul(P, A) == H and mul(K, A) == zero(len(K), 2)
        assert is_int(inv(P + K))
        assert rows(mul(((7, 4), (5, 3)), A)) == H
        assert kernel(A, 2) == row_reduce(trans(A))[2]
    report["integer_reductions"] = len(samples)
    print("integer reductions passed", file=sys.stderr, flush=True)
    pairs = [(X, Y) for X in samples[::7] for Y in samples[::13]]
    for X, Y in pairs:
        assert parity(X, Y) == sg_count(X, Y, 2)
    report["two_parity_formulas"] = len(pairs)
    b = [0]
    for j in range(1, 7):
        b.append((2**j - sum(d*b[d] for d in range(1, j) if j % d == 0))//j)
        if j >= 2:
            assert sg_count(((2,),), ((1,),), j) == b[j] % j
            assert sg_count(((1,),), ((2,),), j) == 0
    assert sg_count(((-1,),), ((1,),), 3) == 0
    assert sg_count(((-1,),), ((1,),), 4) == 0
    report["binary_full_shift_orbits"] = b[1:]
    print("periodic sums passed", file=sys.stderr, flush=True)
    simple = (((1,),),)
    assert set(change_graph(simple, simple, simple, True)) == {((1,),), ((-1,),)}
    assert change_graph(simple, simple, simple, False) == (((1,),),)
    J = ((0, 1, 0), (0, 0, 1), (0, 0, 0))
    I = eye(3)
    O = Order((I, J, power(J, 2)), add(scale(2, I), J))
    units = list(O.units())

    def mod5(X):
        return mat(tuple(int(x.numerator * pow(x.denominator, -1, 5)) % 5
                         for x in row) for row in X)

    seen, todo = {I}, deque([I])
    while todo:
        X = todo.popleft()
        for g in units:
            a = mod5(mul(X, g))
            if a not in seen:
                seen.add(a)
                todo.append(a)
    assert len(seen) == 100
    report["units_of_truncated_order_mod_5"] = len(seen)

    def corners(p, c):
        A, B = ((p, 1), (0, p)), ((p, c), (0, p))
        G, H = Graph(A), Graph(B)
        G.prepare(1)
        H.prepare(1)
        pair = next(matchings(G, H))
        own = {u: u for u in G.phases}
        U = corner(G, H, filtered_space(G, G, own), filtered_space(H, H, own),
                   filtered_space(G, H, pair), filtered_space(H, G, own))
        if U is not None:
            assert mul(A, U) == mul(U, B)
        return U is not None

    assert corners(1, 2) is False
    assert corners(2, 2) is True
    assert corners(2, 3) is False
    report["three_corner_tests"] = "passed"
    # A noncommutative end algebra exercises the full graph search in
    # rank 2. Scalar action has one vertex. Compare every edge with a
    # determinant search at bound three and generate GL(2,F_3).
    for m in (1, 2, 3):
        brute = {((a,b),(c,d)) for a,b,c,d in product(range(-m,m+1), repeat=4)
                 if abs(a*d-b*c) == 1}
        assert {X for X, Xi in bounded_changes(2, m)} == brute
    L = (eye(2),)
    assert graph_bound(simple, L, L) == 48
    loops = integral_maps(simple, L, L, True)
    assert all(determinant_abs(A) == 1 for A in loops)
    residues = {tuple(x % 3 for x in flat(A)) for A in loops}
    assert len(residues) == 48
    report["general_graph_rank_two"] = {"bound": 48, "loop_count": len(loops),
                                         "GL2_mod_3": len(residues)}
    # Over Z[i] multiplication by 1+i has index 2. Its image modulo 3
    # together with the Gaussian units generates all eight nonzero elements.
    I2, J2 = eye(2), ((0, -1), (1, 0))
    gaussian = Order((I2, J2), add(I2, J2))
    base_units = integral_maps(gaussian.regular, gaussian.regular,
                               gaussian.regular, True)
    assert len(base_units) == 4
    ug = list(gaussian.units())
    U0, pending = {I2}, deque([I2])
    while pending:
        A = pending.popleft()
        for V in ug:
            X = mat(tuple(x.numerator*pow(x.denominator, -1, 3) % 3 for x in row)
                    for row in mul(A, V))
            if X not in U0:
                U0.add(X)
                pending.append(X)
    assert len(U0) == 8
    report["localized_gaussian_units_mod_3"] = len(U0)
    # A primitive pair with equal characteristic polynomial, one the
    # identity mod 2 and the other not. Both have determinant one.
    A, B = ((1,2),(2,5)), ((1,1),(4,5))
    assert not decide(A,B) and not decide(B,A)
    report["quadratic_integral_obstruction"] = "reject in both directions"
    Jp = ((0,1),(2,0))
    pell = Order((I2, Jp), I2)
    pp = integral_maps(pell.regular, pell.regular, pell.regular, True)
    assert all(determinant_abs(X) == 1 for X in pp)
    assert any(abs(trace(X)) > 2 for X in pp)
    # A pure rotation contributes one at the third level.
    rot = ((0,1,0),(0,0,1),(1,0,0))
    assert sg_count(rot, eye(3), 3) == 1
    with_exchange = ((1,1,0),(0,1,1),(1,0,0))
    assert orbit_counts(with_exchange) == (0,2,0)
    ex = Test(Graph(with_exchange))
    assert ex.contains((0,1)) and not ex.contains((1,0))
    report["periodic_subgroup"] = "rotation and exchange passed"
    print("rank-two graph and quadratic tests passed", file=sys.stderr, flush=True)
    print("localized lattice tests passed", file=sys.stderr, flush=True)
    graphs = [mat((v[:2], v[2:])) for v in product((0, 1), repeat=4)]
    count = 0
    for A in graphs:
        for B in graphs:
            result = decide(A, B)
            assert result == (binary_type(A) == binary_type(B)), (A, B, result)
            count += int(result)
    report["binary_2_by_2"] = {"ordered_pairs": len(graphs)**2, "accepted": count}
    print("binary graph tests passed", file=sys.stderr, flush=True)
    cases = [
        ("nilpotents", [[0, 3], [0, 0]], [[0]], True),
        ("empty vs recurrent", [], [[1]], False),
        ("two cycles", [[0, 1], [1, 0]], [[1, 0], [0, 1]], False),
        ("equal trace data, different order", [[1, 1], [0, 1]], eye(2), False),
        ("cycle links unequal", [[1, 1], [0, 1]], [[1, 2], [0, 1]], False),
        ("same phase cycle links", [[2, 1], [0, 2]], [[2, 2], [0, 2]], True),
        ("inconsistent signs", [[1, 1], [0, 5]], [[1, 3], [0, 5]], False),
        ("permitted signs", [[1, 1], [0, 5]], [[1, 5], [0, 5]], True),
        ("period two", [[0, 2], [3, 0]], [[0, 3], [2, 0]], True),
        ("singular primitive", [[1, 1], [1, 1]], [[2]], True),
        ("two transient sides", [[2, 3, 0], [0, 0, 2], [0, 0, 3]],
         [[2, 6], [0, 3]], True),
        ("mixed periods",
         [[0, 1, 1], [1, 0, 0], [0, 0, 2]],
         [[0, 1, 0], [1, 0, 1], [0, 0, 2]], True),
    ]
    for a in range(1, 5):
        cases.append(("Baker " + str(a), [[1, a+1], [a, 1]],
                      [[1, a*(a+1)], [1, 1]], True))
    out = {}
    for key, A, B, expected in cases:
        ans, back = decide(A, B), decide(B, A)
        assert ans == back == expected, (key, ans, back, expected)
        out[key] = ans
        print(key, ans, file=sys.stderr, flush=True)
    report["bidirectional"] = out
    # Use multiple loops of lengths 4 through 7.
    X = ((0, 0, 0, 2, 2, 2, 2),) + eye(7)[:-1]
    assert orbit_counts(X) == (0, 0, 0, 0)
    assert word_value(signed_word(X, X, eye(len(X)), 1), 3) == 0
    report["missing_periods"] = [1, 2, 3]
    A, C = example_pair()
    assert decide(A, C) is False and decide(C, A) is False
    assert orbit_counts(C) == (0, 0, 0)
    report["companion_orders_27_and_9"] = "reject in both directions"
    assert _stats["finite integral graph"] and _stats["lattice neighbor"]
    assert _stats["joint finite image"] and _stats["two-object order"]
    assert _stats["nonzero parity with zero self-image"] == 2
    D = ((2,0),(0,0))
    delayed = [
        (D,D,((1,-4),(0,6)),True),
        (D,D,((1,0),(1,0)),False),
        (D,D,((3,9),(0,0)),False),
        (D,D,((-1,9),(0,0)),False),
        (D,((2,),),((2,),(0,)),True),
        (((2,),),D,((1,-1),),True),
        ((),((0,),),(),True),
        (((0,),),(),((),),True),
    ]
    for A,B,R,expected in delayed:
        assert realizes(A,B,R)==expected
    assert _stats["defect removed"] and _stats["persistent defect"]
    report["arbitrary_rectangles"] = len(delayed)
    report["branches"] = dict(_stats)
    report["status"] = "passed"
    return report


def main():
    if len(sys.argv)>2 or sys.argv[1:] in (["--help"],["-h"]):
        print("Usage: python williams.py [input.json | --self-test]\n"
              "Use [A,B] for strong shift equivalence, [A,B,R] for a prescribed action.\n"
              "R may be signed. The forward product is R times some B^a with a >= 0.\n"
              "Standard input is read if no file is named.")
        return
    if sys.argv[1:]==["--self-test"]:
        print(json.dumps(regression(),indent=2))
        return
    # Inputs are local mathematical data. Allow arbitrarily large integer
    # literals under the same finite-memory qualification as matrix sizes.
    if hasattr(sys,"set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    if len(sys.argv)==2:
        with open(sys.argv[1],encoding="utf-8-sig") as f:
            data = json.load(f)
    else:
        data = json.load(sys.stdin)
    if not isinstance(data,list) or len(data) not in (2,3):
        raise ValueError("use [A,B] or [A,B,R]")
    if len(data)==2:
        print(json.dumps({"strong_shift_equivalent":decide(*data)}))
    else:
        print(json.dumps({"action_realizable":realizes(*data)}))


if __name__=="__main__":
    main()
