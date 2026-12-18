"""Exact word lengths, semilinear product sets and positive certificates.

Usage: python products.py [--length L | --products L] [input.json]
Read standard input if the filename is omitted. [A,B] requests a word,
[A,B,R] requests forward product R B^a for some a >= 0. Default mode
uses the proposed decision, then minimizes length and then delay.
--length tests just one length, independent of the unbounded decision.
--products takes [A,B] and prints a finite union of linear sets at length L.
The fixed-length searches can be very large. Resource failures give no answer.
The companion verify.py checks a positive word independently.
"""

import argparse
import json
import sys
from dataclasses import dataclass
from itertools import combinations, permutations, product
from math import lcm

from williams import (add, columns, decide, eye, flat, left_inverse, mat, mul,
                      power, read_action, read_matrix, realizes, rows, scale,
                      tab, trans, zero)
from verify import verify


# --- Nonnegative integer solutions of linear equations. ---


def plus(x, y):
    return tuple(a+b for a,b in zip(x,y,strict=True))


def minus(x, y):
    return tuple(a-b for a,b in zip(x,y,strict=True))


def dot(x, y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def below(x, y):
    return all(a<=b for a,b in zip(x,y,strict=True))


def kernel_generators(n, constraints):
    """Generate N^n intersected with a kernel by adjoining rows one at a time.

    For a new functional, complete opposite-sign sums unless a nonzero
    vector already divides the sum with conformal remainder. Dickson's
    lemma applied to (vector, absolute value) separately by sign gives
    termination. The zero-value vectors generate the new kernel.
    """
    basis = eye(n)
    for row in constraints:
        if not basis:
            break
        if not any(row):
            continue
        pool = [(x,dot(x,row)) for x in basis]
        j = 0
        while j < len(pool):
            x, a = pool[j]
            for k in range(j):
                y, b = pool[k]
                if a*b >= 0:
                    continue
                v, c = plus(x,y), a+b
                if not any((0<=w<=c or c<=w<=0) and below(u,v) for u,w in pool):
                    pool.append((v,c))
            j += 1
        kept = []
        for v in sorted((x for x,a in pool if not a),key=sum):
            if not any(below(u,v) for u in kept):
                kept.append(v)
        basis = tuple(kept)
    return basis


def affine(n, constraints):
    """For rows (c,b) solve c*x+b=0. Return (offsets, common generators)."""
    g = kernel_generators(n+1,constraints)
    return tuple(x[:-1] for x in g if x[-1]==1), tuple(x[:-1] for x in g if not x[-1])


def multiply(X, Y, width):
    # Empty rectangular matrices need an explicit output width.
    return mul(X,Y) if Y else zero(len(X),width)


def evaluate(A, B, word):
    """Linear residuals of the strip equations and the two products."""
    F = G = eye(len(A))
    X = A
    r = []
    for U,V in word:
        r.extend(minus(flat(multiply(U,V,len(U))),flat(X)))
        X = multiply(V,U,len(V))
        F = multiply(F,U,len(V))
        G = multiply(V,G,len(A))
    r.extend(minus(flat(X),flat(B)))
    return tuple(r), F, G


def combine_word(base, increments, values):
    out = base
    for inc, t in zip(increments,values,strict=True):
        if t:
            out = tuple((add(x,scale(t,u)),add(y,scale(t,v)))
                        for (x,y),(u,v) in zip(out,inc,strict=True))
    return out


@dataclass(frozen=True)
class Family:
    """All products (F,G) + sum n_i * vectors[i], with n_i >= 0.

    The same combination applied to the word gives the actual factors.
    """
    F: tuple
    G: tuple
    vectors: tuple
    base: tuple
    steps: tuple

    def point(self, ns):
        if len(ns)!=len(self.steps) or any(type(x) is not int or x<0 for x in ns):
            raise ValueError("expected one natural coefficient per vector")
        F,G = self.F,self.G
        for (V,W),t in zip(self.vectors,ns,strict=True):
            F,G = add(F,scale(t,V)),add(G,scale(t,W))
        return F,G,combine_word(self.base,self.steps,ns)

    def match(self, F=None, G=None):
        """Return a realizing word or None. Either coordinate may be free."""
        n = len(self.vectors)
        eqs = []
        for i,(base,target) in enumerate(((self.F,F),(self.G,G))):
            if target is None:
                continue
            if len(target)!=len(base) or any(len(x)!=len(y) for x,y in zip(base,target)):
                raise ValueError("wrong shape for specified product")
            ds = minus(flat(base),flat(target))
            if any(x>0 for x in ds):
                return None
            if not any(ds):
                if not n:
                    continue
            elif not n:
                return None
            columns_i = [flat(v[i]) for v in self.vectors]
            eqs.extend(tuple(c[j] for c in columns_i)+(d,) for j,d in enumerate(ds))
        if not eqs:
            return self.base
        starts,_ = affine(n,eqs)
        return self.point(starts[0])[2] if starts else None

    def data(self):
        return {"offset":(self.F,self.G),"generators":self.vectors}


def singleton(A,B,word):
    d,F,G = evaluate(A,B,word)
    assert not any(d)
    return Family(F,G,(),word,())


def reverse(word):
    return tuple((V,U) for U,V in reversed(word))


# --- Successive factorizations with nonzero summands. ---


def summands(A, i, j):
    """All nonzero u v <= A covering the first nonzero position (i,j)."""
    for a in range(1,A[i][j]+1):
        for b in range(1,A[i][j]//a+1):
            for u in product(*((a,) if k==i else range(A[k][j]//b+1)
                               for k in range(len(A)))):
                limits = (min(A[k][h]//t for k,t in enumerate(u) if t)
                          for h in range(len(A)))
                for v in product(*((b,) if h==j else range(m+1)
                                   for h,m in enumerate(limits))):
                    yield u,v


def decompositions(A, at_most=None):
    """All factorizations with nonzero outer terms up to permutation."""
    def children(X,terms,previous):
        p = next(((i,j) for i,row in enumerate(X) for j,x in enumerate(row) if x),None)
        if p is None:
            U = tuple(tuple(u[i] for u,v in terms) for i in range(len(X)))
            V = tuple(v for u,v in terms)
            yield True,(U,V)
            return
        if at_most is not None and len(terms)>=at_most:
            return
        for u,v in summands(X,*p):
            if previous==p and (u,v)<terms[-1]:
                continue
            Y = tuple(tuple(x-a*b for x,b in zip(row,v)) for a,row in zip(u,X))
            yield False,(Y,terms+((u,v),),p)
    stack = [children(A,(),None)]
    while stack:
        item = next(stack[-1],None)
        if item is None:
            stack.pop()
        elif item[0]:
            yield item[1]
        else:
            stack.append(children(*item[1]))


def anchored(A, length, end_bound):
    """Enumerate all vertices on returns to the initial boundary."""
    if not length:
        yield (),A
        return
    def choices(X,k):
        return decompositions(X,end_bound if k+1==length else None)
    stack = [choices(A,0)]
    path = []
    while stack:
        step = next(stack[-1],None)
        if step is None:
            stack.pop()
            if path:
                path.pop()
            continue
        U,V = step
        Y = multiply(V,U,len(V))
        if len(stack)==length:
            yield tuple(path)+(step,),Y
        else:
            path.append(step)
            stack.append(choices(Y,len(path)))


def essential(A):
    return all(map(any,A)) and all(map(any,trans(A)))


def one_boundary(A,B,length):
    """All words from A when B is essential, modulo intermediate names."""
    assert length and essential(B)
    for w,Y in anchored(A,length,len(B)):
        if len(Y)!=len(B):
            continue
        U,V = w[-1]
        for p in permutations(range(len(B))):
            if any(Y[p[i]][p[j]]!=x for i,row in enumerate(B)
                   for j,x in enumerate(row)):
                continue
            X = tuple(tuple(row[j] for j in p) for row in U)
            Z = tuple(V[i] for i in p)
            yield w[:-1]+((X,Z),)


# --- General boundary data. See Theorem 20.6 and the accompanying guide. ---


def overlaps(m,n,i,last):
    """Match a subset of the left returns with right returns at level i."""
    counts = (n,) if i==0 else (m,) if i==last else range(min(m,n),-1,-1)
    for k in counts:
        if k>min(m,n):
            continue
        for source in combinations(range(m),k):
            for target in permutations(range(n),k):
                pairs = dict(zip(source,target))
                if i==last:
                    rev = dict(zip(target,source))
                    yield tuple((rev.get(b),b) for b in range(n))
                else:
                    yield (tuple((a,pairs.get(a)) for a in range(m)) +
                           tuple((None,b) for b in range(n) if b not in target))


def aligned(L,R):
    """Right returns R are already reversed into left-to-right order."""
    last = len(L)
    ls = [len(L[0][0])]+[len(V) for U,V in L]
    rs = [len(R[0][0])]+[len(V) for U,V in R]

    def same(i,A,B):
        U,V = L[i]
        X,Y = R[i]
        return all(U[a][c]==X[b][d] and V[c][a]==Y[d][b]
                   for a,b in A if a is not None and b is not None
                   for c,d in B if c is not None and d is not None)

    stack = [overlaps(ls[0],rs[0],0,last)]
    result = []
    while stack:
        p = next(stack[-1],None)
        if p is None:
            stack.pop()
            if result:
                result.pop()
            continue
        i = len(result)
        if i and not same(i-1,result[-1],p):
            continue
        if i==last:
            yield result+[p]
        else:
            result.append(p)
            stack.append(overlaps(ls[i+1],rs[i+1],i+1,last))


def return_graph(L,R,idx):
    loc,owner,levels = [],[],[]
    for i,layer in enumerate(idx):
        levels.append(list(range(len(loc),len(loc)+len(layer))))
        loc.extend([i]*len(layer))
        owner.extend(int(a is not None)+2*int(b is not None) for a,b in layer)
    edges = {}
    for i,(left,right) in enumerate(zip(L,R)):
        for a,x in zip(idx[i],levels[i]):
            for b,y in zip(idx[i+1],levels[i+1]):
                common = owner[x]&owner[y]
                if common:
                    j = 0 if common&1 else 1
                    U,V = (left,right)[j]
                    u,v = U[a[j]][b[j]], V[b[j]][a[j]]
                    if u:
                        edges[x,y] = u
                    if v:
                        edges[y,x] = v
    return levels,loc,owner,edges


def labels(owner,edges):
    """Each exclusive vertex can be an origin or a destination.
    A vertex with both sets originally the same singleton can be
    made an origin, enlarging its Q consistently on all predecessors.
    """
    exclusive = [v for v,m in enumerate(owner) if m!=3]
    for roles in product((0,1),repeat=len(exclusive)):
        P,Q = list(owner),list(owner)
        for v,role in zip(exclusive,roles):
            if role:
                P[v] = 3
            else:
                Q[v] = 3
        if all((P[x]&P[y])==P[x] and (Q[x]&Q[y])==Q[y] for x,y in edges):
            yield P,Q


def complete(levels,loc,edges,P,Q):
    """Add universal incoming vectors. Only arrows entering destinations
    with both elements in P can still have unspecified multiplicity.
    """
    layers = [list(z) for z in levels]
    where = list(loc)
    E = dict(edges)
    free = []
    last = len(layers)-1
    for mask in (1,2):
        origins = [i for i,p in enumerate(P) if p==mask and Q[i]==3]
        targets = [i for i,q in enumerate(Q) if q==3-mask and P[i]==3]
        if not origins or not targets:
            continue
        known = set()
        sources = list(origins)
        # A path of vertices having disjoint boundary sets has at most
        # last-2 arrows. Form all allowed columns for one depth together.
        for _ in range(last-1):
            fresh = []
            for i in range(1,last):
                adj = [y for y in sources if abs(where[y]-i)==1]
                if not adj:
                    continue
                c = [tuple((1 if where[y]<i else -1)*E.get((z,y),0)
                           for y in adj) for z in layers[i]]
                for g in kernel_generators(len(adj),c):
                    key = i,tuple((y,t) for y,t in zip(adj,g) if t)
                    if key in known:
                        continue
                    known.add(key)
                    v = len(where)
                    where.append(i)
                    layers[i].append(v)
                    fresh.append(v)
                    for y,t in key[1]:
                        E[y,v] = t
            if not fresh:
                break
            sources.extend(fresh)
        free.extend((u,v) for u in sources for v in targets if abs(where[u]-where[v])==1)
    return layers,E,free


def matrices(levels,E):
    def part(X,Y):
        return tuple(tuple(E.get((i,j),0) for j in Y) for i in X)
    return tuple((part(a,b),part(b,a)) for a,b in zip(levels,levels[1:]))


def solve_strip(A,B,layers,edges,free):
    """Each path uses at most one free arrow. Evaluation is affine."""
    base = matrices(layers,edges)
    residual,F,G = evaluate(A,B,base)
    if not free:
        if not any(residual):
            yield Family(F,G,(),base,())
        return
    columns = []
    for e in free:
        assert e not in edges
        trial = matrices(layers,{**edges,e:1})
        columns.append(minus(evaluate(A,B,trial)[0],residual))
    c = (tuple(x)+(z,) for x,z in zip(zip(*columns),residual,strict=True))
    offsets,gens = affine(len(free),c)
    if not offsets:
        return
    vectors,steps = [],[]
    for v in gens:
        change = dict(zip(free,v))
        r,U,V = evaluate(A,B,matrices(layers,{**edges,**change}))
        assert r==residual
        dF,dG = add(U,scale(-1,F)),add(V,scale(-1,G))
        if any(flat(dF)) or any(flat(dG)):
            vectors.append((dF,dG))
            steps.append(matrices(layers,change))
    for x in offsets:
        w = matrices(layers,{**edges,**dict(zip(free,x))})
        r,U,V = evaluate(A,B,w)
        assert not any(r)
        yield Family(U,V,tuple(vectors),w,tuple(steps))


def families(A,B,length):
    """Generate the entire union, with possible repetition."""
    A,B = read_matrix(A),read_matrix(B)
    if type(length) is not int or length<0:
        raise ValueError("use a nonnegative integer length")
    if length==0:
        if A==B:
            yield singleton(A,B,())
        return
    if essential(B) and (not essential(A) or sum(flat(A))<=sum(flat(B))):
        for w in one_boundary(A,B,length):
            yield singleton(A,B,w)
        return
    if essential(A):
        for w in one_boundary(B,A,length):
            yield singleton(A,B,reverse(w))
        return
    for L,_ in anchored(A,length,len(B)):
        for backwards,_ in anchored(B,length,len(A)):
            R = reverse(backwards)
            for idx in aligned(L,R):
                levels,loc,owners,E = return_graph(L,R,idx)
                for P,Q in labels(owners,E):
                    yield from solve_strip(A,B,*complete(levels,loc,E,P,Q))


# --- Minimizing length and delay. ---


def targets(A,B,R,length):
    """Finite list of possible delayed products, in increasing delay order."""
    if R is None:
        yield None,None
        return
    m,n = len(A),len(B)
    seen = set()
    if not n:
        yield 0,R
        return
    C = columns(power(B,n))
    if C:
        M = mul(R,C)
        if len(rows(trans(M)))!=len(C[0]):
            return
        T = mul(C,left_inverse(M))
        assert mul(T,M)==C
        ones = tuple((1,)*n for _ in range(m))
        Z = mul(mul(power(A,length),ones),power(B,length))
        bound = int(max(flat(mul(mat(tuple(map(abs,u)) for u in T),Z))))
    else:
        bound = 0
    period = lcm(*range(1,n+1))
    expired = set()
    F = R
    D = power(B,length)
    for a in range(n+period*(1+n*n*bound)):
        if F in seen:
            break
        seen.add(F)
        if a>=n and max(flat(D))>bound:
            expired.add(a%period)
            if len(expired)==period:
                break
        elif (not any(x<0 for x in flat(F)) and
              multiply(A,F,n)==multiply(F,B,n)):
            yield a,F
        F = multiply(F,B,n)
        D = mul(D,B)


def certificate(A,B,R,word,delay):
    r,F,G = evaluate(A,B,word)
    assert not any(r)
    query = [A,B] if R is None else [A,B,R]
    c = dict(exists=True,input=query,length=len(word),delay=delay,word=word,
             forward=F,reverse=G)
    verify(c,query)
    return c


def exact(A,B,length,R=None):
    """One word of the required length with least delay, or None."""
    if type(length) is not int or length<0:
        raise ValueError("use a nonnegative integer length")
    A,B = read_matrix(A),read_matrix(B)
    if R is not None:
        R = read_action(A,B,R)
    for delay,F in targets(A,B,R,length):
        for family in families(A,B,length):
            w = family.match(F)
            if w is not None:
                return certificate(A,B,R,w,delay)
    return None


def shortest(A,B,R=None):
    """Return None if the unbounded decision fails, else a shortest word."""
    A,B = read_matrix(A),read_matrix(B)
    ok = decide(A,B) if R is None else realizes(A,B,R)
    if not ok:
        return None
    length = 0
    while True:
        answer = exact(A,B,length,R)
        if answer is not None:
            return answer
        length += 1


def main():
    if hasattr(sys,"set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    opt = parser.add_mutually_exclusive_group()
    opt.add_argument("--length",type=int,metavar="L")
    opt.add_argument("--products",type=int,metavar="L")
    parser.add_argument("file",nargs="?")
    args = parser.parse_args()
    if args.file:
        with open(args.file,encoding="utf-8-sig") as f:
            data = json.load(f)
    else:
        data = json.load(sys.stdin)
    if not isinstance(data,list) or len(data) not in (2,3) or (len(data)==3 and data[2] is None):
        parser.error("use [A,B] or [A,B,R]")
    if args.products is not None:
        if len(data)!=2:
            parser.error("--products requires [A,B]")
        seen = set()
        result = []
        for t in families(*data,args.products):
            key = t.F,t.G,t.vectors
            if key not in seen:
                seen.add(key)
                result.append(t.data())
        print(json.dumps(dict(input=data,length=args.products,union=result)))
        return
    if args.length is None:
        answer = shortest(*data)
    else:
        answer = exact(data[0],data[1],args.length,*data[2:])
    if answer is None:
        answer = dict(exists=False,input=data,requested_length=args.length)
    print(json.dumps(answer))


if __name__=="__main__":
    main()
