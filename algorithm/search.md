# Product sets and shortest words

See the [commands and examples](README.md). This is an account of the implementation associated to [the manuscript](../papers/williams-sse-decision.tex), especially §20.7. The fixed-length argument, the general decision and the direct check of a chosen word have different dependencies.

## 1. Solver for unbounded length

[The reference program](williams.py) retains the lattice and periodic computations of the preceding corrected version. It now accepts an arbitrary integral rectangle $R$ of the given shape. Every forward product $F$ satisfies $AF=FB$. Hence a necessary condition for $F=RB^a$ is
$$
                     (AR-RB)B^a=0.
$$
The right kernels here, meaning row vectors killed under right multiplication, stabilize by $j$ steps for $B$ of order $j$. If $R$ already intertwines, just use it. Otherwise replace it by $RB^j$ and check intertwining. A negative result is conclusive. This does not lose any word because appending the positive pair $(B,I)$ as often as needed realizes every larger exponent. Conversely a word for the replacement already has the required form for the original rectangle. If either side is empty, the equation holds automatically. The previous implementation raised an input error for a valid rectangle with an initial defect.

The unmarked and prescribed decisions use the general theorems of the paper. In particular the arithmetic shortcuts, infinite-time positivity criterion, and transformation of primitive comparisons into finite obstructions need justification beyond these tests. Only the helper functions for matrix arithmetic, dimensions and linear algebra from this module are used in the fixed-length search.

## 2. A single length

The public generator `families(A,B,length)` in [products.py](products.py) gives objects `Family(F,G,vectors,base,steps)`. For every nonnegative coefficient list $k$ of the right length, `point(k)` returns two products and a word that realizes them. Its entries are the offsets plus the linear combination of the generators. `match(F=...,G=...)` solves for exact product data in that family, allowing either argument to be free. There is no uniqueness claim for the families, the points, or the legal words. The output covers all **product pairs**. There may be many more words with the same pair. The empty tuple is a valid length-zero word, and `None` denotes failure.

### Returning to a boundary

Use levels $0$ through $l$ as in the proof. Retain vertices that both come from and lead to at least one boundary. Write $P,Q$ for their respective sets of possible boundaries. Mark the left and right boundaries by bits 1 and 2. A vertex belongs to the left return graph if both $P,Q$ contain 1, and analogously for the right graph. Every path with endpoints in the same return graph stays inside it. Thus all the two-step relations restrict to each of the two return graphs.

For the left return graph, every vertex at level $i>0$ has both an incoming arrow from and an outgoing arrow to the preceding level, by the monotone-path argument. Therefore in enumerating a return graph from its own boundary, we need only factorizations $UV=X$ with all outer terms nonzero. The next matrix is $VU$. To get all decompositions up to permutation, take the first nonzero cell of the remaining matrix. Enumerate each outer product covering that cell and bounded above by the remainder. Both positive entries at the cell are bounded by its value. Each remaining column or row coordinate is bounded using the opposite one of these two entries. Remove the term and repeat. While the cell stays the same, the terms at this cell may be taken in lexicographic order. In any decomposition all terms covering that cell can be put first in this order. Each step decreases the entry sum. The zero matrix gives the empty list. The final number of returning vertices cannot exceed the order of the opposite endpoint, which bounds the final split.

Reversing the enumeration from $B$ exchanges the roles of the two rectangles at every step. If either endpoint is essential, the single enumeration from the opposite end suffices by Corollary 20.8. The last level then requires only checking all endpoint names, including permutations used to recover the products on the supplied indices. This includes the case of an empty endpoint.

### Combining two return graphs

In the general case, enumerate partial matches of the two lists level by level. The intersection consists of vertices common to both return graphs. At level zero every right return must occur in the left graph, and at level $l$ every left return must occur in the right one. Fix the actual boundary names in these two levels. The two enumerations must agree on all arrows with both endpoints in the intersection. This is what `overlaps`, `aligned` and `return_graph` check. Their union then fixes precisely the arrows whose source and target have a common returning boundary, including zero multiplicities.

A vertex in just the left graph originally has one of the following assignments, written as masks.
$$
             (P,Q)=(1,3),\quad(3,1),\quad(1,1).
$$
We can enlarge the last assignment to the first simultaneously for all such vertices. Indeed along an arrow $P$ increases and $Q$ decreases by inclusion. Any predecessor of a vertex with $(1,1)$ has $P=1$, and its $Q$ contains 1, so after the enlargement all these predecessors have $Q=3$. The same works for the right graph with 1 and 2 interchanged. The two enlarged cases give all possibilities needed by `labels`. For a path with distinct boundary sets, direct departures may now use a previously unnecessary vertex. This is harmless. We keep the option of zero multiplicity and impose every original matrix equation.

### Generating the middle vertices

For instance, consider the vertices with $(P,Q)=(1,2)$. Their external predecessors are of type $(1,3)$, and their external successors of type $(3,2)$. If one end is missing we do not need any of these middle vertices. The only other case interchanges 1 and 2. Within one type the maximum length of a path is $l-2$ by the switching argument. Treat these two directions separately.

At a given level and depth, allow as possible incoming sources the external predecessors and all earlier middle vertices at either adjacent level. For a proposed column $x$ write down the return equations ending at this vertex. For each $z$ at its level, take the sum of $c_{zy} x_y$ over the preceding level and subtract the sum over the next level. All coefficients $c_{zy}$ here are already fixed. Future edges end either farther along the construction or at an external successor, neither of which can be one of these sources. Therefore `complete` can include one vertex for every nonzero generator of this nonnegative homogeneous system. Repeat in common rounds up to depth $l-2$, or stop if a round adds nothing. No new inputs would then be available in the next round. An identical column at the same level and in the same direction uses the previous vertex.

There is a useful way to check the construction even if a vertex of an earlier round is used again. Denote the full directed adjacency of an original strip by $C$, and the new one by $E$. The indices $X$ of the two return graphs together are retained, with compatible names. Denote the old middle indices by $U$ and the expanded list by $V$. We can arrange
$$
                    E L=L C,\qquad
                    L=\begin{pmatrix}I_X&0\\0&W\end{pmatrix}
$$
with rows indexed by $X,V$ and columns by $X,U$. The rectangular matrix $W$ is nonnegative integral, supported on equal levels and equal directions. This is only an existence argument for a given original word. The algorithm need not know $W$.

Construct the columns of $W$ in increasing order of the maximum length of an old middle path ending at that column. For an old middle vertex $u$ at level $i$ and depth $a$, the desired incoming column $x=(LC)_{\bullet u}$ is already determined. Its support is among external predecessors and middle vertices of rounds strictly below $a$. It satisfies the new incoming equations. Indeed for a new starting vertex $z$ at level $i$, let $\epsilon_y$ be the sign of an adjacent level, positive on the left and negative on the right. Then
$$
 \sum_y\epsilon_y E_{zy}x_y
  =\sum_b\epsilon_b(EL)_{zb} C_{bu}
  =\sum_b\epsilon_b(LC)_{zb} C_{bu}
  =0 .
$$
For the middle equality only columns $b$ with an arrow $b\to u$ matter. Those are previous middle columns or external predecessors. The latter have fixed incoming arrows from the return graphs and no other incoming arrows. The final equality uses the original return equations and the level support of $L$. Starting rows not yet created at round $a$ have zero coefficients in these equations.

Express $x$ as a nonnegative integral sum of the generators in that round. Use these multiplicities as the column $W_{\bullet u}$, on the corresponding new vertices. The identity $E L=L C$ now holds in this column. A generator represented earlier is used at its existing index. This is valid since it has the same incoming column, extended by zeros, and later rounds never modify this column. If one round adds no generators, repeating with the same sources and equations gives the same columns forever. This proves the induction even in the case of early termination of the loop.

Keep the original direct arrows on $X$ and take $E_{VX}=W C_{UX}$ for the exits. The identity is now true on the remaining columns as well, since the corresponding block of $L$ is identity. It restricts to each specified sequence of levels. In particular every relation with its final vertex in $X$ is inherited from the old strip. All other return equations hold by construction of the incoming columns. Both boundary products are unchanged, because $L$ on each boundary is the identity. Thus even though the list includes columns not used by this particular word, it preserves the whole set of realizable product pairs.

### Finishing by linear equations

The free arrows now go from an external predecessor or a middle vertex to an external successor of the same orientation. Every free arrow ends at a vertex with $P=3$. The value 3 persists along any continuation, while no free arrow starts there. Hence the entries of the strip equations and both product matrices are affine linear in all free multiplicities together. In `solve_strip` evaluate at zero and at the coordinate vectors. Adjoin a final homogenizing variable and take the generators for the integral nonnegative kernel. Precisely one generator at height one together with any combination at height zero gives each solution at height one. Within each family the same linear combination of arrow increments produces a word for the indicated products. Directions giving zero in both products may be omitted. The algorithm checks the original equations, so any excessive choices in constructing the list can give only actual words.

The algorithm for `kernel_generators` is proved just after Example 20.9. It uses completion by opposite-sign sums for one equation at a time. Only nonzero vectors are kept. In testing dominance it uses both the vector and the signed value on the new row. Testing only the vector before finishing the row could lose solutions.

## 3. Delay and verification

`targets` uses Corollary 20.7 to obtain a finite list of delayed candidates. The matrix $C$ is a column basis of the range of $B^j$, and $T=C(RC)^+$ for a rational left inverse of $RC$. If the range has dimension zero, use bound zero. The bound for integral entries can be rounded down. Exceeding it eliminates that residue in the progression of period $\operatorname{lcm}(1,\ldots,j)$. Repetition of $RB^a$ ends the search because every subsequent product is then a repeat. The first successful trial is the minimum delay at this length. If the input is unmarked, there is only a single trial with both products free.

The separate [verifier](verify.py) takes the row count of each reverse factor to specify the next order. This permits zero-row factors without ambiguity. It checks the exact factor entries and multiplies on both sides, including a final check of $FG=A^l$ and $GF=B^l$. The input in the certificate can also be checked against a separately supplied file. Verifying any positive word depends only on the elementary definition. No theorem about shortest length or about a negative decision is used for this purpose.
