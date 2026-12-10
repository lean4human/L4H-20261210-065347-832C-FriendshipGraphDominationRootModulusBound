# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    An upper bound on the modulus of friendship-graph domination roots (Alikhani–Brown–Jahari, Question 3.2)

## Original statement

    Alikhani, Brown and Jahari asked for a good upper bound on the modulus of the domination roots of the friendship graph $F_n$. Rather’s Corollary 4.2 gives the following bound. For every natural number $n \ge 1$ and every $z \in \mathbb{C}$ with $D(F_n,z)=0$,
    $$
    |z| \le 1+\sqrt{\frac{n}{\log 2}}.
    $$
    Here $\log$ denotes the natural logarithm.

## Source or original work

    S. Alikhani, J. I. Brown and S. Jahari, On the domination polynomials of friendship graphs, Filomat 30(1) (2016), pp. 169–178. Question 3.2 is restated in Rather’s arXiv:2604.08998v2, §2, Open Problem 2.6(ii), p. 4. The bound recorded here is Rather’s Corollary 4.2, §4, p. 9.

## Definitions and assumptions

    For $n \ge 1$, the friendship graph $F_n$ is formed by gluing $n$ triangles at a single common vertex, with all other vertices distinct. For a finite simple graph $G$, its domination polynomial is $D(G,x)=\sum_S x^{|S|}$, where $S$ ranges over vertex subsets such that each vertex is in $S$ or adjacent to a vertex in $S$. By Theorem 2.2,
    $$
    D(F_n,x)=(2x+x^2)^n+x(1+x)^{2n}.
    $$
