# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bao–Harper Conjecture 1 on entropy combinations of max multiflows in finite 2-graphs

## Original statement

    For arbitrary real coefficients $\alpha_I$, indexed by the subsets $I\subseteq[k]$, put $R(x)=\sum_{I\subseteq[k]}\alpha_I x_I$. Prove or disprove the following assertion for every finite 2-graph with the boundary and capacity data below and every such choice of coefficients.
    
    If $R(V)\ge0$ for every multiflow and $R(V)\ne0$ for at least one multiflow, then every max multiflow satisfies
    $$
    R(S)=R(V).
    $$

## Source or original work

    Ning Bao and Jonathan Harper, Bit threads on hypergraphs, arXiv:2012.07872v1 (14 December 2020), DOI 10.48550/arXiv.2012.07872. §3.2, Conjecture 1, equations (3.21)–(3.23) and footnote 5, printed p. 18 (PDF p. 19). Footnote 5 includes 2-graphs.

## Definitions and assumptions

    Let $X$ be a finite vertex set, $k\ge 0$ an integer, and $b:[k]\hookrightarrow X$ an injective boundary labelling, where $[k]=\{i\in\mathbb N:i<k\}$. Let $c:X\times X\to\mathbb R$ be symmetric and nonnegative with $c(u,u)=0$. For each $I\subseteq[k]$, set
    $$
    S_I=\min_{W\subseteq X,\ b^{-1}(W)=I}\;\sum_{u\in W,\,v\notin W} c(u,v).
    $$
    
    A multiflow assigns to each $i<j$ an antisymmetric real flow $f_{ij}$ on $X\times X$ and a thread amount $N_{ij}\ge0$. The divergence $\sum_{v\in X} f_{ij}(u,v)$ is $N_{ij}$ at $b(i)$, $-N_{ij}$ at $b(j)$, and zero elsewhere. The shared capacity bound is $\sum_{i<j}|f_{ij}(u,v)|\le c(u,v)$ for all $u,v\in X$. For this multiflow, let $V_I$ be the sum of $N_{ij}$ over the pairs $i<j$ with exactly one index in $I$. A max multiflow satisfies $V_{\{i\}}=S_{\{i\}}$ for every $i\in[k]$.
