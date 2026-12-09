# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Convex forbidden subgraphs in k-median graphs (Yan, Xie, Huang and Xu, Problem 5.2)

## Original statement

    Does every finite $K_{2,4}$-free $k$-median graph that fails to be median contain a convex copy of $Q_3^-$ or a convex copy of $K_{2,3}$?

## Source or original work

    Meilin Yan, Yan-Ting Xie, Zhaoman Huang and Shou-Jun Xu, Modularity and hypercube characterizations for k-median graphs, arXiv:2612.06800v1 (4 December 2026), DOI 10.48550/arXiv.2612.06800. §5, Problem 5.2, printed and PDF p. 13. Definitions in §1, p. 2, and §2, pp. 4–5. Figure 1 on p. 3 depicts the two patterns.

## Definitions and assumptions

    All graphs are simple and undirected. The ambient graph $G$ is connected and $k\ge 1$ is an integer. Write $I_G(x,y)$ for the set of all vertices on shortest $x$–$y$ paths. A vertex $\mu$ is a medico if $I_G(\mu,x)\cap I_G(\mu,y)\cap I_G(x,y)$ has exactly one element for every $x,y\in V(G)$. The graph is $k$-median if it has at least $k$ distinct medicos, and median if every vertex is a medico.
    
    The graph $K_{a,b}$ is complete bipartite with part sizes $a,b$. Here $K_{2,4}$-free means that there is no induced copy of $K_{2,4}$. The graph $Q_3^-$ is the induced graph obtained from the 3-cube by deleting the vertex $111$. A convex copy of $H$ is an induced subgraph $G[S]$ isomorphic to $H$, where $I_G(x,y)\subseteq S$ for every $x,y\in S$.
