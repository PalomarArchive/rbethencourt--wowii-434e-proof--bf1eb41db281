# Proof of Written on the Wall II, Conjecture 434e

**Author:** Ryan Bethencourt (`@rbethencourt`)
**Target:** Written on the Wall II (Graffiti.pc), Conjecture 434e — formalized as `WrittenOnTheWallII.GraphConjecture434e.conjecture434e` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/9c07ad104a66d835e6318480010d5c17f940adec/FormalConjectures/WrittenOnTheWallII/GraphConjecture434e.lean) (commit `9c07ad104a66d835e6318480010d5c17f940adec`).

## Theorem Statement

For every finite simple connected graph $G = (V, E)$ with $|V| > 3$,
$$i(G) \le \mathrm{SW}(G^c) - \operatorname{ecc}(C) + 2,$$
where:
- $i(G)$ is the independent domination number of $G$,
- $\mathrm{SW}(G^c)$ is the Szekeres–Wilf number (degeneracy) of the complement graph $G^c$,
- $C = G.\mathrm{center}$ is the center of $G$, and
- $\operatorname{ecc}(C) = \max_{v \in V} \operatorname{dist}_G(v, C)$ is the eccentricity of $C$ (which equals $0$ when $C = V$, e.g., on complete graphs such as $K_4$, matching the Lean `Finset.sup` convention).

## Proof Overview

We resolve all four regimes of $e := \operatorname{ecc}(C)$ completely in Lean 4 (zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **$e \le 1$ (`WOWII434e/Common.lean`):** Picking $v$ with $\deg_{G^c}(v) \le \mathrm{SW}(G^c)$ immediately gives $i(G) \le \mathrm{SW}(G^c) + 1 \le \mathrm{SW}(G^c) - e + 2$.
2. **$e = 2$ (`WOWII434e/Ecc2.lean`):** If $i(G) = \mathrm{SW}(G^c) + 1 = k + 1$ and $e \ge 2$, then every vertex and edge of $H = G^c$ lies in a $(k+1)$-clique, $\operatorname{rad}(G) = 2$, and every vertex $y \in U(u) = V \setminus N_H[u]$ of a witness $u$ at distance $\ge 2$ from $C$ is "bad" ($\exists z \in N_H(y), N_H[y] \cup N_H[z] = V$). Using a $k$-degeneracy ordering of $H$, we show the earliest vertex of $U(u) \cup N_H(U(u))$ follows $u$, forcing a partner $z$ to dominate all of $V \setminus U(u)$ and hence yield a strictly smaller bad non-neighborhood $U(z) \subsetneq U(u)$ — contradicting minimality of $|U(u)|$.
3. **$e = 3$ (`WOWII434e/Ecc3.lean`):** For $v$ with $|W_v| = |V \setminus N_G[v]| \le \mathrm{SW}(G^c)$, if $G[W_v]$ has no independent set with $\ge 2$ neighbors in $W_v$, then $G[W_v]$ has at most one edge $wx$. A shortest path $v - y - w - x$ of length $3$ then forces both $v, y \in C$ and $\operatorname{ecc}(C) \le 2$, contradiction.
4. **$e \ge 4$ (`WOWII434e/EccGe4.lean`, `WOWII434e/Footprint.lean`):** Take a geodesic $Q = (c = q_0, \dots, q_e = u_0)$ from $c \in C$ to a vertex $u_0$ at distance $e$ from $C$. Since $q_1 \notin C$, there is $y$ with $\operatorname{dist}(q_1, y) = r + 1$ and $\operatorname{dist}(c, y) = r \ge e$; take the prefix $R' = (c = r_0, \dots, r_e)$ of a $c$–$y$ geodesic. Triangle inequalities yield the **Golden Cross-Distance Inequality**:
   $$\operatorname{dist}_G(q_i, r_j) \ge \max(j - i + 2,\, i - j) \quad (1 \le i \le e,\; 0 \le j \le e).$$
   - For **$e \ge 8$**, three mod-3 safe independent sets partition $(Q[1..e] \cup R'[0..e]) \setminus N_G[v]$ and double-count $\sum_{t=0}^2 |N(A_t)| \ge 2(2e - 6) - 1 = 4e - 13 \ge 3(e - 1) - 2$, giving $|N(A_t)| \ge e - 1$.
   - For **$e \in \{4, 5, 6, 7\}$**, a pure kernel-`decide` certificate checks all 376 valid footprints $(N_G[v] \cap Q, N_G[v] \cap R')$; on the 21 footprints reaching only $e - 2$, $v$ hits some $q_i$ ($i \ge 2$), forcing $v \notin C$, a vertex $s$ at distance $\ge r + 1$ from $v$, and its $c$-geodesic predecessor $t$ outside $Q[1..e] \cup R'[0..e]$, boosting the neighborhood size to $(e - 2) + 1 = e - 1$.

## Verification

```bash
lake build
```
Verified with Lean `v4.35.0-rc2` (`lake build`) and `comparator.json` (Lean 4 kernel, `con-ron`, and `NanoDa`), using only standard axioms `[propext, Classical.choice, Quot.sound]`.

## License

Apache-2.0
