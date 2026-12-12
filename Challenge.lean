module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Order.Lattice.Nat

/-!
# Advertised Statement: Written on the Wall II, Conjecture 434e

For every finite simple connected graph $G$ on $n > 3$ vertices,
$$i(G) \le \mathrm{SW}(G^c) - \operatorname{ecc}(C) + 2,$$
where $i(G)$ is the independent domination number of $G$, $\mathrm{SW}(G^c)$ is the
Szekeres–Wilf number of the complement graph $G^c$ (the maximum minimum degree over
all nonempty induced subgraphs of $G^c$), $C = G.\mathrm{center}$ is the center of $G$,
and $\operatorname{ecc}(C)$ is the largest distance from a vertex outside $C$ to $C$.

*Source:* E. DeLaViña, *Written on the Wall II: Conjectures of Graffiti.pc* (Conjecture 434e),
and Google DeepMind `formal-conjectures` commit `9c07ad104a66d835e6318480010d5c17f940adec`
(`FormalConjectures.WrittenOnTheWallII.GraphConjecture434e`).
-/

@[expose] public section

namespace WOWII434e

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in `D`
or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An `n`-independent dominating set is an independent dominating set of cardinality `n`. -/
@[mk_iff]
structure IsNIndepDominatingSet (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : IsDominating G D
  card_eq : D.card = n

/-- The independent domination number `i(G)`: minimum size of an independent dominating set. -/
noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, IsNIndepDominatingSet G n D}

/-- The Szekeres–Wilf number of `G`: the largest minimum degree of a nonempty induced subgraph. -/
def szekeresWilfNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.powerset.sup fun S =>
    if h : S.Nonempty then S.inf' h fun v => (S.filter (G.Adj v)).card else 0

/-- Distance from a vertex to a finite set. -/
noncomputable def distToSet (G : SimpleGraph α) (v : α) (S : Set α) : ℕ :=
  open scoped Classical in
  if h : S.toFinset.Nonempty then
    (S.toFinset.image (fun s => G.dist v s)).min' (Finset.Nonempty.image h _)
  else 0

/-- Maximum distance from a vertex outside `S` to `S`. -/
noncomputable def ecc (G : SimpleGraph α) (S : Set α) : ℕ :=
  open scoped Classical in
  let s_comp := Finset.univ.filter (fun v => v ∉ S)
  if h : s_comp.Nonempty then
    (s_comp.image (fun v => distToSet G v S)).max' (Finset.Nonempty.image h _)
  else 0

theorem conjecture434e (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    (WOWII434e.indepDominationNumber G : ℤ) ≤
      WOWII434e.szekeresWilfNumber Gᶜ - WOWII434e.ecc G G.center + 2 := by
  sorry

end WOWII434e
