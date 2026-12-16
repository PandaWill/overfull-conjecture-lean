# Explicit Overfull and 1-Factorization theorems in Lean 4

This repository contains a Lean 4 / Mathlib formalisation of **explicit** versions of two
asymptotic results on edge colouring:

* the **Overfull Conjecture** of Chetwynd and Hilton for graphs on `n ≥ 2^99` vertices with
  maximum degree `Δ > n/3`;
* the **1-Factorization Conjecture** for regular graphs on `2n ≥ 2^94` vertices.

Every step, including the probabilistic and counting arguments and all numerical constants, is
checked by Lean's kernel. The thresholds are astronomically large, so these results say nothing
about any graph that could ever be written down; see [Limitations](#limitations).

## The conjectures

Let `G` be a finite simple graph with maximum degree `Δ(G)`. By Vizing's theorem the chromatic
index `χ'(G)` (the least number of colours in a proper edge colouring) is `Δ(G)` or `Δ(G) + 1`;
`G` is *class 1* in the first case and *class 2* in the second.

A subgraph `H` is **overfull** if `|E(H)| > Δ(H) · ⌊|V(H)|/2⌋`. Each colour class is a matching,
so it has at most `⌊|V(H)|/2⌋` edges; hence a graph containing an overfull subgraph `H` with
`Δ(H) = Δ(G)` is class 2.

**Overfull Conjecture** (Chetwynd–Hilton, 1986). If `|V(G)| = n` and `Δ(G) > n/3`, then `G` is
class 2 if and only if `G` contains an overfull subgraph `H` with `Δ(H) = Δ(G)`.

The "if" direction is the observation above; the content is the "only if" direction, which is
what is formalised here.

**1-Factorization Conjecture.** Let `G` be a `k`-regular graph on `2n` vertices with
`k ≥ 2⌈n/2⌉ − 1` (that is, `k ≥ n` if `n` is odd and `k ≥ n − 1` if `n` is even). Then `G` has a
1-factorization: its edge set is the disjoint union of `k` perfect matchings (equivalently, `G`
is class 1).

## What is proved

With the definitions of [`Statements.lean`](Statements.lean) (`subMaxDegree S` is the maximum
degree of `S` as a graph on its own vertex set, `IsOverfull S` is
`|E(S)| > subMaxDegree S · ⌊|V(S)|/2⌋`, and `IsClassTwo G` says that the chromatic number of the
line graph is `Δ(G) + 1`):

**Theorem 1** (Overfull Conjecture, large graphs). Every class 2 graph on `n ≥ 2^99` vertices with
`Δ > n/3` contains an overfull subgraph with the same maximum degree.

```lean
theorem OverfullExplicit.SiteFormOF.site_forward_99 :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      2 ^ 99 ≤ Fintype.card V → (G.maxDegree : ℝ) > (Fintype.card V : ℝ) / 3 →
        IsClassTwo G → ∃ S : G.Subgraph, IsOverfull S ∧ subMaxDegree S = G.maxDegree
```

(the library theorem underneath is `OverfullExplicit.FinalE99.overfull_explicit_99`).

**Theorem 2** (1-Factorization Conjecture, large graphs). Every `k`-regular graph on `2n ≥ 2^94`
vertices with `k ≥ 2⌈n/2⌉ − 1` has a 1-factorization.

```lean
theorem OverfullExplicit.SiteForm1F.site_main_94 :
    ∀ n k : ℕ, ((Odd n ∧ n ≤ k) ∨ (Even n ∧ n - 1 ≤ k)) → 2 ^ 94 ≤ 2 * n →
      ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
        G.IsRegularOfDegree k → IsOneFactorable G
```

The library theorem underneath, `OverfullExplicit.Palette.AbsGlue.DN.one_factorization_94`,
states that such a graph has a proper edge colouring with `k` colours; `site_main_94` converts
the colour classes into perfect matchings.

[`Statements.lean`](Statements.lean) restates the definitions and all four theorems in one short
file, proves each by `exact` from the library, and prints the axioms each depends on. A reviewer
who wants to check *what* is proved only needs to read that file.

## Relation to the literature

Both theorems are explicit, machine-checked versions of the asymptotic theorem of
**Chen, Folz and Shan** (arXiv:2611.32763), which proves both conjectures for all sufficiently
large graphs without an explicit threshold. The comments in the sources refer to this paper
as "CFS". The formalisation follows its overall strategy, with the steps reworked so that every
constant is explicit and small enough (as an exponent) to be checked by Lean's kernel.

The proof uses the density results of **Cao and Chen** for edge-chromatic critical graphs
(Y. Cao and G. Chen, J. Combin. Theory Ser. B 145 (2020) 470–486 and 147 (2021) 299–338; see also
Y. Cao, PhD thesis, Georgia State University, 2020), in an explicit form with polynomial error
terms. These density results are proved in the library (directory `OverfullExplicit/CaoChen`);
they are not assumed.

## Proof architecture

The argument is by contradiction from a minimal counterexample, which is a `Δ`-critical graph
`G` with `Δ > n/3` and no overfull subgraph of maximum degree `Δ`. The main steps are:

1. **Density** (`OverfullExplicit/CaoChen`, `Vendor/Toolkit*.lean`). Using Kempe chains,
   multifans, Vizing's adjacency lemma, Kierstead paths and the fork lemma, a critical graph is
   shown to be nearly regular: its average degree is at least `(1 − 1/k)Δ` and at most a
   `13/(15k)` fraction of vertices have degree below `(1 − 1/(8k))Δ`, once `Δ ≥ 10240·k⁴`.
2. **Partition** (`OverfullExplicit/Partition`). The vertex set (more precisely, its bipartite
   double cover) is split into at most a few cells, each of which is a good expander (every
   shore of size `≥ Δ/4` has a cut of size `≥ τΔ²`), with explicit bounds on the number of
   discarded vertices and split edges. The dense case `n ≤ 2Δ + 2` needed for 1-factorization
   has its own partition lemma.
3. **Repair** (`OverfullExplicit/Leaves`). The few exceptional vertices are handled by a
   recolouring argument on at most four labels: compatible circuits in Eulerian
   port-multigraphs, Kőnig's theorem, balancing of label histograms, a switching lemma with an
   amplification step, and Hall's theorem to reattach the remaining links.
4. **Palette and absorption** (`OverfullExplicit/Palette`). Inside each cell, edges are coloured
   from prescribed palettes. This combines a random greedy triangle packing (analysed with
   Freedman/Bernstein martingale tail bounds), a reserve set aside by a preliminary random
   packing, a fractional transport on colour supports, a random-matching nibble for the
   leftover edges, and an absorber built from integral flows, random permutations and
   Hall-type link gadgets. The probabilistic arguments are formalised on finite probability
   spaces (finite trees of random choices, and uniform counting over permutations).
5. **Assembly** (`Assembly*.lean`, `Final*.lean`). The pieces are combined into a proper
   `Δ`-edge-colouring of `G`, contradicting criticality, with all numerical side conditions
   discharged by `norm_num`.

Vizing's theorem and the basic edge-colouring toolkit are vendored, with attribution, from
Apache-2.0 code by Juan Pablo Traverso Gianini (`OverfullExplicit/Vendor`; see [NOTICE](NOTICE)).

## Trust base

* The headline theorems depend only on the standard axioms `propext`, `Classical.choice` and
  `Quot.sound` (checked with `#print axioms` in `Statements.lean`).
* The sources contain no `sorry`, no `native_decide`, no `axiom` declarations and no
  `@[extern]` / `implemented_by` attributes. (One small finite check uses `decide +kernel`,
  which is evaluated by the kernel.)
* Beyond Lean's own kernel during `lake build`, the compiled library was re-checked, for the
  tree in this repository, by `leanchecker` and by `lean4lean` (every one of the 120 library
  modules), and the four headline theorems together with all their dependencies (including
  the parts of Mathlib they use, 41,426 declarations) by the independent Rust kernel `nanoda`.
  All checks passed; exact commands, results and timings are in
  [VERIFICATION.md](VERIFICATION.md).

The trusted statements are those in `Statements.lean` together with the Mathlib definitions they
use (`SimpleGraph`, `maxDegree`, `lineGraph`, `chromaticNumber`, `Subgraph`, `IsPerfectMatching`,
`IsRegularOfDegree`).

## Building

Requirements: [elan](https://github.com/leanprover/elan) (the Lean toolchain manager) and `git`.
The toolchain (`leanprover/lean4:v4.33.1`) is pinned in `lean-toolchain`, and Mathlib is pinned
to commit `0df444a360eaa60ab8c11dca51a86af692955474` in `lakefile.toml` / `lake-manifest.json`.

```sh
git clone https://github.com/PandaWill/overfull-conjecture
cd overfull-conjecture
lake exe cache get          # download prebuilt Mathlib
lake build                  # build the library
lake env lean Statements.lean   # check the statements and print their axioms
```

On a 4-core machine with 15 GB of RAM, `lake build` of the library (with a prebuilt Mathlib)
took about 9–10 minutes of wall-clock time, with a peak of about 8.5 GB of memory for a single
Lean process; `lake env lean Statements.lean` then takes a few seconds. Downloading the Mathlib
cache (several GB) comes on top of this. The library has about 120 modules
and 70,000 lines.

## Limitations

* The thresholds `2^99` and `2^94` are astronomically large. The results therefore do **not**
  settle either conjecture for any graph that could be constructed or stored, and they do not
  improve the state of knowledge for small graphs.
* The theorems are explicit, formally verified versions of results that were already known
  asymptotically (Chen–Folz–Shan); the contribution is the explicit threshold and the machine
  check, not a new qualitative theorem.
* Only the "only if" direction of the Overfull Conjecture is formalised (the converse is the
  elementary counting argument above).

## Acknowledgements

* Juan Pablo Traverso Gianini, whose Apache-2.0 Lean developments of Vizing's theorem and of
  critical-graph tools are vendored in `OverfullExplicit/Vendor`.
* The Mathlib community, for the library this work is built on.
* The mathematics follows Chen–Folz–Shan and Cao–Chen, cited above.

The proof was developed with AI assistance (Claude Code). Its correctness does not rest on that:
every statement and proof is checked by Lean's kernel, and the statements to be trusted are the
short ones in `Statements.lean`.

## Licence

Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
