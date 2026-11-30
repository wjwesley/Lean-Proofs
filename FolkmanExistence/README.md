# Lean Proofs

This repository currently contains a complete, unconditional Lean 4 proof of the
Folkman existence theorem for `complement (P₂ ⊔ P₃)`.

[LeftToSolve submission: issue #138523](https://github.com/lefttosolve2/open-math-agents/issues/138523)

## Result

The complete proof is in `FolkmanComplement.lean`. It checks in Lean 4.24.0
with mathlib pinned to `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.

```lean
theorem FolkmanComplement.folkman_complement_P2_P3_exists :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      FolkmanComplement.ArrowsTriangle G 2 ∧
      (FolkmanComplement.p2UnionP3ᶜ).Free G
```

There are **no hypotheses** on this theorem. In particular, no girth Ramsey
statement or clean-partite existence principle is assumed. The construction
uses mathlib's already-proved Hales–Jewett theorem.

The source also proves existence of a least finite order:

```lean
theorem FolkmanComplement.folkman_number_exists :
    ∃ N : ℕ, FolkmanComplement.FolkmanOrder 2 N ∧
      ∀ m : ℕ, m < N → ¬FolkmanComplement.FolkmanOrder 2 m
```

This release replaces the earlier conditional deduction with an unconditional
proof. It specializes to two colors, the case needed for the stated result.
It does not compute a numerical value or an explicit vertex list for a witness.

## Meaning of the statement

Path subscripts count vertices. `p2UnionP3` has vertex type `Fin 5` and exactly
the three undirected edges `01`, `24`, `34`. Thus it is the disjoint union of
the path `0–1` and the path `2–4–3`.

Its literal graph complement has seven edges. Writing
`a=0, b=1, c=2, d=3, e=4`, they are:

```
ac, ad, bc, bd, cd, ae, be
```

Equivalently, the forbidden graph is a K₄ with the edge `ab` subdivided once.
`(p2UnionP3ᶜ).Free G` excludes **ordinary subgraph copies**: mathlib's
`SimpleGraph.Copy` is an injective graph homomorphism, so extra edges among
the five image vertices are allowed. This is stronger than merely excluding
an induced copy.

`ArrowsTriangle G 2` quantifies over all functions `G.edgeSet → Fin 2`.
The edges are actual unordered edges, and the conclusion supplies three
pairwise adjacent vertices whose three edge colors agree. Looplessness
forces the vertices to be distinct.

## Scope of the Reiher–Rödl formalization

The source follows the graph specialization of the constructions in
Christian Reiher and Vojtěch Rödl, *The girth Ramsey theorem*, §§3.1–3.4:

https://www.math.uni-hamburg.de/en/personen/reiher/artikel/girth-final.pdf

Only the following machinery is needed:

| Part of the construction | Source sections in the Lean file |
| --- | --- |
| Bipartite Hales–Jewett power and induced line copies | `TrianglePartite`, `HJBoundary` |
| Finite pictures, projections, and free amalgamation | `PartiteAmalgam`, `PartitePictures`, `PictureAmalgam` |
| Finite edge-by-edge color focusing | `PartiteIteration` |
| Restricted clean-partite construction | `PictureInvariants`, `CleanPartite` |
| Preservation of the two excluded patterns | `RestrictedGluing`, `AmalgamGeometry`, `FolkmanStep` |
| Explicit K₆ seed and the final conclusion | `RamseySeed`, `TriangleSeedPicture`, `FolkmanUnconditional` |

The graph intersection property proved here says that two distinct specified
copies intersect in a clique. It is precisely the consequence needed in the
obstruction proof. The source does not claim the full hypergraph clean-
intersection statement, or any general girth or forest-of-copies theorem.

An additional elementary invariant, proved in `PathClosure` and
`PictureInvariants`, says that each inner distinguished copy is closed under
two-edge paths with distinct endpoints. This is proved directly by the finite
construction; it is not a quoted or assumed Reiher–Rödl theorem.

## Proof architecture

### 1. Ordinary bipartite partite lemma

For a finite bipartite graph with relation `E : L → R → Prop`, form powers
whose left and right vertices are functions on a finite coordinate set.
Adjacency holds in every coordinate. Apply Hales–Jewett to words over the
finite edge alphabet. A monochromatic combinatorial line supplies an induced
copy of the original bipartite graph with all its edges one color.

`HJBoundary` applies this to the induced subgraph of a picture lying over
one vertical edge. Its result is an actual finite `BoundaryHost`, containing
actual induced embeddings and a proved Ramsey family.

### 2. Finite partite iteration

A picture records a finite graph, a homomorphic projection to a fixed
vertical graph, and distinguished induced copies commuting with that
projection. A horizontal host is amalgamated with copies of the old picture
along its boundary copies. Private vertices carry their piece index, so
distinct pieces share only horizontal vertices.

`finite_partite_construction` inducts over the finite vertical edge set.
At each step the horizontal Ramsey property makes that edge's constituent
monochromatic in a selected copy of the preceding picture. Composing these
selections gives a coloring that depends only on the vertical projection.
A monochromatic vertical copy then gives a monochromatic actual copy.

### 3. The restricted clean boundary lemma

Run the finite construction once with an ordinary Hales–Jewett host as the
vertical graph and ordinary Hales–Jewett hosts at every horizontal step.
The target is the entire induced boundary graph. All graphs in this inner
construction project into a graph lying over one edge, and hence are
triangle-free.

The induction preserves two properties of the specified target copies:

- intersections of distinct copies are cliques;
- every two-edge path with distinct endpoints in a copy has its middle
  vertex in the same copy.

For the second property, an escaping middle vertex forces both endpoints
onto the horizontal boundary of an old target copy. Its vertical projection
is injective and induced, so those endpoints are adjacent. Together with the
middle vertex they would make a triangle, which is impossible in the inner
picture.

This proves `cleanBoundaryHost_nonempty P e` for every finite picture `P`
and vertical edge `e`. No existence principle is left as a parameter.

### 4. Preservation of the forbidden patterns

The outer invariant is the conjunction of K₄-freeness and ordinary
complement-of-(P₂ ⊔ P₃)-freeness. The horizontal host is triangle-free,
private vertices have unique pieces, piece intersections are cliques, and
the boundary copies have the two-path closure just proved.

Every triangle lies in a single standard piece and has a private vertex.
This immediately preserves K₄-freeness.

For the five-vertex obstruction, consider its triangles `acd` and `bcd`.
If they belong to different pieces, `c,d` are horizontal and `a,b` are
private. The common neighbor `e` must belong to both pieces. Clique
intersections then force `ce` and `de`, producing a horizontal triangle.
Thus both triangles must lie in one piece.

If `e` is horizontal, private-vertex ownership or boundary path closure puts
it in that same piece, contradicting the old forbidden-pattern invariant.
If it is private in a different piece, both `a,b` are shared; clique
intersections force `ab`, completing a K₄ on `a,b,c,d`. This is also impossible.

### 5. The final outer construction

The vertical graph is K₆, with all injective triangle maps as its specified
copies. The elementary five-neighbor proof of K₆ → (K₃,K₃) is formalized in
`RamseySeed`; its tiny finite pigeonhole sublemma uses kernel `decide`.

The initial picture is a disjoint union of triangles, hence satisfies the
outer invariant. Apply finite partite iteration with the proved clean
boundary hosts. The final finite picture has a Ramsey family of triangles
and excludes the forbidden pattern. Relabel its finite vertex type by
`Fin n` to obtain the exact main theorem.

## Reproduce the checks

The archive contains all project source needed beyond mathlib:

- `FolkmanComplement.lean` — complete proof, with source-section markers;
- `CheckAxioms.lean` — final statement and dependency checks;
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` — pinned dependencies;
- `VERIFICATION.txt` — recorded compiler, build, and audit output;
- this `README.md`.

From the extracted project directory, with Lean's `elan` toolchain manager
and Git available:

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

The recorded checks include a build of the exact delivered single-source
file and a separate direct elaboration of that file. The final theorem and
the main construction lemmas report exactly:

```
[propext, Classical.choice, Quot.sound]
```

There is no `sorryAx`, added axiom, `admit`, `native_decide`, or external
certificate in the proof. Classical choice selects finite witnesses supplied
by proved existence theorems; it is not a substitute for the Ramsey argument.

The imported Hales–Jewett development at the pinned mathlib revision is:

https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Combinatorics/HalesJewett.lean
