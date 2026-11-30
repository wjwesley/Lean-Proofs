import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# An unconditional Folkman existence theorem for the complement of P₂ ⊔ P₃

Main theorem: `FolkmanComplement.folkman_complement_P2_P3_exists`.
It asserts the existence of a finite simple graph whose every two-colouring
of unordered edges has a monochromatic triangle and which contains no
ordinary copy of `complement (P₂ ⊔ P₃)`.

This self-contained project source specializes the graph partite machinery
of Reiher and Rödl, The girth Ramsey theorem, Sections 3.1–3.4. It proves
only the restricted clean-intersection consequence needed here, together
with an elementary two-edge-path closure invariant. The general girth
Ramsey theorem is neither assumed nor formalized. Hales–Jewett is imported
as a proved mathlib theorem.

The two construction levels are:
* inner: Hales–Jewett vertical host + ordinary Hales–Jewett partite steps;
* outer: K₆ triangle seed + the proved clean boundary hosts.

All finite graphs, embeddings, projections, colour focusing, and obstruction
preservation are constructed and proved below. See CheckAxioms.lean and
VERIFICATION.txt for the checked dependency audit.
-/

/-! ## Source section: FolkmanDefinitions -/
/-!
# Elementary definitions for the complement-of-(P₂ ⊔ P₃) Folkman result

This development concerns ordinary subgraphs: nonedges need not be preserved.
The final existence theorem is proved by a finite partite construction from
mathlib's Hales–Jewett theorem; it has no external Ramsey hypothesis.
-/

namespace FolkmanComplement

universe u

/-- `P₂ ⊔ P₃`, where path subscripts count vertices.
The edge of `P₂` is `0--1`; the path `P₃` is `2--4--3`. -/
def p2UnionP3 : SimpleGraph (Fin 5) where
  Adj x y :=
    (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
    (x = 2 ∧ y = 4) ∨ (x = 4 ∧ y = 2) ∨
    (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3)
  symm := by unfold Symmetric; decide
  loopless := by unfold Irreflexive; decide

instance : DecidableRel p2UnionP3.Adj := by
  intro x y
  change Decidable (
    (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
    (x = 2 ∧ y = 4) ∨ (x = 4 ∧ y = 2) ∨
    (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3))
  infer_instance

/-- The forbidden graph `H = complement (P₂ ⊔ P₃)`.
With `a=0,b=1,c=2,d=3,e=4`, its seven edges are
`ac, ad, bc, bd, cd, ae, be`: it is `K₄` with `ab` subdivided. -/
def forbidden : SimpleGraph (Fin 5) := p2UnionP3ᶜ

instance : DecidableRel forbidden.Adj := by
  unfold forbidden
  infer_instance

/-- This is literally the graph complement, not only an isomorphic graph. -/
theorem forbidden_eq_complement : forbidden = p2UnionP3ᶜ := rfl

/-- A finite check of the entire adjacency relation, including nonedges. -/
theorem forbidden_adj_iff (x y : Fin 5) :
    forbidden.Adj x y ↔ x ≠ y ∧
      ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
         (x = 2 ∧ y = 4) ∨ (x = 4 ∧ y = 2) ∨
         (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3)) := Iff.rfl

/-- The seven unordered edges needed by the obstruction proof. -/
theorem forbidden_edges :
    forbidden.Adj 0 2 ∧ forbidden.Adj 0 3 ∧
    forbidden.Adj 1 2 ∧ forbidden.Adj 1 3 ∧ forbidden.Adj 2 3 ∧
    forbidden.Adj 0 4 ∧ forbidden.Adj 1 4 := by decide

/-- An actual undirected edge as an element of `G.edgeSet`. -/
def edge {V : Type u} {G : SimpleGraph V} {a b : V} (h : G.Adj a b) :
    G.edgeSet := ⟨s(a, b), h⟩

/-- A monochromatic triangle for a coloring of the actual unordered edges.
Pairwise distinctness follows from the three adjacency proofs. -/
def HasMonochromaticTriangle {V : Type u} (G : SimpleGraph V) {r : ℕ}
    (color : G.edgeSet → Fin r) : Prop :=
  ∃ (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a),
    color (edge hab) = color (edge hbc) ∧
    color (edge hbc) = color (edge hca)

/-- Edge arrowing `G → (K₃)_r`. Nonedges receive no color. -/
def ArrowsTriangle {V : Type u} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ color : G.edgeSet → Fin r, HasMonochromaticTriangle G color

/-- A possible order for the generalized edge Folkman number. -/
def FolkmanOrder (r n : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), ArrowsTriangle G r ∧ forbidden.Free G

/-- Existence of a finite ordinary-`H`-free edge Ramsey graph. -/
def FolkmanExists (r : ℕ) : Prop := ∃ n : ℕ, FolkmanOrder r n

end FolkmanComplement


/-! ## Source section: TrianglePartite -/
/-!
# The two-colour graph case of the Hales--Jewett partite lemma

This is the graph (`k = 2`) case of the construction in Reiher--Rödl,
*The girth Ramsey theorem*, Section 3.1. In a graph partite construction,
the constituent above a single edge is bipartite, even when the ultimate
Ramsey target is a triangle.

The partite host is an explicit coordinatewise power. Its standard induced
copies arise from combinatorial lines over the alphabet of edges. The Ramsey
claim is proved using mathlib's proved Hales--Jewett theorem.

This module does not claim that later amalgamations preserve the local forest
condition. That is a separate part of the girth Ramsey construction.
-/

namespace FolkmanComplement.Partite

open Combinatorics

universe u v w

variable {L : Type u} {R : Type v} {I : Type w}

/-- The simple bipartite graph associated with a relation between its two parts. -/
def bipartiteGraph (E : L → R → Prop) : SimpleGraph (L ⊕ R) where
  Adj x y := match x, y with
    | .inl a, .inr b => E a b
    | .inr b, .inl a => E a b
    | _, _ => False
  symm := by
    intro x y
    cases x <;> cases y <;> exact id
  loopless := by
    intro x
    cases x <;> exact id

/-- The edge alphabet, with endpoints distinguished by their parts. -/
abbrev Edge (E : L → R → Prop) := {p : L × R // E p.1 p.2}

/-- The coordinatewise power relation used in the Hales--Jewett construction. -/
def powerRel (E : L → R → Prop) (I : Type w) (x : I → L) (y : I → R) : Prop :=
  ∀ i, E (x i) (y i)

/-- Regard a left/right edge as an actual unordered graph edge. -/
def graphEdge {E : L → R → Prop} (e : Edge E) : (bipartiteGraph E).edgeSet :=
  ⟨s(Sum.inl e.1.1, Sum.inr e.1.2), e.2⟩

theorem graphEdge_injective (E : L → R → Prop) :
    Function.Injective (@graphEdge L R E) := by
  intro e f h
  have heq := congrArg Subtype.val h
  change s(Sum.inl e.1.1, Sum.inr e.1.2) =
    s(Sum.inl f.1.1, Sum.inr f.1.2) at heq
  rcases Sym2.eq_iff.mp heq with h | h
  · exact Subtype.ext (Prod.ext (Sum.inl.inj h.1) (Sum.inr.inj h.2))
  · exact False.elim (Sum.inl_ne_inr h.1)

/-- Every undirected edge of this graph has a left/right representative. -/
theorem graphEdge_surjective (E : L → R → Prop) :
    Function.Surjective (@graphEdge L R E) := by
  rintro ⟨q, hq⟩
  induction q using Sym2.inductionOn with
  | hf x y =>
      cases x with
      | inl a =>
          cases y with
          | inl b => exact False.elim hq
          | inr b => exact ⟨⟨(a, b), hq⟩, rfl⟩
      | inr b =>
          cases y with
          | inl a =>
              refine ⟨⟨(a, b), hq⟩, ?_⟩
              apply Subtype.ext
              exact Sym2.eq_swap
          | inr a => exact False.elim hq

/-- The two ways of representing bipartite edges are equivalent. -/
noncomputable def graphEdgeEquiv (E : L → R → Prop) :
    Edge E ≃ (bipartiteGraph E).edgeSet :=
  Equiv.ofBijective graphEdge ⟨graphEdge_injective E, graphEdge_surjective E⟩

/-- The canonical edge of the power corresponding to a word of edges. -/
def wordEdge {E : L → R → Prop} (z : I → Edge E) : Edge (powerRel E I) :=
  ⟨(fun i => (z i).1.1, fun i => (z i).1.2), fun i => (z i).2⟩

/-- The canonical correspondence between edge words and edges of the power. -/
def edgeWordEquiv (E : L → R → Prop) (I : Type w) :
    (I → Edge E) ≃ Edge (powerRel E I) where
  toFun := wordEdge
  invFun e i := ⟨(e.1.1 i, e.1.2 i), e.2 i⟩
  left_inv z := by funext i; rfl
  right_inv e := by cases e; rfl

/-- Left vertex map for the standard copy associated with a combinatorial line. -/
def lineLeft {E : L → R → Prop} (l : Line (Edge E) I) (x : L) (i : I) : L :=
  match l.idxFun i with
  | none => x
  | some e => e.1.1

/-- Right vertex map for the same standard copy. -/
def lineRight {E : L → R → Prop} (l : Line (Edge E) I) (y : R) (i : I) : R :=
  match l.idxFun i with
  | none => y
  | some e => e.1.2

theorem lineLeft_injective {E : L → R → Prop} (l : Line (Edge E) I) :
    Function.Injective (lineLeft l) := by
  intro x y h
  obtain ⟨i, hi⟩ := l.proper
  have hxy := congrFun h i
  simpa [lineLeft, hi] using hxy

theorem lineRight_injective {E : L → R → Prop} (l : Line (Edge E) I) :
    Function.Injective (lineRight l) := by
  intro x y h
  obtain ⟨i, hi⟩ := l.proper
  have hxy := congrFun h i
  simpa [lineRight, hi] using hxy

/-- Nondegeneracy of a combinatorial line makes the copy induced. -/
theorem powerRel_line_iff {E : L → R → Prop} (l : Line (Edge E) I)
    (x : L) (y : R) :
    powerRel E I (lineLeft l x) (lineRight l y) ↔ E x y := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := l.proper
    simpa [lineLeft, lineRight, hi] using h i
  · intro h i
    cases hi : l.idxFun i with
    | none => simpa [lineLeft, lineRight, hi] using h
    | some e => simpa [lineLeft, lineRight, hi] using e.2

/-- A line defines an induced embedding preserving the two vertex parts. -/
def lineEmbedding (E : L → R → Prop) (l : Line (Edge E) I) :
    bipartiteGraph E ↪g bipartiteGraph (powerRel E I) where
  toFun := Sum.map (lineLeft l) (lineRight l)
  inj' := by
    intro x y h
    cases x with
    | inl x =>
        cases y with
        | inl y => exact congrArg Sum.inl (lineLeft_injective l (Sum.inl.inj h))
        | inr y => cases h
    | inr x =>
        cases y with
        | inl y => cases h
        | inr y => exact congrArg Sum.inr (lineRight_injective l (Sum.inr.inj h))
  map_rel_iff' := by
    intro x y
    cases x <;> cases y
    · exact Iff.rfl
    · exact powerRel_line_iff l _ _
    · exact powerRel_line_iff l _ _
    · exact Iff.rfl

@[simp] theorem lineEmbedding_inl (E : L → R → Prop) (l : Line (Edge E) I)
    (x : L) : lineEmbedding E l (.inl x) = .inl (lineLeft l x) := rfl

@[simp] theorem lineEmbedding_inr (E : L → R → Prop) (l : Line (Edge E) I)
    (y : R) : lineEmbedding E l (.inr y) = .inr (lineRight l y) := rfl

/-- The image edges of the standard copy are exactly the word edges on its line. -/
theorem lineEmbedding_edge (E : L → R → Prop) (l : Line (Edge E) I)
    (e : Edge E) :
    (lineEmbedding E l).toHom.mapEdgeSet (graphEdge e) =
      graphEdge (wordEdge (l e)) := by
  have hx : lineLeft l e.1.1 = fun i => (l e i).1.1 := by
    funext i
    cases hi : l.idxFun i <;> simp [lineLeft, Line.coe_apply, hi]
  have hy : lineRight l e.1.2 = fun i => (l e i).1.2 := by
    funext i
    cases hi : l.idxFun i <;> simp [lineRight, Line.coe_apply, hi]
  apply Subtype.ext
  change s(Sum.inl (lineLeft l e.1.1), Sum.inr (lineRight l e.1.2)) =
    s(Sum.inl (fun i => (l e i).1.1), Sum.inr (fun i => (l e i).1.2))
  rw [hx, hy]

/-- Strong inducedness, in the graph case of Reiher--Rödl Definition 3.1.
For each host edge, its intersection with the copy is covered by an edge of
the copy. This also controls isolated vertices in the copied graph. -/
def StronglyInduced {V W : Type*} {F : SimpleGraph V} {H : SimpleGraph W}
    (f : F ↪g H) : Prop :=
  ∀ e : H.edgeSet, ∃ d : F.edgeSet, ∀ v : V, f v ∈ e.val → v ∈ d.val

/-- The graph case of Reiher--Rödl Lemma 3.2: every standard copy produced
by the Hales--Jewett power construction is strongly induced. -/
theorem lineEmbedding_stronglyInduced (E : L → R → Prop)
    (l : Line (Edge E) I) : StronglyInduced (lineEmbedding E l) := by
  intro e
  obtain ⟨e', rfl⟩ := graphEdge_surjective (powerRel E I) e
  obtain ⟨i, hi⟩ := l.proper
  let d : Edge E := ⟨(e'.1.1 i, e'.1.2 i), e'.2 i⟩
  refine ⟨graphEdge d, ?_⟩
  intro v hv
  cases v with
  | inl a =>
      change Sum.inl (lineLeft l a) ∈
        s(Sum.inl e'.1.1, Sum.inr e'.1.2) at hv
      have hx : lineLeft l a = e'.1.1 := by simpa using hv
      have ha : a = e'.1.1 i := by
        have h := congrFun hx i
        simpa [lineLeft, hi] using h
      change Sum.inl a ∈ s(Sum.inl (e'.1.1 i), Sum.inr (e'.1.2 i))
      simp [ha]
  | inr b =>
      change Sum.inr (lineRight l b) ∈
        s(Sum.inl e'.1.1, Sum.inr e'.1.2) at hv
      have hy : lineRight l b = e'.1.2 := by simpa using hv
      have hb : b = e'.1.2 i := by
        have h := congrFun hy i
        simpa [lineRight, hi] using h
      change Sum.inr b ∈ s(Sum.inl (e'.1.1 i), Sum.inr (e'.1.2 i))
      simp [hb]

/-- The two-colour bipartite partite lemma, proved by the explicit power
construction and mathlib's Hales--Jewett theorem. The selected monochromatic
copy is induced and part-preserving, and is indexed by a combinatorial line.
This also covers edge-free input graphs. -/
theorem bipartite_partite_lemma [Finite L] [Finite R] (E : L → R → Prop) :
    ∃ (I : Type) (_ : Fintype I),
      ∀ color : (bipartiteGraph (powerRel E I)).edgeSet → Fin 2,
        ∃ (l : Line (Edge E) I) (c : Fin 2),
          ∀ e : (bipartiteGraph E).edgeSet,
            color ((lineEmbedding E l).toHom.mapEdgeSet e) = c := by
  obtain ⟨I, hI, hHJ⟩ := Line.exists_mono_in_high_dimension (Edge E) (Fin 2)
  refine ⟨I, hI, ?_⟩
  intro color
  obtain ⟨l, c, hl⟩ := hHJ (fun z => color (graphEdge (wordEdge z)))
  refine ⟨l, c, ?_⟩
  intro e
  obtain ⟨e', rfl⟩ := graphEdge_surjective E e
  rw [lineEmbedding_edge]
  exact hl e'

end FolkmanComplement.Partite


/-! ## Source section: PartiteAmalgam -/
/-!
# The graph amalgamation used in the partite construction

This is the concrete graph case of Reiher--Rödl Section 3.2. A graph `G`
has a distinguished induced boundary `G.induce S`. For each induced copy of
that boundary in a host `H`, attach a private copy of the vertices outside
the boundary. The host and every standard copy of `G` embed inducedly.

No Ramsey or local-girth property is assumed or asserted here: these lemmas
provide the verified amalgamation operation used by later constructions.
-/

namespace FolkmanComplement.Partite

universe u v w

variable {V : Type u} {W : Type v} {J : Type w}

/-- Host vertices and private vertices tagged by their standard copy. -/
abbrev AmalgamVertex (S : Set V) (W : Type v) (J : Type w) :=
  W ⊕ (J × {v : V // v ∉ S})

/-- The concrete free amalgamation graph. An edge between private vertices
requires the same copy index; an edge from the host to a private vertex must
come from the corresponding source copy. -/
def amalgamGraph (G : SimpleGraph V) (H : SimpleGraph W) (S : Set V)
    (emb : J → G.induce S ↪g H) : SimpleGraph (AmalgamVertex S W J) where
  Adj x y := match x, y with
    | .inl a, .inl b => H.Adj a b
    | .inl a, .inr (j, b) => ∃ t : S, emb j t = a ∧ G.Adj t.val b.val
    | .inr (j, b), .inl a => ∃ t : S, emb j t = a ∧ G.Adj t.val b.val
    | .inr (j, a), .inr (k, b) => j = k ∧ G.Adj a.val b.val
  symm := by
    intro x y h
    cases x with
    | inl x =>
        cases y with
        | inl y => exact h.symm
        | inr y => exact h
    | inr x =>
        cases y with
        | inl y => exact h
        | inr y => exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    intro x h
    cases x with
    | inl x => exact H.loopless x h
    | inr x => exact G.loopless x.2.val h.2

/-- The vertex map of a standard source copy in the amalgamation. -/
noncomputable def pieceMap (G : SimpleGraph V) (H : SimpleGraph W) (S : Set V)
    (emb : J → G.induce S ↪g H) (j : J) (x : V) : AmalgamVertex S W J := by
  classical
  exact if hx : x ∈ S then .inl (emb j ⟨x, hx⟩) else .inr (j, ⟨x, hx⟩)

theorem pieceMap_inside (G : SimpleGraph V) (H : SimpleGraph W) (S : Set V)
    (emb : J → G.induce S ↪g H) (j : J) (x : S) :
    pieceMap G H S emb j x.val = .inl (emb j x) := by
  simp [pieceMap, x.property]

theorem pieceMap_outside (G : SimpleGraph V) (H : SimpleGraph W) (S : Set V)
    (emb : J → G.induce S ↪g H) (j : J) (x : {v : V // v ∉ S}) :
    pieceMap G H S emb j x.val = .inr (j, x) := by
  simp [pieceMap, x.property]

theorem pieceMap_injective (G : SimpleGraph V) (H : SimpleGraph W) (S : Set V)
    (emb : J → G.induce S ↪g H) (j : J) :
    Function.Injective (pieceMap G H S emb j) := by
  classical
  intro x y h
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · have he : emb j ⟨x, hx⟩ = emb j ⟨y, hy⟩ := by
      simpa [pieceMap, hx, hy] using h
    exact congrArg Subtype.val ((emb j).injective he)
  · simp [pieceMap, hx, hy] at h
  · simp [pieceMap, hx, hy] at h
  · simpa [pieceMap, hx, hy] using h

/-- The adjacency of each standard copy is exactly the source adjacency. -/
theorem pieceMap_adj_iff (G : SimpleGraph V) (H : SimpleGraph W) (S : Set V)
    (emb : J → G.induce S ↪g H) (j : J) (x y : V) :
    (amalgamGraph G H S emb).Adj
      (pieceMap G H S emb j x) (pieceMap G H S emb j y) ↔ G.Adj x y := by
  classical
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · simp only [pieceMap, dif_pos hx, dif_pos hy, amalgamGraph]
    exact (emb j).map_adj_iff (v := ⟨x, hx⟩) (w := ⟨y, hy⟩)
  · simp only [pieceMap, dif_pos hx, dif_neg hy, amalgamGraph]
    constructor
    · rintro ⟨t, ht, hty⟩
      have heq := (emb j).injective ht
      cases heq
      exact hty
    · intro hxy
      exact ⟨⟨x, hx⟩, rfl, hxy⟩
  · simp only [pieceMap, dif_neg hx, dif_pos hy, amalgamGraph]
    constructor
    · rintro ⟨t, ht, htx⟩
      have heq := (emb j).injective ht
      cases heq
      exact htx.symm
    · intro hxy
      exact ⟨⟨y, hy⟩, rfl, hxy.symm⟩
  · simp [pieceMap, hx, hy, amalgamGraph]

/-- Every standard copy of the source is an induced subgraph of the amalgam. -/
noncomputable def pieceEmbedding (G : SimpleGraph V) (H : SimpleGraph W) (S : Set V)
    (emb : J → G.induce S ↪g H) (j : J) : G ↪g amalgamGraph G H S emb where
  toFun := pieceMap G H S emb j
  inj' := pieceMap_injective G H S emb j
  map_rel_iff' := pieceMap_adj_iff G H S emb j _ _

/-- The host remains an induced subgraph of the amalgam. -/
def hostEmbedding (G : SimpleGraph V) (H : SimpleGraph W) (S : Set V)
    (emb : J → G.induce S ↪g H) : H ↪g amalgamGraph G H S emb where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

/-- Boundary identifications commute with the standard-copy and host maps. -/
theorem pieceEmbedding_on_boundary (G : SimpleGraph V) (H : SimpleGraph W) (S : Set V)
    (emb : J → G.induce S ↪g H) (j : J) (x : S) :
    pieceEmbedding G H S emb j x.val = hostEmbedding G H S emb (emb j x) :=
  pieceMap_inside G H S emb j x

/-- Distinct standard copies only intersect along their boundaries. -/
theorem piece_intersection_boundary (G : SimpleGraph V) (H : SimpleGraph W) (S : Set V)
    (emb : J → G.induce S ↪g H) {j k : J} (hjk : j ≠ k) {x y : V}
    (h : pieceMap G H S emb j x = pieceMap G H S emb k y) : x ∈ S ∧ y ∈ S := by
  classical
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · exact ⟨hx, hy⟩
  · simp [pieceMap, hx, hy] at h
  · simp [pieceMap, hx, hy] at h
  · have hpair : j = k ∧ x = y := by simpa [pieceMap, hx, hy] using h
    exact False.elim (hjk hpair.1)

/-- Every amalgam edge is either a host edge or an edge of a standard copy. -/
theorem adj_host_or_piece (G : SimpleGraph V) (H : SimpleGraph W) (S : Set V)
    (emb : J → G.induce S ↪g H) {x y : AmalgamVertex S W J}
    (h : (amalgamGraph G H S emb).Adj x y) :
    (∃ a b : W, H.Adj a b ∧ x = .inl a ∧ y = .inl b) ∨
      ∃ (j : J) (a b : V), G.Adj a b ∧
        x = pieceMap G H S emb j a ∧ y = pieceMap G H S emb j b := by
  cases x with
  | inl a =>
      cases y with
      | inl b => exact Or.inl ⟨a, b, h, rfl, rfl⟩
      | inr z =>
          rcases z with ⟨j, b⟩
          rcases h with ⟨t, ht, htb⟩
          refine Or.inr ⟨j, t.val, b.val, htb, ?_, ?_⟩
          · rw [pieceMap_inside, ht]
          · exact (pieceMap_outside G H S emb j b).symm
  | inr z =>
      rcases z with ⟨j, a⟩
      cases y with
      | inl b =>
          rcases h with ⟨t, ht, hta⟩
          refine Or.inr ⟨j, a.val, t.val, hta.symm, ?_, ?_⟩
          · exact (pieceMap_outside G H S emb j a).symm
          · rw [pieceMap_inside, ht]
      | inr z =>
          rcases z with ⟨k, b⟩
          rcases h with ⟨hjk, hab⟩
          subst k
          exact Or.inr ⟨j, a.val, b.val, hab,
            (pieceMap_outside G H S emb j a).symm,
            (pieceMap_outside G H S emb j b).symm⟩

/-- The boundary square commutes on actual unordered edge sets. This is the
identity used to pull a monochromatic boundary back to a standard source copy. -/
theorem boundary_edge_commute (G : SimpleGraph V) (H : SimpleGraph W) (S : Set V)
    (emb : J → G.induce S ↪g H) (j : J) (e : (G.induce S).edgeSet) :
    (pieceEmbedding G H S emb j).toHom.mapEdgeSet
        ((SimpleGraph.Embedding.induce S).toHom.mapEdgeSet e) =
      (hostEmbedding G H S emb).toHom.mapEdgeSet ((emb j).toHom.mapEdgeSet e) := by
  apply Subtype.ext
  change Sym2.map (fun x : V => pieceMap G H S emb j x)
      (Sym2.map (fun x : S => x.val) e.val) =
    Sym2.map (fun x : W => Sum.inl x)
      (Sym2.map (fun x : S => emb j x) e.val)
  rw [Sym2.map_map, Sym2.map_map]
  apply congrArg (fun f : S → AmalgamVertex S W J => Sym2.map f e.val)
  funext x
  exact pieceMap_inside G H S emb j x

/-- A monochromatic selected boundary in the host remains monochromatic when
the same coloring is pulled back along its standard source copy. -/
theorem boundary_mono_pullback (G : SimpleGraph V) (H : SimpleGraph W) (S : Set V)
    (emb : J → G.induce S ↪g H)
    (color : (amalgamGraph G H S emb).edgeSet → Fin 2) (j : J) (c : Fin 2)
    (hmono : ∀ e : (G.induce S).edgeSet,
      color ((hostEmbedding G H S emb).toHom.mapEdgeSet
        ((emb j).toHom.mapEdgeSet e)) = c) :
    ∀ e : (G.induce S).edgeSet,
      color ((pieceEmbedding G H S emb j).toHom.mapEdgeSet
        ((SimpleGraph.Embedding.induce S).toHom.mapEdgeSet e)) = c := by
  intro e
  rw [boundary_edge_commute]
  exact hmono e

end FolkmanComplement.Partite


/-! ## Source section: RestrictedGluing -/
/-!
# Restricted amalgamation invariants for the five-vertex Folkman obstruction

Only the properties needed to exclude `K₄` and `complement (P₂ ⊔ P₃)` are
recorded here. There is no general graph-minor or girth formalism.
-/

namespace FolkmanComplement

universe u v

/-- Absence of a `K₄` whose vertices all lie in a specified set. -/
def K4FreeOn {V : Type u} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ a b c d : V, a ∈ S → b ∈ S → c ∈ S → d ∈ S →
    G.Adj a b → G.Adj a c → G.Adj a d →
    G.Adj b c → G.Adj b d → G.Adj c d → False

/-- Absence of the ordinary five-vertex forbidden pattern in a specified set.
Extra host edges are allowed. The other seven distinctness requirements
follow from the seven specified edges. -/
def ForbiddenFreeOn {V : Type u} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ a b c d e : V,
    a ∈ S → b ∈ S → c ∈ S → d ∈ S → e ∈ S →
    a ≠ b → c ≠ e → d ≠ e →
    G.Adj a c → G.Adj a d → G.Adj b c → G.Adj b d →
    G.Adj c d → G.Adj a e → G.Adj b e → False

/-- The exact local geometry needed by the restricted amalgamation argument.
`B` is a triangle-free base. Every vertex outside it belongs to at most one
piece, and any incident edge is contained in that piece. Distinct pieces have
clique intersections. The final field controls the only horizontal two-edge
path that the forbidden graph can contribute. -/
structure AmalgamGeometry {V : Type u} {I : Type v}
    (G : SimpleGraph V) (B : Set V) (piece : I → Set V) : Prop where
  edge_piece : ∀ {x y : V}, x ∉ B → G.Adj x y →
    ∃ i : I, x ∈ piece i ∧ y ∈ piece i
  unique_private : ∀ {x : V} {i j : I},
    x ∉ B → x ∈ piece i → x ∈ piece j → i = j
  base_triangle_free : ∀ {a b c : V},
    a ∈ B → b ∈ B → c ∈ B →
    G.Adj a b → G.Adj b c → G.Adj c a → False
  clean_intersection : ∀ {i j : I} {x y : V},
    i ≠ j → x ≠ y → x ∈ piece i → x ∈ piece j →
    y ∈ piece i → y ∈ piece j → G.Adj x y
  horizontal_path : ∀ {i : I} {a b e : V},
    a ≠ b → a ∈ piece i → b ∈ piece i →
    a ∈ B → b ∈ B → e ∈ B →
    G.Adj a e → G.Adj b e → e ∈ piece i

namespace AmalgamGeometry

variable {V : Type u} {I : Type v} {G : SimpleGraph V}
  {B : Set V} {piece : I → Set V}

/-- Every neighbor of a private vertex belongs to its unique piece. -/
theorem neighbor_mem (geom : AmalgamGeometry G B piece)
    {x y : V} {i : I} (hx : x ∉ B) (hxi : x ∈ piece i)
    (hxy : G.Adj x y) : y ∈ piece i := by
  obtain ⟨j, hxj, hyj⟩ := geom.edge_piece hx hxy
  have hij : i = j := geom.unique_private hx hxi hxj
  simpa [hij] using hyj

/-- Any vertex shared by distinct pieces belongs to the base. -/
theorem shared_mem_base (geom : AmalgamGeometry G B piece)
    {x : V} {i j : I} (hij : i ≠ j)
    (hxi : x ∈ piece i) (hxj : x ∈ piece j) : x ∈ B := by
  by_contra hx
  exact hij (geom.unique_private hx hxi hxj)

/-- Every graph triangle is contained in one piece and has a private vertex. -/
theorem triangle_piece (geom : AmalgamGeometry G B piece)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hca : G.Adj c a) :
    ∃ i : I, a ∈ piece i ∧ b ∈ piece i ∧ c ∈ piece i ∧
      (a ∉ B ∨ b ∉ B ∨ c ∉ B) := by
  classical
  by_cases ha : a ∈ B
  · by_cases hb : b ∈ B
    · have hc : c ∉ B := fun hc => geom.base_triangle_free ha hb hc hab hbc hca
      obtain ⟨i, hci, hai⟩ := geom.edge_piece hc hca
      exact ⟨i, hai, geom.neighbor_mem hc hci hbc.symm, hci,
        Or.inr (Or.inr hc)⟩
    · obtain ⟨i, hbi, hci⟩ := geom.edge_piece hb hbc
      exact ⟨i, geom.neighbor_mem hb hbi hab.symm, hbi, hci,
        Or.inr (Or.inl hb)⟩
  · obtain ⟨i, hai, hbi⟩ := geom.edge_piece ha hab
    exact ⟨i, hai, hbi, geom.neighbor_mem ha hai hca.symm, Or.inl ha⟩

/-- Piecewise `K₄`-freeness is preserved by the restricted amalgamation. -/
theorem k4_free (geom : AmalgamGeometry G B piece)
    (hpieces : ∀ i : I, K4FreeOn G (piece i)) :
    K4FreeOn G Set.univ := by
  intro a b c d _ _ _ _ hab hac had hbc hbd hcd
  obtain ⟨i, hai, hbi, hci, hprivate⟩ := geom.triangle_piece hab hbc hac.symm
  have hdi : d ∈ piece i := by
    rcases hprivate with ha | hb | hc
    · exact geom.neighbor_mem ha hai had
    · exact geom.neighbor_mem hb hbi hbd
    · exact geom.neighbor_mem hc hci hcd
  exact hpieces i a b c d hai hbi hci hdi hab hac had hbc hbd hcd

/-- The five-vertex forbidden pattern is also preserved. The proof uses only
the two triangles of that pattern, its remaining two-edge path, and `K₄`-freeness. -/
theorem forbidden_free_on (geom : AmalgamGeometry G B piece)
    (hK4 : ∀ i : I, K4FreeOn G (piece i))
    (hH : ∀ i : I, ForbiddenFreeOn G (piece i)) :
    ForbiddenFreeOn G Set.univ := by
  intro a b c d e _ _ _ _ _ hab hce hde hac had hbc hbd hcd hae hbe
  obtain ⟨i, hai, hci, hdi, _hprivatei⟩ := geom.triangle_piece hac hcd had.symm
  obtain ⟨j, hbj, hcj, hdj, _hprivatej⟩ := geom.triangle_piece hbc hcd hbd.symm
  have hij : i = j := by
    by_contra hne
    have hcB : c ∈ B := geom.shared_mem_base hne hci hcj
    have hdB : d ∈ B := geom.shared_mem_base hne hdi hdj
    have haB : a ∉ B :=
      fun ha => geom.base_triangle_free ha hcB hdB hac hcd had.symm
    have hbB : b ∉ B :=
      fun hb => geom.base_triangle_free hb hcB hdB hbc hcd hbd.symm
    have hei : e ∈ piece i := geom.neighbor_mem haB hai hae
    have hej : e ∈ piece j := geom.neighbor_mem hbB hbj hbe
    have heB : e ∈ B := geom.shared_mem_base hne hei hej
    have hce' : G.Adj c e := geom.clean_intersection hne hce hci hcj hei hej
    have hde' : G.Adj d e := geom.clean_intersection hne hde hdi hdj hei hej
    exact geom.base_triangle_free hcB hdB heB hcd hde' hce'.symm
  subst j
  classical
  by_cases heB : e ∈ B
  · have hei : e ∈ piece i := by
      by_cases haB : a ∈ B
      · by_cases hbB : b ∈ B
        · exact geom.horizontal_path hab hai hbj haB hbB heB hae hbe
        · exact geom.neighbor_mem hbB hbj hbe
      · exact geom.neighbor_mem haB hai hae
    exact hH i a b c d e hai hbj hci hdi hei hab hce hde
      hac had hbc hbd hcd hae hbe
  · obtain ⟨k, hek, hak⟩ := geom.edge_piece heB hae.symm
    have hbk : b ∈ piece k := geom.neighbor_mem heB hek hbe.symm
    by_cases hki : k = i
    · subst k
      exact hH i a b c d e hai hbj hci hdi hek hab hce hde
        hac had hbc hbd hcd hae hbe
    · have hab' : G.Adj a b := geom.clean_intersection hki hab hak hai hbk hbj
      exact geom.k4_free hK4 a b c d (Set.mem_univ _) (Set.mem_univ _)
        (Set.mem_univ _) (Set.mem_univ _) hab' hac had hbc hbd hcd

/-- The tuple invariant implies ordinary subgraph freeness for the exact
five-vertex graph used in the main Folkman development. -/
theorem forbidden_free (geom : AmalgamGeometry G B piece)
    (hK4 : ∀ i : I, K4FreeOn G (piece i))
    (hH : ∀ i : I, ForbiddenFreeOn G (piece i)) :
    forbidden.Free G := by
  rintro ⟨f⟩
  obtain ⟨h02, h03, h12, h13, h23, h04, h14⟩ := forbidden_edges
  exact geom.forbidden_free_on hK4 hH (f 0) (f 1) (f 2) (f 3) (f 4)
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
    (Set.mem_univ _) (Set.mem_univ _)
    (fun heq => (by decide : (0 : Fin 5) ≠ 1) (f.injective heq))
    (fun heq => (by decide : (2 : Fin 5) ≠ 4) (f.injective heq))
    (fun heq => (by decide : (3 : Fin 5) ≠ 4) (f.injective heq))
    (f.toHom.map_adj h02) (f.toHom.map_adj h03)
    (f.toHom.map_adj h12) (f.toHom.map_adj h13)
    (f.toHom.map_adj h23) (f.toHom.map_adj h04) (f.toHom.map_adj h14)

end AmalgamGeometry
end FolkmanComplement


/-! ## Source section: PathClosure -/
/-!
# The local two-edge-path invariant for a bipartite partite construction

This module proves the closure invariant directly. No Girth, train, or Ramsey
existence hypothesis is used. The hypotheses describe one amalgamation step:
outside the horizontal base, vertices belong to unique standard pieces.

The separate projection lemma obtains the required boundary clique from an
induced vertical target copy and an injective projection on its vertices.
-/

namespace FolkmanComplement

universe u v w

/-- A set contains no graph triangle. -/
def TriangleFreeOn {V : Type u} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ a b c : V, a ∈ S → b ∈ S → c ∈ S →
    G.Adj a b → G.Adj b c → G.Adj c a → False

/-- Every two-edge path with distinct endpoints in `T` and middle vertex in
`A` has its middle vertex in `T`. All edges are ambient graph edges. -/
def TwoPathClosedOn {V : Type u} (G : SimpleGraph V)
    (T A : Set V) : Prop :=
  ∀ a b z : V, a ∈ T → b ∈ T → a ≠ b → z ∈ A →
    G.Adj a z → G.Adj b z → z ∈ T

/-- Closure under ambient two-edge paths with distinct endpoints. -/
def TwoPathClosed {V : Type u} (G : SimpleGraph V) (T : Set V) : Prop :=
  TwoPathClosedOn G T Set.univ

/-- The ownership properties of a free amalgamation over a base.
This is only geometric data; it asserts no Ramsey or path-closure conclusion. -/
structure AmalgamOwnership {V : Type u} {I : Type v}
    (G : SimpleGraph V) (B : Set V) (piece : I → Set V) : Prop where
  edge_piece : ∀ {x y : V}, x ∉ B → G.Adj x y →
    ∃ i : I, x ∈ piece i ∧ y ∈ piece i
  unique_private : ∀ {x : V} {i j : I},
    x ∉ B → x ∈ piece i → x ∈ piece j → i = j

namespace AmalgamOwnership

variable {V : Type u} {I : Type v} {G : SimpleGraph V}
  {B : Set V} {piece : I → Set V}

/-- An edge incident with a private vertex cannot leave its piece. -/
theorem neighbor_mem (own : AmalgamOwnership G B piece)
    {i : I} {x y : V} (hx : x ∉ B) (hxi : x ∈ piece i)
    (hxy : G.Adj x y) : y ∈ piece i := by
  obtain ⟨j, hxj, hyj⟩ := own.edge_piece hx hxy
  have hij : i = j := own.unique_private hx hxi hxj
  simpa [hij] using hyj

/-- Vertices shared by distinct standard pieces are horizontal. -/
theorem shared_mem_base (own : AmalgamOwnership G B piece)
    {i j : I} {x : V} (hij : i ≠ j)
    (hxi : x ∈ piece i) (hxj : x ∈ piece j) : x ∈ B := by
  by_contra hx
  exact hij (own.unique_private hx hxi hxj)

/-- Clean intersections are preserved whenever distinct old target copies in
one piece already have clean intersections, and the intersection of any
target copy with the horizontal base is a clique. This is the graph-only
local cleaning argument needed by the clean partite construction. -/
theorem cleanIntersections {J : Type w}
    (own : AmalgamOwnership G B piece)
    (target : J → Set V) (owner : J → I)
    (hsub : ∀ j, target j ⊆ piece (owner j))
    (hboundary : ∀ j, ∀ {a b : V},
      a ∈ target j → b ∈ target j → a ∈ B → b ∈ B →
      a ≠ b → G.Adj a b)
    (hlocal : ∀ {j k : J} {a b : V}, owner j = owner k → j ≠ k →
      a ∈ target j → a ∈ target k → b ∈ target j → b ∈ target k →
      a ≠ b → G.Adj a b) :
    ∀ {j k : J} {a b : V}, j ≠ k →
      a ∈ target j → a ∈ target k → b ∈ target j → b ∈ target k →
      a ≠ b → G.Adj a b := by
  intro j k a b hjk haj hak hbj hbk hab
  classical
  by_cases howners : owner j = owner k
  · exact hlocal howners hjk haj hak hbj hbk hab
  · exact hboundary j haj hbj
      (own.shared_mem_base howners (hsub j haj) (hsub k hak))
      (own.shared_mem_base howners (hsub j hbj) (hsub k hbk)) hab

/-- A triangle is either horizontal or contained in a single standard piece.
Consequently triangle-freeness is preserved by the amalgamation. -/
theorem triangleFree (own : AmalgamOwnership G B piece)
    (hbase : TriangleFreeOn G B)
    (hpieces : ∀ i : I, TriangleFreeOn G (piece i)) :
    TriangleFreeOn G Set.univ := by
  intro a b c _ _ _ hab hbc hca
  classical
  by_cases ha : a ∈ B
  · by_cases hb : b ∈ B
    · by_cases hc : c ∈ B
      · exact hbase a b c ha hb hc hab hbc hca
      · obtain ⟨i, hci, hai⟩ := own.edge_piece hc hca
        have hbi := own.neighbor_mem hc hci hbc.symm
        exact hpieces i a b c hai hbi hci hab hbc hca
    · obtain ⟨i, hbi, hci⟩ := own.edge_piece hb hbc
      have hai := own.neighbor_mem hb hbi hab.symm
      exact hpieces i a b c hai hbi hci hab hbc hca
  · obtain ⟨i, hai, hbi⟩ := own.edge_piece ha hab
    have hci := own.neighbor_mem ha hai hca.symm
    exact hpieces i a b c hai hbi hci hab hbc hca

/-- The two-edge-path closure invariant needed in the clean bipartite partite
lemma. If a middle vertex is outside the piece containing `T`, both endpoints
must lie on the horizontal boundary. They are adjacent by the boundary-clique
hypothesis, so together with the middle vertex they would form a triangle. -/
theorem twoPathClosed (own : AmalgamOwnership G B piece)
    (htriangle : TriangleFreeOn G Set.univ)
    {i : I} {T : Set V}
    (hsub : T ⊆ piece i)
    (hboundary : ∀ {a b : V}, a ∈ T → b ∈ T →
      a ∈ B → b ∈ B → a ≠ b → G.Adj a b)
    (hlocal : TwoPathClosedOn G T (piece i)) :
    TwoPathClosed G T := by
  intro a b z ha hb hab _ haz hbz
  classical
  by_cases hz : z ∈ piece i
  · exact hlocal a b z ha hb hab hz haz hbz
  · have haB : a ∈ B := by
      by_contra hnot
      exact hz (own.neighbor_mem hnot (hsub ha) haz)
    have hbB : b ∈ B := by
      by_contra hnot
      exact hz (own.neighbor_mem hnot (hsub hb) hbz)
    exact False.elim (htriangle a b z (Set.mem_univ _)
      (Set.mem_univ _) (Set.mem_univ _)
      (hboundary ha hb haB hbB hab) hbz haz.symm)

end AmalgamOwnership

/-- Two distinct vertices in the intersection of a vertical target copy and
the current horizontal constituent form an edge. The hypothesis `hreflect`
is exactly adjacency reflection by the induced vertical target copy; no
reflection of adjacency is required outside `T`. -/
theorem boundary_clique_of_projection
    {V : Type u} {W : Type w} {G : SimpleGraph V} {K : SimpleGraph W}
    (music : V → W) {B T : Set V} {x y : W}
    (hxy : K.Adj x y)
    (hbase : ∀ a ∈ B, music a = x ∨ music a = y)
    (hinj : Set.InjOn music T)
    (hreflect : ∀ {a b : V}, a ∈ T → b ∈ T →
      K.Adj (music a) (music b) → G.Adj a b) :
    ∀ {a b : V}, a ∈ T → b ∈ T →
      a ∈ B → b ∈ B → a ≠ b → G.Adj a b := by
  intro a b haT hbT haB hbB hab
  rcases hbase a haB with ha | ha <;> rcases hbase b hbB with hb | hb
  · exact False.elim (hab (hinj haT hbT (ha.trans hb.symm)))
  · exact hreflect haT hbT (by simpa [ha, hb] using hxy)
  · exact hreflect haT hbT (by simpa [ha, hb] using hxy.symm)
  · exact False.elim (hab (hinj haT hbT (ha.trans hb.symm)))

/-- The complete local preservation theorem, with its boundary-clique fact
derived from the partite projection instead of assumed separately. -/
theorem twoPathClosed_of_partite_projection
    {V : Type u} {I : Type v} {W : Type w}
    {G : SimpleGraph V} {K : SimpleGraph W}
    {B : Set V} {piece : I → Set V}
    (own : AmalgamOwnership G B piece)
    (htriangle : TriangleFreeOn G Set.univ)
    (music : V → W) {i : I} {T : Set V} {x y : W}
    (hxy : K.Adj x y)
    (hbase : ∀ a ∈ B, music a = x ∨ music a = y)
    (hinj : Set.InjOn music T)
    (hreflect : ∀ {a b : V}, a ∈ T → b ∈ T →
      K.Adj (music a) (music b) → G.Adj a b)
    (hsub : T ⊆ piece i)
    (hlocal : TwoPathClosedOn G T (piece i)) :
    TwoPathClosed G T :=
  own.twoPathClosed htriangle hsub
    (boundary_clique_of_projection music hxy hbase hinj hreflect) hlocal

end FolkmanComplement


/-! ## Source section: AmalgamGeometry -/
/-!
# Geometric invariants of the concrete partite amalgamation

The hypotheses in the restricted forbidden-pattern preservation theorem are
derived here for the actual graph constructor. The only additional input is
the asserted geometry of the horizontal host's specified boundary copies.
-/

namespace FolkmanComplement.Partite

universe u v w

variable {V : Type u} {W : Type v} {J : Type w}

/-- The host vertices of the concrete amalgam. -/
abbrev amalgamBase (G : SimpleGraph V) (H : SimpleGraph W) (S : Set V)
    (emb : J → G.induce S ↪g H) : Set (AmalgamVertex S W J) :=
  Set.range (hostEmbedding G H S emb)

/-- The vertices of one standard source copy. -/
abbrev amalgamPiece (G : SimpleGraph V) (H : SimpleGraph W) (S : Set V)
    (emb : J → G.induce S ↪g H) (j : J) : Set (AmalgamVertex S W J) :=
  Set.range (pieceEmbedding G H S emb j)

/-- A host vertex lies in a standard copy exactly when it is in that copy's
specified boundary image. -/
theorem host_mem_piece_iff (G : SimpleGraph V) (H : SimpleGraph W) (S : Set V)
    (emb : J → G.induce S ↪g H) (j : J) (w : W) :
    Sum.inl w ∈ amalgamPiece G H S emb j ↔ w ∈ Set.range (emb j) := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    change pieceMap G H S emb j a = Sum.inl w at ha
    by_cases haS : a ∈ S
    · refine ⟨⟨a, haS⟩, ?_⟩
      simpa [pieceMap, haS] using ha
    · simp [pieceMap, haS] at ha
  · rintro ⟨a, ha⟩
    refine ⟨a.val, ?_⟩
    change pieceMap G H S emb j a.val = Sum.inl w
    rw [pieceMap_inside, ha]

/-- The actual amalgamation satisfies private-vertex ownership without any
Ramsey, girth, or intersection assumption. -/
theorem amalgam_ownership (G : SimpleGraph V) (H : SimpleGraph W) (S : Set V)
    (emb : J → G.induce S ↪g H) :
    AmalgamOwnership (amalgamGraph G H S emb)
      (amalgamBase G H S emb) (amalgamPiece G H S emb) where
  edge_piece := by
    intro x y hx hxy
    rcases adj_host_or_piece G H S emb hxy with
      ⟨a, b, hab, rfl, rfl⟩ | ⟨j, a, b, hab, hx', hy'⟩
    · exact False.elim (hx ⟨a, rfl⟩)
    · exact ⟨j, ⟨a, hx'.symm⟩, ⟨b, hy'.symm⟩⟩
  unique_private := by
    intro x i j hx hxi hxj
    by_contra hij
    obtain ⟨a, ha⟩ := hxi
    obtain ⟨b, hb⟩ := hxj
    have hab : pieceMap G H S emb i a = pieceMap G H S emb j b := ha.trans hb.symm
    have haS : a ∈ S := (piece_intersection_boundary G H S emb hij hab).1
    apply hx
    refine ⟨emb i ⟨a, haS⟩, ?_⟩
    change Sum.inl (emb i ⟨a, haS⟩) = x
    rw [← pieceMap_inside G H S emb i ⟨a, haS⟩]
    exact ha

/-- The concrete amalgamation satisfies every geometric hypothesis needed
by the `complement (P₂ ⊔ P₃)` preservation theorem, provided its horizontal
host has clean boundary-copy intersections and two-edge-path closure. -/
theorem amalgam_geometry (G : SimpleGraph V) (H : SimpleGraph W) (S : Set V)
    (emb : J → G.induce S ↪g H)
    (htriangle : TriangleFreeOn H Set.univ)
    (hclean : ∀ {i j : J} {a b : W}, i ≠ j → a ≠ b →
      a ∈ Set.range (emb i) → a ∈ Set.range (emb j) →
      b ∈ Set.range (emb i) → b ∈ Set.range (emb j) → H.Adj a b)
    (hpath : ∀ i : J, TwoPathClosed H (Set.range (emb i))) :
    AmalgamGeometry (amalgamGraph G H S emb)
      (amalgamBase G H S emb) (amalgamPiece G H S emb) where
  edge_piece := (amalgam_ownership G H S emb).edge_piece
  unique_private := (amalgam_ownership G H S emb).unique_private
  base_triangle_free := by
    intro a b c ha hb hc hab hbc hca
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    obtain ⟨c, rfl⟩ := hc
    exact htriangle a b c (Set.mem_univ _) (Set.mem_univ _)
      (Set.mem_univ _) hab hbc hca
  clean_intersection := by
    intro i j x y hij hxy hxi hxj hyi hyj
    have own := amalgam_ownership G H S emb
    have hxB := own.shared_mem_base hij hxi hxj
    have hyB := own.shared_mem_base hij hyi hyj
    obtain ⟨a, rfl⟩ := hxB
    obtain ⟨b, rfl⟩ := hyB
    have hab : a ≠ b := fun h => hxy (congrArg Sum.inl h)
    exact hclean hij hab
      ((host_mem_piece_iff G H S emb i a).mp hxi)
      ((host_mem_piece_iff G H S emb j a).mp hxj)
      ((host_mem_piece_iff G H S emb i b).mp hyi)
      ((host_mem_piece_iff G H S emb j b).mp hyj)
  horizontal_path := by
    intro i a b z hab hai hbi haB hbB hzB haz hbz
    obtain ⟨a, rfl⟩ := haB
    obtain ⟨b, rfl⟩ := hbB
    obtain ⟨z, rfl⟩ := hzB
    apply (host_mem_piece_iff G H S emb i z).mpr
    exact hpath i a b z
      ((host_mem_piece_iff G H S emb i a).mp hai)
      ((host_mem_piece_iff G H S emb i b).mp hbi)
      (fun h => hab (congrArg Sum.inl h)) (Set.mem_univ _) haz hbz

end FolkmanComplement.Partite


/-! ## Source section: PartitePictures -/
/-!
# Finite graph pictures for the two-colour partite construction

Only ordinary finite graphs and two edge colours occur in this development.
A picture keeps the projection and the distinguished copies explicit, so the
finite colour-focusing induction can be checked independently of geometric
invariants used to keep forbidden subgraphs out.
-/

namespace FolkmanComplement.Partite

variable {A X J : Type} (F : SimpleGraph A) (G : SimpleGraph X)

/-- A family of induced copies is Ramsey when every two-colouring makes one
of its specified copies monochromatic. -/
def RamseyFamily (copies : J → F ↪g G) : Prop :=
  ∀ color : G.edgeSet → Fin 2, ∃ j c,
    ∀ d : F.edgeSet, color ((copies j).toHom.mapEdgeSet d) = c

/-- A finite graph picture over a fixed family of vertical copies. -/
structure Picture (vertical : J → F ↪g G) where
  Vertex : Type
  finiteVertex : Fintype Vertex
  graph : SimpleGraph Vertex
  projection : graph →g G
  CopyIndex : Type
  finiteIndex : Fintype CopyIndex
  copies : CopyIndex → F ↪g graph
  origin : CopyIndex → J
  commutes : ∀ i a, projection (copies i a) = vertical (origin i) a

attribute [instance] Picture.finiteVertex Picture.finiteIndex

variable {F G} {vertical : J → F ↪g G}

/-- An induced picture copy preserves projections and distinguished copies. -/
structure PictureMap (P Q : Picture F G vertical) where
  embedding : P.graph ↪g Q.graph
  onCopies : P.CopyIndex → Q.CopyIndex
  copy_eq : ∀ i a, embedding (P.copies i a) = Q.copies (onCopies i) a
  project_eq : ∀ v, Q.projection (embedding v) = P.projection v

namespace PictureMap

def refl (P : Picture F G vertical) : PictureMap P P where
  embedding := .refl
  onCopies := id
  copy_eq := by intros; rfl
  project_eq := by intros; rfl

def comp {P Q R : Picture F G vertical}
    (g : PictureMap Q R) (f : PictureMap P Q) : PictureMap P R where
  embedding := g.embedding.comp f.embedding
  onCopies := g.onCopies ∘ f.onCopies
  copy_eq := by intro i a; change g.embedding (f.embedding (P.copies i a)) = _
                rw [f.copy_eq, g.copy_eq]; rfl
  project_eq := by intro v; change R.projection (g.embedding (f.embedding v)) = _
                   rw [g.project_eq, f.project_eq]

theorem project_edge {P Q : Picture F G vertical}
    (f : PictureMap P Q) (d : P.graph.edgeSet) :
    Q.projection.mapEdgeSet (f.embedding.toHom.mapEdgeSet d) =
      P.projection.mapEdgeSet d := by
  obtain ⟨d, hd⟩ := d
  induction d using Sym2.inductionOn with
  | hf a b =>
      apply Subtype.ext
      change s(Q.projection (f.embedding a), Q.projection (f.embedding b)) =
        s(P.projection a, P.projection b)
      rw [f.project_eq, f.project_eq]

theorem comp_edge {P Q R : Picture F G vertical}
    (g : PictureMap Q R) (f : PictureMap P Q) (d : P.graph.edgeSet) :
    (g.comp f).embedding.toHom.mapEdgeSet d =
      g.embedding.toHom.mapEdgeSet (f.embedding.toHom.mapEdgeSet d) := by
  obtain ⟨d, hd⟩ := d
  induction d using Sym2.inductionOn with
  | hf a b => rfl

theorem copy_edge {P Q : Picture F G vertical}
    (f : PictureMap P Q) (i : P.CopyIndex) (d : F.edgeSet) :
    f.embedding.toHom.mapEdgeSet ((P.copies i).toHom.mapEdgeSet d) =
      (Q.copies (f.onCopies i)).toHom.mapEdgeSet d := by
  obtain ⟨d, hd⟩ := d
  induction d using Sym2.inductionOn with
  | hf a b =>
      apply Subtype.ext
      change s(f.embedding (P.copies i a), f.embedding (P.copies i b)) =
        s(Q.copies (f.onCopies i) a, Q.copies (f.onCopies i) b)
      rw [f.copy_eq, f.copy_eq]

end PictureMap

namespace Picture

/-- The constituent above an unordered vertical edge. -/
def boundary (P : Picture F G vertical) (e : G.edgeSet) : Set P.Vertex :=
  {v | P.projection v ∈ e.val}

theorem copy_projection_injective (P : Picture F G vertical) (i : P.CopyIndex) :
    Function.Injective (fun a => P.projection (P.copies i a)) := by
  intro a b hab
  change P.projection (P.copies i a) = P.projection (P.copies i b) at hab
  rw [P.commutes, P.commutes] at hab
  exact (vertical (P.origin i)).injective hab

/-- Picture zero is the disjoint union of the specified vertical copies. -/
def zero [Fintype A] [Fintype J] (vertical : J → F ↪g G) : Picture F G vertical where
  Vertex := J × A
  finiteVertex := inferInstance
  graph :=
    { Adj := fun x y => x.1 = y.1 ∧ F.Adj x.2 y.2
      symm := by intro x y h; exact ⟨h.1.symm, h.2.symm⟩
      loopless := by intro x h; exact F.loopless x.2 h.2 }
  projection :=
    { toFun := fun x => vertical x.1 x.2
      map_rel' := by
        rintro ⟨i,a⟩ ⟨j,b⟩ ⟨hij, hab⟩
        change i = j at hij
        subst j
        exact (vertical i).toHom.map_adj hab }
  CopyIndex := J
  finiteIndex := inferInstance
  copies := fun i =>
    { toFun := fun a => (i,a)
      inj' := by intro a b hab; exact congrArg Prod.snd hab
      map_rel_iff' := by intro a b; exact and_iff_right rfl }
  origin := id
  commutes := by intros; rfl

theorem zero_project_edge [Fintype A] [Fintype J]
    (vertical : J → F ↪g G) (i : J) (d : F.edgeSet) :
    (zero vertical).projection.mapEdgeSet
        (((zero vertical).copies i).toHom.mapEdgeSet d) =
      (vertical i).toHom.mapEdgeSet d := by
  obtain ⟨d, hd⟩ := d
  induction d using Sym2.inductionOn with
  | hf a b => rfl

end Picture

/-- One partite step makes the chosen constituent monochromatic in a standard
copy of the previous picture. -/
def RamseyStep (P Q : Picture F G vertical) (e : G.edgeSet) : Prop :=
  ∀ color : Q.graph.edgeSet → Fin 2, ∃ (f : PictureMap P Q) (c : Fin 2),
    ∀ d : P.graph.edgeSet, P.projection.mapEdgeSet d = e →
      color (f.embedding.toHom.mapEdgeSet d) = c

/-- Concrete horizontal data for a partite step. The projection records the
two music lines; all vertices of this host lie over the processed edge. -/
structure BoundaryHost (P : Picture F G vertical) (e : G.edgeSet) where
  Vertex : Type
  finiteVertex : Fintype Vertex
  graph : SimpleGraph Vertex
  projection : graph →g G
  over_edge : ∀ v, projection v ∈ e.val
  Index : Type
  finiteIndex : Fintype Index
  copies : Index → P.graph.induce (P.boundary e) ↪g graph
  commutes : ∀ i v, projection (copies i v) = P.projection v.val
  ramsey : RamseyFamily (P.graph.induce (P.boundary e)) graph copies

attribute [instance] BoundaryHost.finiteVertex BoundaryHost.finiteIndex

end FolkmanComplement.Partite


/-! ## Source section: PictureAmalgam -/
/-!
# A verified graph-picture partite step

This connects the concrete graph amalgamation to the picture bookkeeping.
The result is an actual finite picture, with its projection and distinguished
copies, and a proof that one horizontal Ramsey host gives a `RamseyStep`.
-/

namespace FolkmanComplement.Partite

variable {A X J : Type} {F : SimpleGraph A} {G : SimpleGraph X}
  {vertical : J → F ↪g G}

namespace Picture

/-- Every picture edge projecting to `e` is an edge of the constituent over `e`. -/
theorem edge_boundary_lift (P : Picture F G vertical) (e : G.edgeSet)
    (d : P.graph.edgeSet) (hd : P.projection.mapEdgeSet d = e) :
    ∃ dS : (P.graph.induce (P.boundary e)).edgeSet,
      (SimpleGraph.Embedding.induce (P.boundary e)).toHom.mapEdgeSet dS = d := by
  obtain ⟨d, hdadj⟩ := d
  induction d using Sym2.inductionOn with
  | hf a b =>
      have he := congrArg Subtype.val hd
      change s(P.projection a, P.projection b) = e.val at he
      have ha : a ∈ P.boundary e := by
        change P.projection a ∈ e.val
        rw [← he]
        exact Sym2.mem_mk_left _ _
      have hb : b ∈ P.boundary e := by
        change P.projection b ∈ e.val
        rw [← he]
        exact Sym2.mem_mk_right _ _
      exact ⟨⟨s((⟨a, ha⟩ : P.boundary e), (⟨b, hb⟩ : P.boundary e)), hdadj⟩, rfl⟩

end Picture

namespace BoundaryHost

variable {P : Picture F G vertical} {e : G.edgeSet}

/-- The projection on the concrete amalgamation: the host projection on host
vertices, and the old picture projection on private vertices. -/
def projectionFn (H : BoundaryHost P e) :
    AmalgamVertex (P.boundary e) H.Vertex H.Index → X
  | .inl w => H.projection w
  | .inr (_, v) => P.projection v.val

theorem projectionFn_pieceMap (H : BoundaryHost P e) (j : H.Index) (v : P.Vertex) :
    projectionFn H (pieceMap P.graph H.graph (P.boundary e) H.copies j v) =
      P.projection v := by
  classical
  by_cases hv : v ∈ P.boundary e
  · simp only [pieceMap, dif_pos hv, projectionFn]
    exact H.commutes j ⟨v, hv⟩
  · simp [pieceMap, hv, projectionFn]

/-- The assembled projection is a graph homomorphism. -/
def amalgamProjection (H : BoundaryHost P e) :
    amalgamGraph P.graph H.graph (P.boundary e) H.copies →g G where
  toFun := projectionFn H
  map_rel' := by
    intro x y hxy
    rcases adj_host_or_piece P.graph H.graph (P.boundary e) H.copies hxy with
      ⟨a, b, hab, rfl, rfl⟩ | ⟨j, a, b, hab, rfl, rfl⟩
    · exact H.projection.map_adj hab
    · rw [projectionFn_pieceMap, projectionFn_pieceMap]
      exact P.projection.map_adj hab

/-- The finite picture obtained by attaching one standard copy of `P` along
each specified constituent copy in the horizontal host. -/
noncomputable def amalgamate (H : BoundaryHost P e) : Picture F G vertical where
  Vertex := AmalgamVertex (P.boundary e) H.Vertex H.Index
  finiteVertex := by classical exact inferInstance
  graph := amalgamGraph P.graph H.graph (P.boundary e) H.copies
  projection := amalgamProjection H
  CopyIndex := H.Index × P.CopyIndex
  finiteIndex := inferInstance
  copies := fun ji =>
    (pieceEmbedding P.graph H.graph (P.boundary e) H.copies ji.1).comp
      (P.copies ji.2)
  origin := fun ji => P.origin ji.2
  commutes := by
    intro ji a
    change projectionFn H
      (pieceMap P.graph H.graph (P.boundary e) H.copies ji.1 (P.copies ji.2 a)) = _
    rw [projectionFn_pieceMap]
    exact P.commutes ji.2 a

/-- Each standard copy is an induced picture map, preserving both the
distinguished copies and their vertical projections. -/
noncomputable def standardMap (H : BoundaryHost P e) (j : H.Index) :
    PictureMap P H.amalgamate where
  embedding := pieceEmbedding P.graph H.graph (P.boundary e) H.copies j
  onCopies := fun i => (j, i)
  copy_eq := by intro i a; rfl
  project_eq := projectionFn_pieceMap H j

/-- A horizontal Ramsey host supplies a genuine partite step. The conclusion
is stated for actual unordered edges of the old and new pictures. -/
theorem ramseyStep (H : BoundaryHost P e) : RamseyStep P H.amalgamate e := by
  intro color
  let hostColor : H.graph.edgeSet → Fin 2 := fun d =>
    color ((hostEmbedding P.graph H.graph (P.boundary e) H.copies).toHom.mapEdgeSet d)
  obtain ⟨j, c, hj⟩ := H.ramsey hostColor
  refine ⟨H.standardMap j, c, ?_⟩
  intro d hd
  obtain ⟨dS, hdS⟩ := P.edge_boundary_lift e d hd
  rw [← hdS]
  exact boundary_mono_pullback P.graph H.graph (P.boundary e) H.copies
    color j c hj dS

end BoundaryHost
end FolkmanComplement.Partite


/-! ## Source section: PartiteIteration -/
/-!
# Finite two-colour partite iteration

This is the colour-focusing argument of Reiher--Rödl Section 3.3, restricted
to graphs and two colours. The induction is over the finite edge set of the
vertical graph. A caller supplies a proved construction of each horizontal
step and whichever geometric invariant is to be preserved.
-/

namespace FolkmanComplement.Partite

variable {A X J : Type} {F : SimpleGraph A} {G : SimpleGraph X}
  {vertical : J → F ↪g G}

/-- On a selected set of vertical edges, the colours of a picture copy depend
only on the vertical projection. -/
def CanonicalCopy (P Q : Picture F G vertical) (s : Finset G.edgeSet) : Prop :=
  ∀ color : Q.graph.edgeSet → Fin 2,
    ∃ (f : PictureMap P Q) (palette : G.edgeSet → Fin 2),
      ∀ d : P.graph.edgeSet, P.projection.mapEdgeSet d ∈ s →
        color (f.embedding.toHom.mapEdgeSet d) = palette (P.projection.mapEdgeSet d)

/-- A finite sequence of actual partite steps makes all chosen constituents
simultaneously monochromatic in a copy of the initial picture. -/
theorem exists_canonical_picture
    (Good : Picture F G vertical → Prop)
    (step : ∀ P, Good P → ∀ e : G.edgeSet,
      ∃ Q, Good Q ∧ RamseyStep P Q e)
    (P : Picture F G vertical) (hP : Good P) (s : Finset G.edgeSet) :
    ∃ Q, Good Q ∧ CanonicalCopy P Q s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨P, hP, ?_⟩
      intro color
      refine ⟨PictureMap.refl P, fun _ => 0, ?_⟩
      intro d hd
      exact False.elim (Finset.notMem_empty _ hd)
  | @insert e s _hnot ih =>
      obtain ⟨Q, hQ, hcanonical⟩ := ih
      obtain ⟨R, hR, hstep⟩ := step Q hQ e
      refine ⟨R, hR, ?_⟩
      intro color
      obtain ⟨g, c, hg⟩ := hstep color
      obtain ⟨f, palette, hf⟩ :=
        hcanonical (fun d => color (g.embedding.toHom.mapEdgeSet d))
      refine ⟨g.comp f, fun q => if q = e then c else palette q, ?_⟩
      intro d hd
      rw [PictureMap.comp_edge]
      by_cases he : P.projection.mapEdgeSet d = e
      · simp only [he, if_pos]
        exact hg _ ((f.project_edge d).trans he)
      · simp only [he, if_false]
        exact hf d ((Finset.mem_insert.mp hd).resolve_left he)

/-- The finite partite-construction theorem for two-coloured graph edges.
There is no Ramsey axiom here: the vertical Ramsey family and the horizontal
step construction are explicit inputs, and the finite iteration is proved. -/
theorem finite_partite_construction [Fintype A] [Fintype J] [Finite X]
    (hvertical : RamseyFamily F G vertical)
    (Good : Picture F G vertical → Prop)
    (hzero : Good (Picture.zero vertical))
    (step : ∀ P, Good P → ∀ e : G.edgeSet,
      ∃ Q, Good Q ∧ RamseyStep P Q e) :
    ∃ Q, Good Q ∧ RamseyFamily F Q.graph Q.copies := by
  classical
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  obtain ⟨Q, hQ, hcanonical⟩ :=
    exists_canonical_picture Good step (Picture.zero vertical) hzero Finset.univ
  refine ⟨Q, hQ, ?_⟩
  intro color
  obtain ⟨f, palette, hf⟩ := hcanonical color
  obtain ⟨j, c, hj⟩ := hvertical palette
  refine ⟨f.onCopies j, c, ?_⟩
  intro d
  have h := hf (((Picture.zero vertical).copies j).toHom.mapEdgeSet d)
    (Finset.mem_univ _)
  rw [f.copy_edge, Picture.zero_project_edge] at h
  exact h.trans (hj d)

end FolkmanComplement.Partite


/-! ## Source section: HJBoundary -/
/-!
# A concrete Hales--Jewett host for a picture boundary

The constituent over one vertical edge is split into its two projection
fibers. The proved bipartite partite lemma supplies a finite power host and
the distinguished monochromatic copies. No Ramsey-existence assumption is
used in this construction.
-/

namespace FolkmanComplement.Partite

open Combinatorics

variable {A X J : Type} {F : SimpleGraph A} {G : SimpleGraph X}
  {vertical : J → F ↪g G}

private abbrev Fiber (P : Picture F G vertical) (x : X) :=
  {v : P.Vertex // P.projection v = x}

private abbrev FiberRel (P : Picture F G vertical) (x y : X) :
    Fiber P x → Fiber P y → Prop := fun a b => P.graph.Adj a.val b.val

private noncomputable def boundarySplit (P : Picture F G vertical)
    {x y : X} (hxy : G.Adj x y)
    (v : P.boundary ⟨s(x, y), hxy⟩) : Fiber P x ⊕ Fiber P y := by
  classical
  exact if h : P.projection v.val = x then
    Sum.inl ⟨v.val, h⟩
  else
    Sum.inr ⟨v.val, by
      have hv : P.projection v.val = x ∨ P.projection v.val = y := by
        simpa [Picture.boundary] using v.property
      exact hv.resolve_left h⟩

private theorem boundarySplit_val (P : Picture F G vertical)
    {x y : X} (hxy : G.Adj x y) (v : P.boundary ⟨s(x, y), hxy⟩) :
    (boundarySplit P hxy v).elim Subtype.val Subtype.val = v.val := by
  classical
  unfold boundarySplit
  split_ifs <;> rfl

private theorem boundarySplit_projection (P : Picture F G vertical)
    {x y : X} (hxy : G.Adj x y) (v : P.boundary ⟨s(x, y), hxy⟩) :
    (boundarySplit P hxy v).elim (fun _ => x) (fun _ => y) = P.projection v.val := by
  classical
  unfold boundarySplit
  split_ifs with hx
  · exact hx.symm
  · have hv : P.projection v.val = x ∨ P.projection v.val = y := by
      simpa [Picture.boundary] using v.property
    exact (hv.resolve_left hx).symm

/-- The constituent above an edge embeds as an induced bipartite graph,
with the sides determined by the two vertical endpoints. -/
private noncomputable def boundaryEmbedding (P : Picture F G vertical)
    {x y : X} (hxy : G.Adj x y) :
    P.graph.induce (P.boundary ⟨s(x, y), hxy⟩) ↪g
      bipartiteGraph (FiberRel P x y) where
  toFun := boundarySplit P hxy
  inj' := by
    intro a b hab
    apply Subtype.ext
    have h := congrArg (fun z : Fiber P x ⊕ Fiber P y =>
      z.elim Subtype.val Subtype.val) hab
    simpa only [boundarySplit_val] using h
  map_rel_iff' := by
    classical
    intro a b
    by_cases ha : P.projection a.val = x
    · by_cases hb : P.projection b.val = x
      · have hn : ¬P.graph.Adj a.val b.val := by
          intro hab
          have h := P.projection.map_adj hab
          rw [ha, hb] at h
          exact G.loopless x h
        simp [boundarySplit, ha, hb, bipartiteGraph, hn]
      · simp [boundarySplit, ha, hb, bipartiteGraph, FiberRel]
    · by_cases hb : P.projection b.val = x
      · simp [boundarySplit, ha, hb, bipartiteGraph, FiberRel, P.graph.adj_comm]
      · have hay : P.projection a.val = y := by
          have ha' : P.projection a.val = x ∨ P.projection a.val = y := by
            simpa [Picture.boundary] using a.property
          exact ha'.resolve_left ha
        have hby : P.projection b.val = y := by
          have hb' : P.projection b.val = x ∨ P.projection b.val = y := by
            simpa [Picture.boundary] using b.property
          exact hb'.resolve_left hb
        have hn : ¬P.graph.Adj a.val b.val := by
          intro hab
          have h := P.projection.map_adj hab
          rw [hay, hby] at h
          exact G.loopless y h
        simp [boundarySplit, ha, hb, bipartiteGraph, hn]

private theorem boundaryHost_pair (P : Picture F G vertical)
    {x y : X} (hxy : G.Adj x y) :
    Nonempty (BoundaryHost P ⟨s(x, y), hxy⟩) := by
  classical
  let L := Fiber P x
  let R := Fiber P y
  let E : L → R → Prop := FiberRel P x y
  obtain ⟨I, hI, hRamsey⟩ := bipartite_partite_lemma E
  letI : Fintype I := hI
  have hlineinj : Function.Injective
      (fun l : Line (Edge E) I => l.idxFun) := by
    intro l m h
    cases l
    cases m
    cases h
    rfl
  letI : Fintype (Line (Edge E) I) := Fintype.ofInjective _ hlineinj
  let proj : bipartiteGraph (powerRel E I) →g G :=
    { toFun := fun z => z.elim (fun _ => x) (fun _ => y)
      map_rel' := by
        intro a b hab
        cases a with
        | inl a =>
            cases b with
            | inl b => exact False.elim hab
            | inr b => exact hxy
        | inr a =>
            cases b with
            | inl b => exact hxy.symm
            | inr b => exact False.elim hab }
  refine ⟨{
    Vertex := (I → L) ⊕ (I → R)
    finiteVertex := inferInstance
    graph := bipartiteGraph (powerRel E I)
    projection := proj
    over_edge := ?_
    Index := Line (Edge E) I
    finiteIndex := inferInstance
    copies := fun l => (lineEmbedding E l).comp (boundaryEmbedding P hxy)
    commutes := ?_
    ramsey := ?_
  }⟩
  · intro z
    cases z <;> simp [proj]
  · intro l v
    change (lineEmbedding E l (boundarySplit P hxy v)).elim
      (fun _ => x) (fun _ => y) = P.projection v.val
    have hside : ∀ z : L ⊕ R,
        (lineEmbedding E l z).elim (fun _ => x) (fun _ => y) =
          z.elim (fun _ => x) (fun _ => y) := by
      intro z
      cases z <;> rfl
    rw [hside]
    exact boundarySplit_projection P hxy v
  · intro color
    obtain ⟨l, c, hl⟩ := hRamsey color
    refine ⟨l, c, ?_⟩
    intro d
    have hcomp :
        ((lineEmbedding E l).comp (boundaryEmbedding P hxy)).toHom.mapEdgeSet d =
        (lineEmbedding E l).toHom.mapEdgeSet
          ((boundaryEmbedding P hxy).toHom.mapEdgeSet d) := by
      obtain ⟨q, hq⟩ := d
      induction q using Sym2.inductionOn with
      | hf a b => rfl
    rw [hcomp]
    exact hl ((boundaryEmbedding P hxy).toHom.mapEdgeSet d)

/-- Every finite picture boundary has a finite two-colour Hales--Jewett host.
This is an unconditional construction from the proved partite lemma. -/
theorem boundaryHost_nonempty (P : Picture F G vertical) (e : G.edgeSet) :
    Nonempty (BoundaryHost P e) := by
  obtain ⟨q, hq⟩ := e
  induction q using Sym2.inductionOn with
  | hf x y => exact boundaryHost_pair P hq

/-- A chosen concrete host for subsequent partite amalgamation steps. -/
noncomputable def hjBoundaryHost (P : Picture F G vertical) (e : G.edgeSet) :
    BoundaryHost P e := Classical.choice (boundaryHost_nonempty P e)

end FolkmanComplement.Partite


/-! ## Source section: PictureInvariants -/
/-!
# Restricted geometric invariants of actual finite pictures

This connects the elementary cleaning and two-path-closure arguments to the
finite `Picture` objects used in the construction. Only graph properties
needed for the five-vertex Folkman obstruction are retained.
-/

namespace FolkmanComplement.Partite

variable {A X J : Type} {F : SimpleGraph A} {G : SimpleGraph X}
  {vertical : J → F ↪g G}

namespace Picture

/-- The vertex set of a distinguished picture copy. -/
def copyRange (P : Picture F G vertical) (i : P.CopyIndex) : Set P.Vertex :=
  Set.range (P.copies i)

/-- The three invariants used by the clean bipartite partite construction. -/
structure GoodCopies (P : Picture F G vertical) : Prop where
  triangleFree : TriangleFreeOn P.graph Set.univ
  clean : ∀ {i j : P.CopyIndex} {a b : P.Vertex}, i ≠ j → a ≠ b →
    a ∈ P.copyRange i → a ∈ P.copyRange j →
    b ∈ P.copyRange i → b ∈ P.copyRange j → P.graph.Adj a b
  paths : ∀ i : P.CopyIndex, TwoPathClosed P.graph (P.copyRange i)

/-- The projection is injective on the vertex set of each distinguished copy. -/
theorem projection_injOn_copy (P : Picture F G vertical) (i : P.CopyIndex) :
    Set.InjOn P.projection (P.copyRange i) := by
  rintro a ⟨a₀, rfl⟩ b ⟨b₀, rfl⟩ hab
  exact congrArg (P.copies i) (P.copy_projection_injective i hab)

/-- Adjacency reflected by the induced vertical target copy is present in
the corresponding distinguished picture copy. -/
theorem projection_reflects_on_copy (P : Picture F G vertical) (i : P.CopyIndex)
    {a b : P.Vertex} (ha : a ∈ P.copyRange i) (hb : b ∈ P.copyRange i)
    (hab : G.Adj (P.projection a) (P.projection b)) : P.graph.Adj a b := by
  rcases ha with ⟨a₀, rfl⟩
  rcases hb with ⟨b₀, rfl⟩
  rw [P.commutes, P.commutes] at hab
  exact (P.copies i).toHom.map_adj ((vertical (P.origin i)).map_adj_iff.mp hab)

/-- A homomorphic projection to a triangle-free vertical graph makes the
entire picture triangle-free. -/
theorem triangleFree_of_vertical (P : Picture F G vertical)
    (hG : TriangleFreeOn G Set.univ) : TriangleFreeOn P.graph Set.univ := by
  intro a b c _ _ _ hab hbc hca
  exact hG (P.projection a) (P.projection b) (P.projection c)
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
    (P.projection.map_adj hab) (P.projection.map_adj hbc)
    (P.projection.map_adj hca)

/-- A distinguished copy meets the constituent over one vertical edge in a
clique. This supplies the boundary condition for both geometric invariants. -/
theorem copy_boundary_clique (P : Picture F G vertical)
    (e : G.edgeSet) (i : P.CopyIndex) {a b : P.Vertex}
    (ha : a ∈ P.copyRange i) (hb : b ∈ P.copyRange i)
    (haB : a ∈ P.boundary e) (hbB : b ∈ P.boundary e)
    (hab : a ≠ b) : P.graph.Adj a b := by
  have hpne : P.projection a ≠ P.projection b :=
    fun h => hab (P.projection_injOn_copy i ha hb h)
  have he : e.val = s(P.projection a, P.projection b) :=
    (Sym2.mem_and_mem_iff hpne).mp ⟨haB, hbB⟩
  have hadj := e.property
  rw [he] at hadj
  exact P.projection_reflects_on_copy i ha hb hadj

theorem zero_copyRange [Fintype A] [Fintype J]
    (vertical : J → F ↪g G) {i : J} {v : J × A} :
    v ∈ (zero vertical).copyRange i ↔ v.1 = i := by
  constructor
  · rintro ⟨a, rfl⟩
    rfl
  · intro h
    exact ⟨v.2, Prod.ext h.symm rfl⟩

/-- A disjoint union of triangle-free target copies starts with all three
required invariants. No triangle-freeness assumption on the vertical host is
needed. -/
theorem zero_good [Fintype A] [Fintype J]
    (vertical : J → F ↪g G) (hF : TriangleFreeOn F Set.univ) :
    GoodCopies (zero vertical) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c _ _ _ hab hbc hca
    exact hF a.2 b.2 c.2 (Set.mem_univ _) (Set.mem_univ _)
      (Set.mem_univ _) hab.2 hbc.2 hca.2
  · intro i j a b hij _ hai haj _ _
    have hi := (zero_copyRange vertical).mp hai
    have hj := (zero_copyRange vertical).mp haj
    exact False.elim (hij (hi.symm.trans hj))
  · intro i a b z ha _ _ _ haz _
    apply (zero_copyRange vertical).mpr
    have hi := (zero_copyRange vertical).mp ha
    exact haz.1.symm.trans hi

end Picture

namespace BoundaryHost

variable {P : Picture F G vertical} {e : G.edgeSet}

/-- The actual host vertices inside the concrete amalgamation. -/
def horizontalSet (H : BoundaryHost P e) : Set H.amalgamate.Vertex :=
  Set.range (hostEmbedding P.graph H.graph (P.boundary e) H.copies)

/-- The vertices of a standard copy of the old picture. -/
def standardSet (H : BoundaryHost P e) (j : H.Index) : Set H.amalgamate.Vertex :=
  Set.range (pieceEmbedding P.graph H.graph (P.boundary e) H.copies j)

theorem horizontal_subset_boundary (H : BoundaryHost P e) :
    H.horizontalSet ⊆ H.amalgamate.boundary e := by
  rintro a ⟨w, rfl⟩
  exact H.over_edge w

theorem copyRange_subset_standard (H : BoundaryHost P e)
    (ji : H.amalgamate.CopyIndex) :
    H.amalgamate.copyRange ji ⊆ H.standardSet ji.1 := by
  rintro a ⟨v, rfl⟩
  exact ⟨P.copies ji.2 v, rfl⟩

/-- The clean intersections and two-edge-path closure of the specified copies
survive one actual finite picture step over a triangle-free vertical graph.
This is the restricted geometric induction needed to construct the clean
bipartite partite lemma. -/
theorem amalgamate_good (H : BoundaryHost P e)
    (hG : TriangleFreeOn G Set.univ) (hp : Picture.GoodCopies P) :
    Picture.GoodCopies H.amalgamate := by
  classical
  have own : AmalgamOwnership H.amalgamate.graph H.horizontalSet H.standardSet :=
    amalgam_ownership P.graph H.graph (P.boundary e) H.copies
  have ht := H.amalgamate.triangleFree_of_vertical hG
  refine ⟨ht, ?_, ?_⟩
  · intro ji ki a b hne hab hai hak hbi hbk
    rcases ji with ⟨j, i⟩
    rcases ki with ⟨k, l⟩
    by_cases hjk : j = k
    · subst k
      have hil : i ≠ l := fun h => hne (Prod.ext rfl h)
      rcases hai with ⟨ai, hai⟩
      rcases hak with ⟨ak, hak⟩
      rcases hbi with ⟨bi, hbi⟩
      rcases hbk with ⟨bk, hbk⟩
      let f := (H.standardMap j).embedding
      have hea : P.copies l ak = P.copies i ai :=
        f.injective (hak.trans hai.symm)
      have heb : P.copies l bk = P.copies i bi :=
        f.injective (hbk.trans hbi.symm)
      have hneq : P.copies i ai ≠ P.copies i bi := by
        intro heq
        exact hab (hai.symm.trans ((congrArg f heq).trans hbi))
      have hadj : P.graph.Adj (P.copies i ai) (P.copies i bi) :=
        hp.clean hil hneq ⟨ai, rfl⟩ ⟨ak, hea⟩ ⟨bi, rfl⟩ ⟨bk, heb⟩
      rw [← hai, ← hbi]
      exact f.toHom.map_adj hadj
    · have haB : a ∈ H.horizontalSet := own.shared_mem_base hjk
        (H.copyRange_subset_standard (j, i) hai)
        (H.copyRange_subset_standard (k, l) hak)
      have hbB : b ∈ H.horizontalSet := own.shared_mem_base hjk
        (H.copyRange_subset_standard (j, i) hbi)
        (H.copyRange_subset_standard (k, l) hbk)
      exact H.amalgamate.copy_boundary_clique e (j, i) hai hbi
        (H.horizontal_subset_boundary haB) (H.horizontal_subset_boundary hbB) hab
  · rintro ⟨j, i⟩
    apply own.twoPathClosed ht (H.copyRange_subset_standard (j, i))
    · intro a b ha hb haB hbB hab
      exact H.amalgamate.copy_boundary_clique e (j, i) ha hb
        (H.horizontal_subset_boundary haB) (H.horizontal_subset_boundary hbB) hab
    · rintro a b z ⟨a₀, rfl⟩ ⟨b₀, rfl⟩ hab ⟨z₀, rfl⟩ haz hbz
      let f := (H.standardMap j).embedding
      have hab₀ : P.copies i a₀ ≠ P.copies i b₀ :=
        fun h => hab (congrArg f h)
      have hz := hp.paths i (P.copies i a₀) (P.copies i b₀) z₀
        ⟨a₀, rfl⟩ ⟨b₀, rfl⟩ hab₀ (Set.mem_univ _)
        (f.map_adj_iff.mp haz) (f.map_adj_iff.mp hbz)
      rcases hz with ⟨c, hc⟩
      exact ⟨c, congrArg f hc⟩

end BoundaryHost

end FolkmanComplement.Partite


/-! ## Source section: CleanPartite -/
/-!
# The restricted clean partite lemma, proved unconditionally

An ordinary Hales--Jewett boundary host is used as the vertical Ramsey
family for a second finite partite construction. Its projection lies over
one edge, so its graph is triangle-free. The proved picture invariants
therefore give clean intersections and two-edge-path closure for the
resulting boundary copies. These are exactly the horizontal properties
needed to preserve the five-vertex Folkman obstruction in the outer
construction.
-/

namespace FolkmanComplement.Partite

variable {A X J : Type} {F : SimpleGraph A} {G : SimpleGraph X}
  {vertical : J → F ↪g G}

/-- A graph whose homomorphic projection lies over a single edge is
triangle-free. No finiteness hypothesis is needed for this observation. -/
theorem triangleFree_of_edge_projection
    {V W : Type*} {H : SimpleGraph V} {K : SimpleGraph W}
    (projection : H →g K) (e : K.edgeSet)
    (over : ∀ v : V, projection v ∈ e.val) :
    TriangleFreeOn H Set.univ := by
  intro a b c _ _ _ hab hbc hca
  have hab' : projection a ≠ projection b :=
    K.ne_of_adj (projection.map_adj hab)
  have hbc' : projection b ≠ projection c :=
    K.ne_of_adj (projection.map_adj hbc)
  have hca' : projection c ≠ projection a :=
    K.ne_of_adj (projection.map_adj hca)
  have he : e.val = s(projection a, projection b) :=
    (Sym2.mem_and_mem_iff hab').mp ⟨over a, over b⟩
  have hc : projection c = projection a ∨ projection c = projection b := by
    simpa [he] using over c
  rcases hc with hc | hc
  · exact hca' hc
  · exact hbc' hc.symm

/-- A horizontal host with precisely the extra properties needed by the
restricted forbidden-subgraph amalgamation theorem. -/
structure CleanBoundaryHost (P : Picture F G vertical) (e : G.edgeSet)
    extends BoundaryHost P e where
  triangleFree : TriangleFreeOn graph Set.univ
  clean : ∀ {i j : Index} {a b : Vertex}, i ≠ j → a ≠ b →
    a ∈ Set.range (copies i) → a ∈ Set.range (copies j) →
    b ∈ Set.range (copies i) → b ∈ Set.range (copies j) → graph.Adj a b
  paths : ∀ i : Index, TwoPathClosed graph (Set.range (copies i))

/-- The exact clean partite lemma needed by the Folkman construction.
All Ramsey inputs are discharged by the proved Hales--Jewett construction;
the clean intersection and path-closure conclusions follow from the proved
finite picture induction. -/
theorem cleanBoundaryHost_nonempty (P : Picture F G vertical) (e : G.edgeSet) :
    Nonempty (CleanBoundaryHost P e) := by
  classical
  let H₀ := hjBoundaryHost P e
  let F₀ := P.graph.induce (P.boundary e)
  letI : Fintype (P.boundary e) := Fintype.ofFinite _
  have hverticalTriangle : TriangleFreeOn H₀.graph Set.univ :=
    triangleFree_of_edge_projection H₀.projection e H₀.over_edge
  have hboundaryTriangle : TriangleFreeOn F₀ Set.univ := by
    let projection : F₀ →g G :=
      P.projection.comp (SimpleGraph.Embedding.induce (P.boundary e)).toHom
    exact triangleFree_of_edge_projection projection e (fun v => v.property)
  have hzero : Picture.GoodCopies (Picture.zero H₀.copies) :=
    Picture.zero_good H₀.copies hboundaryTriangle
  have hstep : ∀ R : Picture F₀ H₀.graph H₀.copies,
      Picture.GoodCopies R → ∀ d : H₀.graph.edgeSet,
      ∃ Q, Picture.GoodCopies Q ∧ RamseyStep R Q d := by
    intro R hR d
    let H := hjBoundaryHost R d
    exact ⟨H.amalgamate, H.amalgamate_good hverticalTriangle hR, H.ramseyStep⟩
  obtain ⟨Q, hQ, hRamsey⟩ := finite_partite_construction
    H₀.ramsey Picture.GoodCopies hzero hstep
  refine ⟨{
    toBoundaryHost := {
      Vertex := Q.Vertex
      finiteVertex := inferInstance
      graph := Q.graph
      projection := H₀.projection.comp Q.projection
      over_edge := fun v => H₀.over_edge (Q.projection v)
      Index := Q.CopyIndex
      finiteIndex := inferInstance
      copies := Q.copies
      commutes := ?_
      ramsey := hRamsey
    }
    triangleFree := hQ.triangleFree
    clean := hQ.clean
    paths := hQ.paths
  }⟩
  intro i v
  change H₀.projection (Q.projection (Q.copies i v)) = P.projection v.val
  rw [Q.commutes]
  exact H₀.commutes (Q.origin i) v

/-- A chosen finite clean horizontal host for every picture boundary. -/
noncomputable def cleanBoundaryHost (P : Picture F G vertical) (e : G.edgeSet) :
    CleanBoundaryHost P e := Classical.choice (cleanBoundaryHost_nonempty P e)

end FolkmanComplement.Partite


/-! ## Source section: GraphTransfer -/
/-! # Transfer lemmas for the restricted finite construction -/

namespace FolkmanComplement

universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

theorem k4FreeOn_range (f : G ↪g H) (h : K4FreeOn G Set.univ) :
    K4FreeOn H (Set.range f) := by
  rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ ⟨d, rfl⟩
    hab hac had hbc hbd hcd
  exact h a b c d (Set.mem_univ _) (Set.mem_univ _)
    (Set.mem_univ _) (Set.mem_univ _)
    (f.map_adj_iff.mp hab) (f.map_adj_iff.mp hac) (f.map_adj_iff.mp had)
    (f.map_adj_iff.mp hbc) (f.map_adj_iff.mp hbd) (f.map_adj_iff.mp hcd)

theorem forbiddenFreeOn_range (f : G ↪g H) (h : ForbiddenFreeOn G Set.univ) :
    ForbiddenFreeOn H (Set.range f) := by
  rintro _ _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ ⟨d, rfl⟩ ⟨e, rfl⟩
    hab hce hde hac had hbc hbd hcd hae hbe
  exact h a b c d e (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
    (Set.mem_univ _) (Set.mem_univ _)
    (fun heq => hab (congrArg f heq))
    (fun heq => hce (congrArg f heq))
    (fun heq => hde (congrArg f heq))
    (f.map_adj_iff.mp hac) (f.map_adj_iff.mp had)
    (f.map_adj_iff.mp hbc) (f.map_adj_iff.mp hbd)
    (f.map_adj_iff.mp hcd) (f.map_adj_iff.mp hae) (f.map_adj_iff.mp hbe)

theorem triangleFreeOn_range (f : G ↪g H) (h : TriangleFreeOn G Set.univ) :
    TriangleFreeOn H (Set.range f) := by
  rintro _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ hab hbc hca
  exact h a b c (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
    (f.map_adj_iff.mp hab) (f.map_adj_iff.mp hbc) (f.map_adj_iff.mp hca)

theorem forbiddenFreeOn_free (h : ForbiddenFreeOn G Set.univ) : forbidden.Free G := by
  rintro ⟨f⟩
  obtain ⟨h02, h03, h12, h13, h23, h04, h14⟩ := forbidden_edges
  exact h (f 0) (f 1) (f 2) (f 3) (f 4)
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
    (Set.mem_univ _) (Set.mem_univ _)
    (fun heq => (by decide : (0 : Fin 5) ≠ 1) (f.injective heq))
    (fun heq => (by decide : (2 : Fin 5) ≠ 4) (f.injective heq))
    (fun heq => (by decide : (3 : Fin 5) ≠ 4) (f.injective heq))
    (f.toHom.map_adj h02) (f.toHom.map_adj h03)
    (f.toHom.map_adj h12) (f.toHom.map_adj h13)
    (f.toHom.map_adj h23) (f.toHom.map_adj h04) (f.toHom.map_adj h14)

/-- Arrowing is transported along a graph homomorphism by pulling back the
edge colouring. This needs no Ramsey existence assumption. -/
theorem arrowsTriangle_hom (f : G →g H) {r : ℕ} (h : ArrowsTriangle G r) :
    ArrowsTriangle H r := by
  intro color
  obtain ⟨a,b,c,hab,hbc,hca,h₁,h₂⟩ := h (fun d => color (f.mapEdgeSet d))
  exact ⟨f a, f b, f c, f.map_adj hab, f.map_adj hbc, f.map_adj hca, h₁, h₂⟩

/-- Relabel a finite witness by `Fin n` for the exact original existence
statement. No numerical bound is extracted by this relabelling lemma. -/
theorem folkmanExists_of_finite [Fintype V] {r : ℕ}
    (hRamsey : ArrowsTriangle G r) (hfree : forbidden.Free G) :
    FolkmanExists r := by
  classical
  let e := Fintype.equivFin V
  let K := G.map e.toEmbedding
  let iso : G ≃g K := SimpleGraph.Iso.map e G
  refine ⟨Fintype.card V, K, arrowsTriangle_hom iso.toHom hRamsey, ?_⟩
  rintro ⟨f⟩
  exact hfree ⟨iso.symm.toCopy.comp f⟩

end FolkmanComplement


/-! ## Source section: FolkmanStep -/
/-!
# A forbidden-pattern-preserving Ramsey step

Only the two invariants needed for the present Folkman problem are carried:
absence of `K₄`, and absence of `complement (P₂ ⊔ P₃)`. A proved clean
horizontal host supplies the geometric hypotheses of the actual amalgam.
-/

namespace FolkmanComplement.Partite

variable {A X J : Type} {F : SimpleGraph A} {G : SimpleGraph X}
  {vertical : J → F ↪g G}

/-- Exactly the invariants used in the final finite partite construction. -/
def FolkmanGood (P : Picture F G vertical) : Prop :=
  K4FreeOn P.graph Set.univ ∧ ForbiddenFreeOn P.graph Set.univ

namespace CleanBoundaryHost

variable {P : Picture F G vertical} {e : G.edgeSet}

/-- The concrete amalgamation with a clean horizontal host preserves the
two forbidden-pattern invariants. -/
theorem amalgamate_good (H : CleanBoundaryHost P e) (hP : FolkmanGood P) :
    FolkmanGood H.toBoundaryHost.amalgamate := by
  have geom := amalgam_geometry P.graph H.graph (P.boundary e) H.copies
    H.triangleFree H.clean H.paths
  have hK : ∀ i : H.Index,
      K4FreeOn (amalgamGraph P.graph H.graph (P.boundary e) H.copies)
        (amalgamPiece P.graph H.graph (P.boundary e) H.copies i) :=
    fun i => k4FreeOn_range
      (pieceEmbedding P.graph H.graph (P.boundary e) H.copies i) hP.1
  have hH : ∀ i : H.Index,
      ForbiddenFreeOn (amalgamGraph P.graph H.graph (P.boundary e) H.copies)
        (amalgamPiece P.graph H.graph (P.boundary e) H.copies i) :=
    fun i => forbiddenFreeOn_range
      (pieceEmbedding P.graph H.graph (P.boundary e) H.copies i) hP.2
  exact ⟨geom.k4_free hK, geom.forbidden_free_on hK hH⟩

end CleanBoundaryHost

/-- An unconditional finite Ramsey step that preserves exactly the invariants
needed for the complement-of-(P₂ ⊔ P₃) existence proof. -/
theorem exists_folkman_step (P : Picture F G vertical) (hP : FolkmanGood P)
    (e : G.edgeSet) :
    ∃ Q : Picture F G vertical, FolkmanGood Q ∧ RamseyStep P Q e := by
  obtain ⟨H⟩ := cleanBoundaryHost_nonempty P e
  exact ⟨H.toBoundaryHost.amalgamate, H.amalgamate_good hP,
    H.toBoundaryHost.ramseyStep⟩

end FolkmanComplement.Partite


/-! ## Source section: RamseySeed -/
/-!
# The two-color triangle Ramsey seed

The complete graph on six vertices arrows a triangle in two edge colors.
The proof is the elementary five-neighbors argument. Only its tiny
five-to-two pigeonhole sublemma is checked by finite kernel reduction
(32 colorings); there is no native computation or external certificate.
-/

namespace FolkmanComplement

set_option maxRecDepth 4096 in
private theorem five_to_two_triple :
    ∀ f : Fin 5 → Fin 2,
      ∃ a b c : Fin 5, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
        f a = f b ∧ f b = f c := by decide

private theorem other_color_unique :
    ∀ r x y : Fin 2, x ≠ r → y ≠ r → x = y := by decide

private theorem mono_from_wedge {V : Type*} {G : SimpleGraph V}
    (color : G.edgeSet → Fin 2) {o a b : V}
    (hoa : G.Adj o a) (hob : G.Adj o b) (hab : G.Adj a b)
    (hsame : color (edge hoa) = color (edge hob))
    (hbridge : color (edge hab) = color (edge hoa)) :
    HasMonochromaticTriangle G color := by
  have hsym : edge hob.symm = edge hob := by
    apply Subtype.ext
    exact Sym2.eq_swap
  refine ⟨o, a, b, hoa, hab, hob.symm, hbridge.symm, ?_⟩
  rw [hsym]
  exact hbridge.trans hsame

/-- The explicit finite seed `K₆ → (K₃,K₃)`, proved without a Ramsey assumption. -/
theorem complete_six_arrows_triangle :
    ArrowsTriangle (⊤ : SimpleGraph (Fin 6)) 2 := by
  intro color
  have h0 (i : Fin 5) : (⊤ : SimpleGraph (Fin 6)).Adj 0 i.succ := by
    simpa using (Fin.succ_ne_zero i).symm
  let f : Fin 5 → Fin 2 := fun i => color (edge (h0 i))
  obtain ⟨a, b, c, hab, hbc, hca, hfab, hfbc⟩ := five_to_two_triple f
  have hab' : (⊤ : SimpleGraph (Fin 6)).Adj a.succ b.succ := by
    simpa using hab
  have hbc' : (⊤ : SimpleGraph (Fin 6)).Adj b.succ c.succ := by
    simpa using hbc
  have hca' : (⊤ : SimpleGraph (Fin 6)).Adj c.succ a.succ := by
    simpa using hca
  by_cases habColor : color (edge hab') = f a
  · exact mono_from_wedge color (h0 a) (h0 b) hab' hfab habColor
  by_cases hbcColor : color (edge hbc') = f b
  · exact mono_from_wedge color (h0 b) (h0 c) hbc' hfbc hbcColor
  by_cases hcaColor : color (edge hca') = f c
  · exact mono_from_wedge color (h0 c) (h0 a) hca'
      (hfab.trans hfbc).symm hcaColor
  have hbcA : color (edge hbc') ≠ f a :=
    fun h => hbcColor (h.trans hfab)
  have hcaA : color (edge hca') ≠ f a :=
    fun h => hcaColor (h.trans (hfab.trans hfbc))
  exact ⟨a.succ, b.succ, c.succ, hab', hbc', hca',
    other_color_unique (f a) _ _ habColor hbcA,
    other_color_unique (f a) _ _ hbcA hcaA⟩

end FolkmanComplement


/-! ## Source section: TriangleSeedPicture -/
/-!
# The fixed triangle seed for the final partite construction

The vertical graph is exactly `K₆` and its distinguished copies are all
injective maps from `Fin 3`. Their Ramsey property follows from the proved
two-colour triangle theorem. The initial disjoint picture excludes both
`K₄` and the five-vertex Folkman obstruction.
-/

namespace FolkmanComplement.Partite

abbrev Triangle : SimpleGraph (Fin 3) := ⊤
abbrev Complete6 : SimpleGraph (Fin 6) := ⊤
abbrev TriangleIndex := Fin 3 ↪ Fin 6

noncomputable instance triangleIndexFintype : Fintype TriangleIndex :=
  Fintype.ofFinite _

/-- Every injective vertex map specifies an induced triangle of `K₆`. -/
def verticalTriangles (f : TriangleIndex) : Triangle ↪g Complete6 :=
  SimpleGraph.Embedding.completeGraph f

private def tripleMap (a b c : Fin 6) (i : Fin 3) : Fin 6 :=
  if i = 0 then a else if i = 1 then b else c

private theorem finThreeCases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  decide +revert

private theorem tripleMap_injective {a b c : Fin 6}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    Function.Injective (tripleMap a b c) := by
  intro i j h
  rcases finThreeCases i with rfl | rfl | rfl <;>
    rcases finThreeCases j with rfl | rfl | rfl <;>
    simp [tripleMap, hab, hbc, hca, hab.symm, hbc.symm, hca.symm] at h ⊢

private theorem edge_symm {V : Type*} {G : SimpleGraph V}
    {a b : V} (h : G.Adj a b) : edge h.symm = edge h := by
  apply Subtype.ext
  exact Sym2.eq_swap

/-- The specific vertical family is Ramsey, with no existence input. -/
theorem verticalTriangles_ramsey :
    RamseyFamily Triangle Complete6 verticalTriangles := by
  intro color
  obtain ⟨a, b, c, hab, hbc, hca, h₁, h₂⟩ :=
    complete_six_arrows_triangle color
  let f : TriangleIndex :=
    ⟨tripleMap a b c, tripleMap_injective hab hbc hca⟩
  refine ⟨f, color (edge hab), ?_⟩
  rintro ⟨d, hd⟩
  induction d using Sym2.inductionOn with
  | hf i j =>
      rcases finThreeCases i with rfl | rfl | rfl <;>
        rcases finThreeCases j with rfl | rfl | rfl
      · exact False.elim (hd rfl)
      · change color (edge hab) = color (edge hab)
        rfl
      · change color (edge hca.symm) = color (edge hab)
        rw [edge_symm]
        exact (h₁.trans h₂).symm
      · change color (edge hab.symm) = color (edge hab)
        rw [edge_symm]
      · exact False.elim (hd rfl)
      · change color (edge hbc) = color (edge hab)
        exact h₁.symm
      · change color (edge hca) = color (edge hab)
        exact (h₁.trans h₂).symm
      · change color (edge hbc.symm) = color (edge hab)
        rw [edge_symm]
        exact h₁.symm
      · exact False.elim (hd rfl)

set_option maxRecDepth 4096 in
private theorem no_four_distinct_fin_three :
    ∀ a b c d : Fin 3,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → False := by
  intro a b c d
  rcases finThreeCases a with rfl | rfl | rfl <;>
    rcases finThreeCases b with rfl | rfl | rfl <;>
    rcases finThreeCases c with rfl | rfl | rfl <;>
    rcases finThreeCases d with rfl | rfl | rfl <;> decide

/-- The zero picture is a disjoint union of triangles, so it starts with
the two forbidden-pattern invariants required by the final construction. -/
theorem triangle_zero_good :
    K4FreeOn (Picture.zero verticalTriangles).graph Set.univ ∧
    ForbiddenFreeOn (Picture.zero verticalTriangles).graph Set.univ := by
  constructor
  · intro a b c d _ _ _ _ hab hac had hbc hbd hcd
    exact no_four_distinct_fin_three a.2 b.2 c.2 d.2
      hab.2 hac.2 had.2 hbc.2 hbd.2 hcd.2
  · intro a b c d e _ _ _ _ _ hab _ _ hac had hbc hbd hcd _ _
    have hab₂ : a.2 ≠ b.2 := by
      intro heq
      exact hab (Prod.ext (hac.1.trans hbc.1.symm) heq)
    exact no_four_distinct_fin_three a.2 b.2 c.2 d.2
      hab₂ hac.2 had.2 hbc.2 hbd.2 hcd.2

end FolkmanComplement.Partite


/-! ## Source section: FolkmanUnconditional -/
/-!
# Unconditional existence for the complement of P₂ ⊔ P₃

Only the two-colour graph partite construction needed for this particular
obstruction is formalized. All horizontal hosts are constructed from the
proved Hales–Jewett theorem. No girth Ramsey assertion is assumed.
-/

namespace FolkmanComplement

open Partite

/-- A Ramsey family of actual triangle embeddings supplies the usual
edge-colouring arrow relation. -/
theorem arrowsTriangle_of_ramseyFamily {V I : Type} {G : SimpleGraph V}
    (copies : I → (⊤ : SimpleGraph (Fin 3)) ↪g G)
    (h : RamseyFamily (⊤ : SimpleGraph (Fin 3)) G copies) :
    ArrowsTriangle G 2 := by
  intro color
  obtain ⟨i, c, hc⟩ := h color
  have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
  have h20 : (⊤ : SimpleGraph (Fin 3)).Adj 2 0 := by decide
  refine ⟨copies i 0, copies i 1, copies i 2,
    (copies i).toHom.map_adj h01, (copies i).toHom.map_adj h12,
    (copies i).toHom.map_adj h20, ?_, ?_⟩
  · exact (hc (edge h01)).trans (hc (edge h12)).symm
  · exact (hc (edge h12)).trans (hc (edge h20)).symm

/-- The finite outer construction, starting with the triangles of K₆,
produces a Ramsey family while preserving both excluded patterns. -/
theorem exists_good_triangle_picture :
    ∃ Q : Picture Triangle Complete6 verticalTriangles,
      FolkmanGood Q ∧ RamseyFamily Triangle Q.graph Q.copies := by
  exact finite_partite_construction verticalTriangles_ramsey FolkmanGood
    triangle_zero_good exists_folkman_step

/-- There exists a finite graph whose every red/blue edge colouring has a
monochromatic triangle and which has no ordinary copy of
`complement (P₂ ⊔ P₃)`. This theorem has no hypotheses. -/
theorem folkman_complement_P2_P3_exists :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      ArrowsTriangle G 2 ∧ (p2UnionP3ᶜ).Free G := by
  obtain ⟨Q, hQ, hRamsey⟩ := exists_good_triangle_picture
  exact folkmanExists_of_finite
    (arrowsTriangle_of_ramseyFamily Q.copies hRamsey)
    (forbiddenFreeOn_free hQ.2)

/-- Equivalent named Folkman-existence predicate. -/
theorem folkmanExists_two : FolkmanExists 2 :=
  folkman_complement_P2_P3_exists

/-- The corresponding edge Folkman number has a least finite order.
This asserts existence of the minimum without computing its numerical value. -/
theorem folkman_number_exists :
    ∃ N : ℕ, FolkmanOrder 2 N ∧ ∀ m : ℕ, m < N → ¬FolkmanOrder 2 m := by
  classical
  exact ⟨Nat.find folkmanExists_two, Nat.find_spec folkmanExists_two,
    fun _ hm => Nat.find_min folkmanExists_two hm⟩

end FolkmanComplement
