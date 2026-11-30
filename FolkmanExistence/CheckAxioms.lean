import FolkmanComplement

/-!
Run `lake env lean CheckAxioms.lean` after `lake build`.
The main theorems have no hypotheses. Their complete axiom dependencies
must be exactly the usual propext, Classical.choice, and Quot.sound.
-/

#check FolkmanComplement.folkman_complement_P2_P3_exists
#check FolkmanComplement.folkman_number_exists
#check FolkmanComplement.Partite.cleanBoundaryHost_nonempty

#print axioms FolkmanComplement.Partite.bipartite_partite_lemma
#print axioms FolkmanComplement.Partite.finite_partite_construction
#print axioms FolkmanComplement.Partite.cleanBoundaryHost_nonempty
#print axioms FolkmanComplement.Partite.exists_folkman_step
#print axioms FolkmanComplement.folkman_complement_P2_P3_exists
#print axioms FolkmanComplement.folkman_number_exists

-- A second presentation makes finiteness and ordinary subgraph exclusion
-- explicit at the use site; no girth Ramsey assumption can be supplied here.
example :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      FolkmanComplement.ArrowsTriangle G 2 ∧
      (FolkmanComplement.p2UnionP3ᶜ).Free G :=
  FolkmanComplement.folkman_complement_P2_P3_exists
