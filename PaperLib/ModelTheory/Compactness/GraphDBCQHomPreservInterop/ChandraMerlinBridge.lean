module

public import PaperLib.ModelTheory.FiniteModelTheory.ConjunctiveQuery
public import PaperLib.ModelTheory.FiniteModelTheory.GraphDatabase

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ULift
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FinCases

/-!
# Binary Relational Realization of Graph Databases and the Chandra–Merlin Containment Bridge

This module bridges edge-labelled directed graph databases (`ModelTheory.GraphDatabase`) with
binary relational instances (`PaperLib.RelModelTheory.RelInstance`) and conjunctive queries
(`RelModelTheory.CQ`, `RelModelTheory.BCQ`) under standard Lean axioms.

1. **Binary relational realization of graph databases**: every label alphabet `A` induces a binary
   relational signature `graphRelSignature A`, every graph database `G : GraphDatabase V A`
   realizes as a full-domain binary relational instance `graphDatabaseToRelInstance G` whose facts
   recover `G.AdjRel` and `G.adj` (`graphDatabase_asBinaryRelSignature_simp`), and the underlying
   irreflexive undirected adjacency relation `G.UndirectedAdj` realizes as
   `undirectedGraphToRelInstance G`. The construction defines exact equivalences on objects
   (`graphDatabaseEquivBinaryRelInstance`) and homomorphisms (`graphHomEquivRelInstanceHom`),
   preserving identities and composition.
2. **Chandra–Merlin canonical-database containment**: Boolean conjunctive query containment
   (`BCQContained`), finite-instance containment (`FiniteBCQContained`), bidirectional equivalence
   (`BCQEquiv`), and non-Boolean conjunctive query containment (`CQContained`) are characterized
   via homomorphisms between canonical instances (`chandraMerlin_canonicalDB_bcqContainment_iff`,
   `chandraMerlin_canonicalDB_bcqContainment_ulift_iff`,
   `chandraMerlin_canonicalDB_finiteBCQContainment_iff`, `chandraMerlin_canonicalDB_bcqEquiv_iff`,
   `chandraMerlin_canonicalDB_cqContainment_iff`), together with the graph-database specialization
   (`bcqCanonicalGraphDB`, `bcq_satisfies_graphDB_iff_nonempty_graphHom`,
   `chandraMerlin_graphDB_bcqContainment_iff`).
3. **Fixed-length path queries as chain CQs**: every nonempty label word `List.ofFn lab` compiles
   to a binary chain conjunctive query `chainPathCQ lab` (and its Boolean closure
   `chainPathBCQ lab`) whose satisfaction on `graphDatabaseToRelInstance G` agrees exactly with
   `G.PathWord` and singleton `G.PathInLang` (`graphDB_fixedLengthPath_asChainCQ`,
   `graphDB_pathInLang_singleton_asChainCQ`, `graphDB_fixedLengthPath_asChainBCQ`).
4. **Triangle query and Chandra–Merlin hierarchy witnesses**: concrete unlabelled queries
   `selfLoopBCQ`, `triangleBCQ`, `edgeBCQ` and finite graph databases `triangleGraphDB`,
   `directedPath3GraphDB` witness non-vacuity and the strict containment chain
   `selfLoopBCQ ⊂ triangleBCQ ⊂ edgeBCQ`.

## Main definitions

- Binary realization: `graphRelSignature`, `undirectedRelSignature`, `graphDatabaseToRelInstance`,
  `undirectedGraphToRelInstance`, `graphDatabaseEquivBinaryRelInstance`,
  `graphHomEquivRelInstanceHom`.
- Containment relations and canonical graph DBs: `BCQContained`, `FiniteBCQContained`, `BCQEquiv`,
  `CQContained`, `bcqCanonicalGraphDB`.
- Chain queries and concrete structures: `chainVertexTerm`, `chainStepAtom`, `chainPathCQ`,
  `chainPathBCQ`, `triangleBCQ`, `edgeBCQ`, `selfLoopBCQ`, `triangleGraphDB`,
  `directedPath3GraphDB`.

## Main results

- `graphDatabase_asBinaryRelSignature_simp`, `graphHomEquivRelInstanceHom_id`,
  `graphHomEquivRelInstanceHom_comp`, `graphHom_nonempty_iff_relInstanceHom_nonempty`.
- `chandraMerlin_canonicalDB_bcqContainment_iff`,
  `chandraMerlin_canonicalDB_bcqContainment_ulift_iff`,
  `chandraMerlin_canonicalDB_finiteBCQContainment_iff`, `chandraMerlin_canonicalDB_bcqEquiv_iff`,
  `chandraMerlin_canonicalDB_cqContainment_iff`,
  `bcq_satisfies_graphDB_iff_nonempty_graphHom`, `chandraMerlin_graphDB_bcqContainment_iff`.
- `graphDB_fixedLengthPath_asChainCQ`, `graphDB_pathInLang_singleton_asChainCQ`,
  `graphDB_fixedLengthPath_asChainBCQ`.

## References

- A. K. Chandra and P. M. Merlin, *Optimal implementation of conjunctive queries in relational
  data bases*, STOC 1977, pp. 77–90.
- A. Atserias, A. Dawar, and P. G. Kolaitis, *On preservation under homomorphisms and unions of
  conjunctive queries*, J. ACM **53** (2006), DOI `10.1145/1131342.1131344`.
- L. Libkin, *Elements of Finite Model Theory*, Springer-Verlag, Berlin, 2004,
  DOI `10.1007/978-3-662-07003-1`.
- W. Hodges, *Model Theory*, Cambridge University Press, 1993,
  DOI `10.1017/cbo9780511551574`.
-/

namespace PaperLib.ModelTheory.RelDBConjQueryInterop

public section

open _root_.ModelTheory _root_.RelModelTheory PaperLib.RelModelTheory

universe u v w w₀ w₁ w₂

/-! ### Section 1: Realizing Graph Databases as Binary Relational Instances -/

section BinaryRealization

/-- The binary relational signature whose predicate symbols are the edge labels in `A`, each of
arity `2`. -/
@[expose]
def graphRelSignature (A : Type u) : RelSignature.{u} where
  Pred := A
  arity := fun _ ↦ 2

/-- Definitional unfolding of `graphRelSignature`. -/
theorem graphRelSignature_def (A : Type u) :
    graphRelSignature A = ⟨A, fun _ ↦ 2⟩ := rfl

/-- Every predicate symbol of `graphRelSignature A` has arity `2`. -/
@[simp]
theorem graphRelSignature_arity (A : Type u) (a : A) :
    (graphRelSignature A).arity a = 2 := rfl

/-- The graph-database signature `graphRelSignature A` is binary. -/
theorem graphRelSignature_isBinary (A : Type u) :
    (graphRelSignature A).IsBinary := by
  rw [RelSignature.isBinary_iff]; intro _; exact le_rfl

/-- The maximum signature arity of `graphRelSignature A` is at most `2`. -/
theorem graphRelSignature_sigArity_le_two (A : Type u) :
    (graphRelSignature A).sigArity ≤ 2 :=
  (graphRelSignature_isBinary A).sigArity_le_two

/-- When the label alphabet `A` is nonempty, `graphRelSignature A` has signature arity `2`. -/
theorem graphRelSignature_sigArity_eq_two (A : Type u) [Nonempty A] :
    (graphRelSignature A).sigArity = 2 := by
  rw [RelSignature.sigArity_def]
  have hrange : Set.range (graphRelSignature A).arity = {2} := by
    ext n
    constructor
    · rintro ⟨a, rfl⟩
      rfl
    · rintro rfl
      obtain ⟨a⟩ := ‹Nonempty A›
      exact ⟨a, rfl⟩
  rw [hrange, csSup_singleton]

/-- The single-predicate binary relational signature used to represent unlabelled undirected
adjacency relations. -/
@[expose]
def undirectedRelSignature : RelSignature.{0} where
  Pred := Unit
  arity := fun _ ↦ 2

/-- Definitional unfolding of `undirectedRelSignature`. -/
theorem undirectedRelSignature_def :
    undirectedRelSignature = ⟨Unit, fun _ ↦ 2⟩ := rfl

/-- The unique predicate symbol of `undirectedRelSignature` has arity `2`. -/
@[simp]
theorem undirectedRelSignature_arity (u : Unit) :
    undirectedRelSignature.arity u = 2 := rfl

/-- The undirected binary signature `undirectedRelSignature` is binary. -/
theorem undirectedRelSignature_isBinary :
    undirectedRelSignature.IsBinary := by
  rw [RelSignature.isBinary_iff]; intro _; exact le_rfl

/-- The signature arity of `undirectedRelSignature` equals `2`. -/
theorem undirectedRelSignature_sigArity_eq_two :
    undirectedRelSignature.sigArity = 2 := by
  rw [RelSignature.sigArity_def]
  have hrange : Set.range undirectedRelSignature.arity = {2} := by
    ext n
    constructor
    · rintro ⟨_, rfl⟩
      rfl
    · rintro rfl
      exact ⟨(), rfl⟩
  rw [hrange, csSup_singleton]

/-- Realization of an edge-labelled directed graph database `G : GraphDatabase V A` as a
full-domain binary relational instance over `graphRelSignature A` with no constants and vertex
nulls `V`. -/
@[expose]
def graphDatabaseToRelInstance {V : Type u} {A : Type v}
    (G : GraphDatabase V A) : RelInstance (graphRelSignature A) Empty V where
  facts :=
    { a | G.AdjRel a.pred
        (Sum.elim Empty.elim id (a.args (0 : Fin 2)))
        (Sum.elim Empty.elim id (a.args (1 : Fin 2))) }
  domain := Set.univ
  mem_domain_of_mem_facts := fun _ _ ↦ Set.mem_univ _

/-- Definitional unfolding of `graphDatabaseToRelInstance`. -/
theorem graphDatabaseToRelInstance_def {V : Type u} {A : Type v}
    (G : GraphDatabase V A) :
    graphDatabaseToRelInstance G =
      ⟨{ a | G.AdjRel a.pred
          (Sum.elim Empty.elim id (a.args (0 : Fin 2)))
          (Sum.elim Empty.elim id (a.args (1 : Fin 2))) },
        Set.univ, fun _ _ ↦ Set.mem_univ _⟩ := by rfl

/-- The active domain of `graphDatabaseToRelInstance G` is `Set.univ`. -/
@[simp]
theorem graphDatabaseToRelInstance_domain {V : Type u} {A : Type v}
    (G : GraphDatabase V A) :
    (graphDatabaseToRelInstance G).domain = Set.univ := by rfl

/-- General fact-membership characterization for `graphDatabaseToRelInstance G`. -/
theorem mem_graphDatabaseToRelInstance_facts_iff {V : Type u} {A : Type v}
    (G : GraphDatabase V A) (a : RelAtom (graphRelSignature A) (Empty ⊕ V)) :
    a ∈ (graphDatabaseToRelInstance G).facts ↔
      G.AdjRel a.pred
        (Sum.elim Empty.elim id (a.args (0 : Fin 2)))
        (Sum.elim Empty.elim id (a.args (1 : Fin 2))) := by
  rfl

/-- Direct adjacency characterization of fact membership in `graphDatabaseToRelInstance G`. -/
theorem mem_graphDatabaseToRelInstance_facts_adj_iff {V : Type u} {A : Type v}
    (G : GraphDatabase V A) (a : RelAtom (graphRelSignature A) (Empty ⊕ V)) :
    a ∈ (graphDatabaseToRelInstance G).facts ↔
      G.adj (Sum.elim Empty.elim id (a.args (0 : Fin 2))) (a.pred : A)
        (Sum.elim Empty.elim id (a.args (1 : Fin 2))) :=
  (mem_graphDatabaseToRelInstance_facts_iff G a).trans (G.adjRel_apply (a.pred : A) _ _)

/-- Fact membership in `graphDatabaseToRelInstance G` for a binary atom `⟨a, ![.inr x, .inr y]⟩`
agrees with `G.AdjRel a x y`. -/
theorem mem_graphDatabaseToRelInstance_facts_adjRel_iff {V : Type u} {A : Type v}
    (G : GraphDatabase V A) (a : A) (x y : V) :
    (⟨a, ![Sum.inr x, Sum.inr y]⟩ :
        RelAtom (graphRelSignature A) (Empty ⊕ V)) ∈
        (graphDatabaseToRelInstance G).facts ↔
      G.AdjRel a x y := by
  rfl

/-- Simplification of fact membership in `graphDatabaseToRelInstance G` directly to `G.adj x a y`.
-/
@[simp]
theorem graphDatabase_asBinaryRelSignature_simp {V : Type u} {A : Type v}
    (G : GraphDatabase V A) (a : A) (x y : V) :
    (⟨a, ![Sum.inr x, Sum.inr y]⟩ :
        RelAtom (graphRelSignature A) (Empty ⊕ V)) ∈
        (graphDatabaseToRelInstance G).facts ↔
      G.adj x a y := by
  rw [mem_graphDatabaseToRelInstance_facts_adjRel_iff, G.adjRel_apply]

/-- Realization of the underlying irreflexive undirected adjacency relation `G.UndirectedAdj` as a
full-domain binary relational instance over `undirectedRelSignature`. -/
def undirectedGraphToRelInstance {V : Type u} {A : Type v}
    (G : GraphDatabase V A) : RelInstance undirectedRelSignature Empty V where
  facts :=
    { a | G.UndirectedAdj
        (Sum.elim Empty.elim id (a.args (0 : Fin 2)))
        (Sum.elim Empty.elim id (a.args (1 : Fin 2))) }
  domain := Set.univ
  mem_domain_of_mem_facts := fun _ _ ↦ Set.mem_univ _

/-- Definitional unfolding of `undirectedGraphToRelInstance`. -/
theorem undirectedGraphToRelInstance_def {V : Type u} {A : Type v}
    (G : GraphDatabase V A) :
    undirectedGraphToRelInstance G =
      ⟨{ a | G.UndirectedAdj
          (Sum.elim Empty.elim id (a.args (0 : Fin 2)))
          (Sum.elim Empty.elim id (a.args (1 : Fin 2))) },
        Set.univ, fun _ _ ↦ Set.mem_univ _⟩ := by rfl

/-- The domain of `undirectedGraphToRelInstance G` is `Set.univ`. -/
@[simp]
theorem undirectedGraphToRelInstance_domain {V : Type u} {A : Type v}
    (G : GraphDatabase V A) :
    (undirectedGraphToRelInstance G).domain = Set.univ := by rfl

/-- Fact membership in `undirectedGraphToRelInstance G` in terms of `G.UndirectedAdj`. -/
theorem mem_undirectedGraphToRelInstance_facts_undirectedAdj_iff {V : Type u} {A : Type v}
    (G : GraphDatabase V A) (x y : V) :
    (⟨(), ![Sum.inr x, Sum.inr y]⟩ :
        RelAtom undirectedRelSignature (Empty ⊕ V)) ∈
        (undirectedGraphToRelInstance G).facts ↔
      G.UndirectedAdj x y := by
  rfl

/-- Simplified fact membership in `undirectedGraphToRelInstance G`. -/
theorem mem_undirectedGraphToRelInstance_facts_iff {V : Type u} {A : Type v}
    (G : GraphDatabase V A) (x y : V) :
    (⟨(), ![Sum.inr x, Sum.inr y]⟩ :
        RelAtom undirectedRelSignature (Empty ⊕ V)) ∈
        (undirectedGraphToRelInstance G).facts ↔
      x ≠ y ∧ ∃ a : A, G.adj x a y ∨ G.adj y a x := by
  rw [mem_undirectedGraphToRelInstance_facts_undirectedAdj_iff, G.undirectedAdj_iff]

/-- Facts of `undirectedGraphToRelInstance G` are symmetric in their two arguments. -/
theorem undirectedGraphToRelInstance_facts_symm {V : Type u} {A : Type v}
    (G : GraphDatabase V A) {x y : V}
    (h : (⟨(), ![Sum.inr x, Sum.inr y]⟩ :
        RelAtom undirectedRelSignature (Empty ⊕ V)) ∈
        (undirectedGraphToRelInstance G).facts) :
    (⟨(), ![Sum.inr y, Sum.inr x]⟩ :
        RelAtom undirectedRelSignature (Empty ⊕ V)) ∈
        (undirectedGraphToRelInstance G).facts :=
  (G.undirectedAdj_symm).symm _ _ h

/-- Facts of `undirectedGraphToRelInstance G` contain no self-loops. -/
theorem undirectedGraphToRelInstance_facts_irrefl {V : Type u} {A : Type v}
    (G : GraphDatabase V A) (x : V) :
    (⟨(), ![Sum.inr x, Sum.inr x]⟩ :
        RelAtom undirectedRelSignature (Empty ⊕ V)) ∉
        (undirectedGraphToRelInstance G).facts :=
  (G.undirectedAdj_irrefl).irrefl x

private theorem relAtom_binary_eq_vec {V : Type u} {A : Type v}
    (a : RelAtom (graphRelSignature A) (Empty ⊕ V)) :
    a = ⟨a.pred, ![Sum.inr (Sum.elim Empty.elim id (a.args (0 : Fin 2))),
      Sum.inr (Sum.elim Empty.elim id (a.args (1 : Fin 2)))]⟩ := by
  refine RelAtom.ext rfl (heq_of_eq (funext fun i ↦ ?_))
  change Fin 2 at i
  fin_cases i
  · cases h : a.args (0 : Fin 2) with
    | inl e => exact e.elim
    | inr v => simp [h]
  · cases h : a.args (1 : Fin 2) with
    | inl e => exact e.elim
    | inr v => simp [h]

/-- Exact equivalence between edge-labelled graph databases `GraphDatabase V A` and full-domain
binary relational instances over `graphRelSignature A` with empty constant set. -/
def graphDatabaseEquivBinaryRelInstance (V : Type u) (A : Type v) :
    GraphDatabase V A ≃
      { I : RelInstance (graphRelSignature A) Empty V // I.domain = Set.univ } where
  toFun G := ⟨graphDatabaseToRelInstance G, rfl⟩
  invFun I :=
    { adj := fun x a y ↦
        (⟨a, ![Sum.inr x, Sum.inr y]⟩ :
          RelAtom (graphRelSignature A) (Empty ⊕ V)) ∈ I.1.facts }
  left_inv G := by
    ext x a y
    exact graphDatabase_asBinaryRelSignature_simp G a x y
  right_inv I := by
    apply Subtype.ext
    rcases I with ⟨I, hdom⟩
    ext a
    · rw [mem_graphDatabaseToRelInstance_facts_adj_iff]
      constructor
      · intro ha
        rw [relAtom_binary_eq_vec a]
        exact ha
      · intro ha
        change (⟨(a.pred : A), ![Sum.inr (Sum.elim Empty.elim id (a.args (0 : Fin 2))),
            Sum.inr (Sum.elim Empty.elim id (a.args (1 : Fin 2)))]⟩ :
            RelAtom (graphRelSignature A) (Empty ⊕ V)) ∈ I.facts
        rwa [← relAtom_binary_eq_vec a]
    · simp [hdom]

/-- Evaluation of `graphDatabaseEquivBinaryRelInstance` on a graph database. -/
@[simp]
theorem graphDatabaseEquivBinaryRelInstance_apply {V : Type u} {A : Type v}
    (G : GraphDatabase V A) :
    (graphDatabaseEquivBinaryRelInstance V A G).1 = graphDatabaseToRelInstance G := by rfl

/-- Adjacency predicate recovered by the inverse of `graphDatabaseEquivBinaryRelInstance`. -/
@[simp]
theorem graphDatabaseEquivBinaryRelInstance_symm_apply_adj {V : Type u} {A : Type v}
    (I : { I : RelInstance (graphRelSignature A) Empty V // I.domain = Set.univ })
    (x : V) (a : A) (y : V) :
    ((graphDatabaseEquivBinaryRelInstance V A).symm I).adj x a y ↔
      (⟨a, ![Sum.inr x, Sum.inr y]⟩ :
        RelAtom (graphRelSignature A) (Empty ⊕ V)) ∈ I.1.facts := by
  rfl

/-- Functorial equivalence between graph-database homomorphisms `G.Hom H` and relational-instance
homomorphisms `(graphDatabaseToRelInstance G).Hom (graphDatabaseToRelInstance H)`. -/
def graphHomEquivRelInstanceHom {V : Type u} {W : Type w} {A : Type v}
    (G : GraphDatabase V A) (H : GraphDatabase W A) :
    G.Hom H ≃ (graphDatabaseToRelInstance G).Hom (graphDatabaseToRelInstance H) where
  toFun f :=
    { toFun := fun t ↦ ⟨Sum.inr (f (Sum.elim Empty.elim id t.1)), Set.mem_univ _⟩
      map_const := fun c _ ↦ c.elim
      map_fact := fun {a} ha ↦
        (H.adjRel_apply _ _ _).mpr (f.map_adj ((G.adjRel_apply _ _ _).mp ha)) }
  invFun φ :=
    { toFun := fun x ↦ Sum.elim Empty.elim id (φ ⟨Sum.inr x, Set.mem_univ _⟩).1
      map_adj' := fun {x a y} hxy ↦ by
        have hfact :
            (⟨a, ![Sum.inr x, Sum.inr y]⟩ :
              RelAtom (graphRelSignature A) (Empty ⊕ V)) ∈
              (graphDatabaseToRelInstance G).facts :=
          (graphDatabase_asBinaryRelSignature_simp G a x y).mpr hxy
        exact (H.adjRel_apply a _ _).mp (φ.map_fact hfact) }
  left_inv f := by ext x; rfl
  right_inv φ := by
    ext ⟨t, ht⟩
    cases t with
    | inl c => exact c.elim
    | inr x =>
      cases h : (φ ⟨Sum.inr x, Set.mem_univ _⟩).1 with
      | inl c => exact c.elim
      | inr y =>
        change Sum.inr (Sum.elim Empty.elim id (φ ⟨Sum.inr x, Set.mem_univ _⟩).1) = Sum.inr y
        rw [h]
        rfl

/-- Action of `graphHomEquivRelInstanceHom` on a vertex term `Sum.inr x`. -/
@[simp]
theorem graphHomEquivRelInstanceHom_apply {V : Type u} {W : Type w} {A : Type v}
    (G : GraphDatabase V A) (H : GraphDatabase W A) (f : G.Hom H) (x : V)
    (hx : Sum.inr x ∈ (graphDatabaseToRelInstance G).domain) :
    (graphHomEquivRelInstanceHom G H f ⟨Sum.inr x, hx⟩).1 = Sum.inr (f x) := by rfl

/-- Action of the inverse of `graphHomEquivRelInstanceHom` on a vertex `x`. -/
@[simp]
theorem graphHomEquivRelInstanceHom_symm_apply {V : Type u} {W : Type w} {A : Type v}
    (G : GraphDatabase V A) (H : GraphDatabase W A)
    (φ : (graphDatabaseToRelInstance G).Hom (graphDatabaseToRelInstance H)) (x : V) :
    (graphHomEquivRelInstanceHom G H).symm φ x =
      Sum.elim Empty.elim id (φ ⟨Sum.inr x, Set.mem_univ _⟩).1 := by rfl

/-- `graphHomEquivRelInstanceHom` preserves identity homomorphisms. -/
theorem graphHomEquivRelInstanceHom_id {V : Type u} {A : Type v}
    (G : GraphDatabase V A) :
    graphHomEquivRelInstanceHom G G (GraphDatabase.Hom.id G) =
      RelInstance.Hom.id (graphDatabaseToRelInstance G) := by
  ext ⟨t, ht⟩
  cases t with
  | inl c => exact c.elim
  | inr x => simp [RelInstance.Hom.id_apply, GraphDatabase.Hom.id_apply]

/-- `graphHomEquivRelInstanceHom` preserves composition of homomorphisms. -/
theorem graphHomEquivRelInstanceHom_comp {V : Type u} {W : Type w₁} {Z : Type w₂} {A : Type v}
    {G : GraphDatabase V A} {H : GraphDatabase W A} {K : GraphDatabase Z A}
    (g : H.Hom K) (f : G.Hom H) :
    graphHomEquivRelInstanceHom G K (g.comp f) =
      (graphHomEquivRelInstanceHom H K g).comp (graphHomEquivRelInstanceHom G H f) := by
  ext ⟨t, ht⟩
  cases t with
  | inl c => exact c.elim
  | inr x =>
    have h1 :
        graphHomEquivRelInstanceHom G H f ⟨Sum.inr x, ht⟩ =
          ⟨Sum.inr (f x), Set.mem_univ _⟩ :=
      Subtype.ext (graphHomEquivRelInstanceHom_apply G H f x ht)
    have h2 :
        (graphHomEquivRelInstanceHom H K g ⟨Sum.inr (f x), Set.mem_univ _⟩).1 =
          Sum.inr (g (f x)) :=
      graphHomEquivRelInstanceHom_apply H K g (f x) (Set.mem_univ _)
    change (graphHomEquivRelInstanceHom G K (g.comp f) ⟨Sum.inr x, ht⟩).1 =
      ((graphHomEquivRelInstanceHom H K g).comp
        (graphHomEquivRelInstanceHom G H f) ⟨Sum.inr x, ht⟩).1
    rw [graphHomEquivRelInstanceHom_apply, GraphDatabase.Hom.comp_apply,
      RelInstance.Hom.comp_apply, h1]
    exact h2.symm

/-- Existence of a graph-database homomorphism agrees with existence of a relational-instance
homomorphism between the binary realizations. -/
theorem graphHom_nonempty_iff_relInstanceHom_nonempty {V : Type u} {W : Type w} {A : Type v}
    (G : GraphDatabase V A) (H : GraphDatabase W A) :
    Nonempty (G.Hom H) ↔
      Nonempty ((graphDatabaseToRelInstance G).Hom (graphDatabaseToRelInstance H)) :=
  (graphHomEquivRelInstanceHom G H).nonempty_congr

end BinaryRealization

/-! ### Section 2: Chandra–Merlin Canonical-Database Containment Theorem -/

section ChandraMerlin

/-- Semantic containment of Boolean conjunctive queries over all relational instances with null
type in universe `w`: every instance satisfying `q₁` also satisfies `q₂`. -/
def BCQContained.{u', v', w₁', w₂', w'} {sig : RelSignature.{u'}} {C : Type v'}
    {E₁ : Type w₁'} {E₂ : Type w₂'}
    (q₁ : BCQ sig C E₁) (q₂ : BCQ sig C E₂) : Prop :=
  ∀ (N : Type w') (I : RelInstance sig C N),
    q₁.Satisfies I Empty.elim → q₂.Satisfies I Empty.elim

/-- Definitional unfolding of `BCQContained`. -/
theorem bcqContained_def.{u', v', w₁', w₂', w'} {sig : RelSignature.{u'}} {C : Type v'}
    {E₁ : Type w₁'} {E₂ : Type w₂'}
    (q₁ : BCQ sig C E₁) (q₂ : BCQ sig C E₂) :
    BCQContained.{u', v', w₁', w₂', w'} q₁ q₂ =
      ∀ (N : Type w') (I : RelInstance sig C N),
        q₁.Satisfies I Empty.elim → q₂.Satisfies I Empty.elim := by rfl

/-- Characterization of `BCQContained`. -/
theorem bcqContained_iff.{u', v', w₁', w₂', w'} {sig : RelSignature.{u'}} {C : Type v'}
    {E₁ : Type w₁'} {E₂ : Type w₂'}
    (q₁ : BCQ sig C E₁) (q₂ : BCQ sig C E₂) :
    BCQContained.{u', v', w₁', w₂', w'} q₁ q₂ ↔
      ∀ (N : Type w') (I : RelInstance sig C N),
        q₁.Satisfies I Empty.elim → q₂.Satisfies I Empty.elim := by rfl

/-- Reflexivity of `BCQContained`. -/
theorem BCQContained.refl.{u', v', w₁', w'} {sig : RelSignature.{u'}} {C : Type v'}
    {E : Type w₁'} (q : BCQ sig C E) :
    BCQContained.{u', v', w₁', w₁', w'} q q :=
  fun _ _ h ↦ h

/-- Transitivity of `BCQContained`. -/
theorem BCQContained.trans.{u', v', w₁', w₂', w₃', w'} {sig : RelSignature.{u'}} {C : Type v'}
    {E₁ : Type w₁'} {E₂ : Type w₂'} {E₃ : Type w₃'}
    {q₁ : BCQ sig C E₁} {q₂ : BCQ sig C E₂} {q₃ : BCQ sig C E₃}
    (h₁₂ : BCQContained.{u', v', w₁', w₂', w'} q₁ q₂)
    (h₂₃ : BCQContained.{u', v', w₂', w₃', w'} q₂ q₃) :
    BCQContained.{u', v', w₁', w₃', w'} q₁ q₃ :=
  fun N I h₁ ↦ h₂₃ N I (h₁₂ N I h₁)

/-- Finite-instance semantic containment of Boolean conjunctive queries: every finite relational
instance with null type in universe `w` satisfying `q₁` also satisfies `q₂`. -/
def FiniteBCQContained.{u', v', w₁', w₂', w'} {sig : RelSignature.{u'}} {C : Type v'}
    {E₁ : Type w₁'} {E₂ : Type w₂'}
    (q₁ : BCQ sig C E₁) (q₂ : BCQ sig C E₂) : Prop :=
  ∀ (N : Type w') (I : RelInstance sig C N),
    I.IsFinite → q₁.Satisfies I Empty.elim → q₂.Satisfies I Empty.elim

/-- Definitional unfolding of `FiniteBCQContained`. -/
theorem finiteBCQContained_def.{u', v', w₁', w₂', w'} {sig : RelSignature.{u'}} {C : Type v'}
    {E₁ : Type w₁'} {E₂ : Type w₂'}
    (q₁ : BCQ sig C E₁) (q₂ : BCQ sig C E₂) :
    FiniteBCQContained.{u', v', w₁', w₂', w'} q₁ q₂ =
      ∀ (N : Type w') (I : RelInstance sig C N),
        I.IsFinite → q₁.Satisfies I Empty.elim → q₂.Satisfies I Empty.elim := by rfl

/-- Characterization of `FiniteBCQContained`. -/
theorem finiteBCQContained_iff.{u', v', w₁', w₂', w'} {sig : RelSignature.{u'}} {C : Type v'}
    {E₁ : Type w₁'} {E₂ : Type w₂'}
    (q₁ : BCQ sig C E₁) (q₂ : BCQ sig C E₂) :
    FiniteBCQContained.{u', v', w₁', w₂', w'} q₁ q₂ ↔
      ∀ (N : Type w') (I : RelInstance sig C N),
        I.IsFinite → q₁.Satisfies I Empty.elim → q₂.Satisfies I Empty.elim := by rfl

/-- Bidirectional semantic equivalence of Boolean conjunctive queries over null universe `w`. -/
def BCQEquiv.{u', v', w₁', w₂', w'} {sig : RelSignature.{u'}} {C : Type v'}
    {E₁ : Type w₁'} {E₂ : Type w₂'}
    (q₁ : BCQ sig C E₁) (q₂ : BCQ sig C E₂) : Prop :=
  BCQContained.{u', v', w₁', w₂', w'} q₁ q₂ ∧
    BCQContained.{u', v', w₂', w₁', w'} q₂ q₁

/-- Definitional unfolding of `BCQEquiv`. -/
theorem bcqEquiv_def.{u', v', w₁', w₂', w'} {sig : RelSignature.{u'}} {C : Type v'}
    {E₁ : Type w₁'} {E₂ : Type w₂'}
    (q₁ : BCQ sig C E₁) (q₂ : BCQ sig C E₂) :
    BCQEquiv.{u', v', w₁', w₂', w'} q₁ q₂ =
      (BCQContained.{u', v', w₁', w₂', w'} q₁ q₂ ∧
        BCQContained.{u', v', w₂', w₁', w'} q₂ q₁) := by rfl

/-- Characterization of `BCQEquiv`. -/
theorem bcqEquiv_iff.{u', v', w₁', w₂', w'} {sig : RelSignature.{u'}} {C : Type v'}
    {E₁ : Type w₁'} {E₂ : Type w₂'}
    (q₁ : BCQ sig C E₁) (q₂ : BCQ sig C E₂) :
    BCQEquiv.{u', v', w₁', w₂', w'} q₁ q₂ ↔
      BCQContained.{u', v', w₁', w₂', w'} q₁ q₂ ∧
        BCQContained.{u', v', w₂', w₁', w'} q₂ q₁ := by rfl

/-- Reflexivity of `BCQEquiv`. -/
theorem BCQEquiv.refl.{u', v', w₁', w'} {sig : RelSignature.{u'}} {C : Type v'}
    {E : Type w₁'} (q : BCQ sig C E) :
    BCQEquiv.{u', v', w₁', w₁', w'} q q :=
  ⟨BCQContained.refl q, BCQContained.refl q⟩

/-- Symmetry of `BCQEquiv`. -/
theorem BCQEquiv.symm.{u', v', w₁', w₂', w'} {sig : RelSignature.{u'}} {C : Type v'}
    {E₁ : Type w₁'} {E₂ : Type w₂'}
    {q₁ : BCQ sig C E₁} {q₂ : BCQ sig C E₂}
    (h : BCQEquiv.{u', v', w₁', w₂', w'} q₁ q₂) :
    BCQEquiv.{u', v', w₂', w₁', w'} q₂ q₁ :=
  ⟨h.2, h.1⟩

/-- Transitivity of `BCQEquiv`. -/
theorem BCQEquiv.trans.{u', v', w₁', w₂', w₃', w'} {sig : RelSignature.{u'}} {C : Type v'}
    {E₁ : Type w₁'} {E₂ : Type w₂'} {E₃ : Type w₃'}
    {q₁ : BCQ sig C E₁} {q₂ : BCQ sig C E₂} {q₃ : BCQ sig C E₃}
    (h₁₂ : BCQEquiv.{u', v', w₁', w₂', w'} q₁ q₂)
    (h₂₃ : BCQEquiv.{u', v', w₂', w₃', w'} q₂ q₃) :
    BCQEquiv.{u', v', w₁', w₃', w'} q₁ q₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

private theorem bcq_self_satisfies_empty {sig : RelSignature.{u}} {C : Type v} {E : Type w}
    (q : BCQ sig C E) :
    q.Satisfies q.toCanonicalInstance Empty.elim := by
  have hfn :
      (fun f : Empty ↦
          (⟨Sum.inr (Sum.inl f), q.sum_inr_mem_toCanonicalInstance_domain (Sum.inl f)⟩ :
            q.toCanonicalInstance.domain)) = Empty.elim :=
    funext fun f ↦ f.elim
  exact hfn ▸ q.self_satisfies_toCanonicalInstance

private def uliftTermMap.{v', w₁', w'} {C : Type v'} {N : Type w₁'} :
    C ⊕ N → C ⊕ ULift.{w'} N :=
  Sum.map id ULift.up

private def uliftTermInv.{v', w₁', w'} {C : Type v'} {N : Type w₁'} :
    C ⊕ ULift.{w'} N → C ⊕ N :=
  Sum.map id ULift.down

private def uliftRelInstance.{u', v', w₁', w'} {sig : RelSignature.{u'}} {C : Type v'}
    {N : Type w₁'} (I : RelInstance sig C N) : RelInstance sig C (ULift.{w'} N) where
  facts := RelAtom.map uliftTermMap '' I.facts
  domain := uliftTermMap '' I.domain
  mem_domain_of_mem_facts := by
    rintro _ ⟨a, ha, rfl⟩ i
    exact ⟨a.args i, I.mem_domain_of_mem_facts ha i, rfl⟩

private def uliftRelInstanceIso.{u', v', w₁', w'} {sig : RelSignature.{u'}} {C : Type v'}
    {N : Type w₁'} (I : RelInstance sig C N) :
    I.Iso (uliftRelInstance.{u', v', w₁', w'} I) :=
  RelInstance.Iso.ofTotal uliftTermMap uliftTermInv
    (fun ht ↦ ⟨_, ht, rfl⟩)
    (by
      rintro _ ⟨t, ht, rfl⟩
      cases t with
      | inl c => exact ht
      | inr n => exact ht)
    (fun {t} _ ↦ by
      cases t with
      | inl c => rfl
      | inr n => rfl)
    (fun {t} _ ↦ by
      cases t with
      | inl c => rfl
      | inr n => rfl)
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun {a} ha ↦ ⟨a, ha, rfl⟩)
    (by
      rintro _ ⟨a, ha, rfl⟩
      have hcomp : (a.map uliftTermMap).map uliftTermInv = a := by
        rw [← RelAtom.map_comp]
        have hid : uliftTermInv ∘ uliftTermMap = (id : C ⊕ N → C ⊕ N) := by
          funext t
          cases t <;> rfl
        rw [hid, RelAtom.map_id]
      rwa [hcomp])

/-- **Chandra–Merlin Canonical-Database Containment Theorem (BCQ)**: a Boolean conjunctive query
`q₁` is semantically contained in `q₂` across all relational instances in the null universe of
`q₁` if and only if there exists a homomorphism from the canonical instance of `q₂` to the
canonical instance of `q₁`. -/
theorem chandraMerlin_canonicalDB_bcqContainment_iff.{u', v', w', w₂'}
    {sig : RelSignature.{u'}} {C : Type v'} {E₁ : Type w'} {E₂ : Type w₂'}
    (q₁ : BCQ sig C E₁) (q₂ : BCQ sig C E₂) :
    BCQContained.{u', v', w', w₂', w'} q₁ q₂ ↔
      Nonempty (q₂.toCanonicalInstance.Hom q₁.toCanonicalInstance) := by
  constructor
  · intro hcont
    have hsat₂ : q₂.Satisfies q₁.toCanonicalInstance Empty.elim :=
      hcont (Empty ⊕ E₁) q₁.toCanonicalInstance (bcq_self_satisfies_empty q₁)
    exact (BCQ.satisfies_iff_nonempty_hom q₂ q₁.toCanonicalInstance).mp hsat₂
  · rintro ⟨φ⟩ N I hsat₁
    obtain ⟨ψ⟩ := BCQ.hom_of_satisfies q₁ I hsat₁
    exact BCQ.satisfies_of_hom (ψ.comp φ)

/-- Cross-universe Chandra–Merlin containment theorem: lifting the test-instance null universe to
`max w₁ w` via `ULift` and `RelInstance.Iso` yields the exact same canonical-homomorphism
characterization. -/
theorem chandraMerlin_canonicalDB_bcqContainment_ulift_iff.{u', v', w₁', w₂', w'}
    {sig : RelSignature.{u'}} {C : Type v'} {E₁ : Type w₁'} {E₂ : Type w₂'}
    (q₁ : BCQ sig C E₁) (q₂ : BCQ sig C E₂) :
    BCQContained.{u', v', w₁', w₂', max w₁' w'} q₁ q₂ ↔
      Nonempty (q₂.toCanonicalInstance.Hom q₁.toCanonicalInstance) := by
  constructor
  · intro hcont
    let I := uliftRelInstance.{u', v', w₁', w'} q₁.toCanonicalInstance
    let e := uliftRelInstanceIso.{u', v', w₁', w'} q₁.toCanonicalInstance
    have hsat₁ : q₁.Satisfies I Empty.elim := BCQ.satisfies_of_hom e.toHom
    have hsat₂ : q₂.Satisfies I Empty.elim :=
      hcont (ULift.{w'} (Empty ⊕ E₁)) I hsat₁
    obtain ⟨ψ⟩ := BCQ.hom_of_satisfies q₂ I hsat₂
    exact ⟨e.invHom.comp ψ⟩
  · rintro ⟨φ⟩ N I hsat₁
    obtain ⟨ψ⟩ := BCQ.hom_of_satisfies q₁ I hsat₁
    exact BCQ.satisfies_of_hom (ψ.comp φ)

/-- Finite-instance Chandra–Merlin theorem: whenever the existential variable type `E₁` of `q₁`
is finite, finite-instance containment `FiniteBCQContained q₁ q₂` is equivalent to the existence of
a homomorphism `q₂.toCanonicalInstance.Hom q₁.toCanonicalInstance`. -/
theorem chandraMerlin_canonicalDB_finiteBCQContainment_iff.{u', v', w', w₂'}
    {sig : RelSignature.{u'}} {C : Type v'} {E₁ : Type w'} {E₂ : Type w₂'}
    [Finite E₁] (q₁ : BCQ sig C E₁) (q₂ : BCQ sig C E₂) :
    FiniteBCQContained.{u', v', w', w₂', w'} q₁ q₂ ↔
      Nonempty (q₂.toCanonicalInstance.Hom q₁.toCanonicalInstance) := by
  constructor
  · intro hcont
    have hfin : q₁.toCanonicalInstance.IsFinite := q₁.toCanonicalInstance_isFinite
    have hsat₂ : q₂.Satisfies q₁.toCanonicalInstance Empty.elim :=
      hcont (Empty ⊕ E₁) q₁.toCanonicalInstance hfin (bcq_self_satisfies_empty q₁)
    exact (BCQ.satisfies_iff_nonempty_hom q₂ q₁.toCanonicalInstance).mp hsat₂
  · rintro ⟨φ⟩ N I _ hsat₁
    obtain ⟨ψ⟩ := BCQ.hom_of_satisfies q₁ I hsat₁
    exact BCQ.satisfies_of_hom (ψ.comp φ)

/-- For finite `E₁`, BCQ containment over finite relational instances coincides with BCQ
containment over all relational instances. -/
theorem finiteBCQContained_iff_bcqContained.{u', v', w', w₂'}
    {sig : RelSignature.{u'}} {C : Type v'} {E₁ : Type w'} {E₂ : Type w₂'}
    [Finite E₁] (q₁ : BCQ sig C E₁) (q₂ : BCQ sig C E₂) :
    FiniteBCQContained.{u', v', w', w₂', w'} q₁ q₂ ↔
      BCQContained.{u', v', w', w₂', w'} q₁ q₂ :=
  (chandraMerlin_canonicalDB_finiteBCQContainment_iff q₁ q₂).trans
    (chandraMerlin_canonicalDB_bcqContainment_iff q₁ q₂).symm

/-- **Chandra–Merlin Equivalence Theorem (BCQ)**: two Boolean conjunctive queries are semantically
equivalent iff their canonical instances are homomorphically equivalent. -/
theorem chandraMerlin_canonicalDB_bcqEquiv_iff.{u', v', w'}
    {sig : RelSignature.{u'}} {C : Type v'} {E₁ : Type w'} {E₂ : Type w'}
    (q₁ : BCQ sig C E₁) (q₂ : BCQ sig C E₂) :
    BCQEquiv.{u', v', w', w', w'} q₁ q₂ ↔
      Nonempty (q₂.toCanonicalInstance.Hom q₁.toCanonicalInstance) ∧
        Nonempty (q₁.toCanonicalInstance.Hom q₂.toCanonicalInstance) := by
  rw [bcqEquiv_iff, chandraMerlin_canonicalDB_bcqContainment_iff,
    chandraMerlin_canonicalDB_bcqContainment_iff]

/-- Semantic containment of non-Boolean conjunctive queries sharing free variable type `F` over
relational instances with null type in universe `w`. -/
def CQContained.{u', v', w₀', w₁', w₂', w'} {sig : RelSignature.{u'}} {C : Type v'}
    {F : Type w₀'} {E₁ : Type w₁'} {E₂ : Type w₂'}
    (q₁ : CQ sig C F E₁) (q₂ : CQ sig C F E₂) : Prop :=
  ∀ (N : Type w') (I : RelInstance sig C N) (α : F → I.domain),
    q₁.Satisfies I α → q₂.Satisfies I α

/-- Definitional unfolding of `CQContained`. -/
theorem cqContained_def.{u', v', w₀', w₁', w₂', w'} {sig : RelSignature.{u'}} {C : Type v'}
    {F : Type w₀'} {E₁ : Type w₁'} {E₂ : Type w₂'}
    (q₁ : CQ sig C F E₁) (q₂ : CQ sig C F E₂) :
    CQContained.{u', v', w₀', w₁', w₂', w'} q₁ q₂ =
      ∀ (N : Type w') (I : RelInstance sig C N) (α : F → I.domain),
        q₁.Satisfies I α → q₂.Satisfies I α := by rfl

/-- Characterization of `CQContained`. -/
theorem cqContained_iff.{u', v', w₀', w₁', w₂', w'} {sig : RelSignature.{u'}} {C : Type v'}
    {F : Type w₀'} {E₁ : Type w₁'} {E₂ : Type w₂'}
    (q₁ : CQ sig C F E₁) (q₂ : CQ sig C F E₂) :
    CQContained.{u', v', w₀', w₁', w₂', w'} q₁ q₂ ↔
      ∀ (N : Type w') (I : RelInstance sig C N) (α : F → I.domain),
        q₁.Satisfies I α → q₂.Satisfies I α := by rfl

/-- Reflexivity of `CQContained`. -/
theorem CQContained.refl.{u', v', w₀', w₁', w'} {sig : RelSignature.{u'}} {C : Type v'}
    {F : Type w₀'} {E : Type w₁'} (q : CQ sig C F E) :
    CQContained.{u', v', w₀', w₁', w₁', w'} q q :=
  fun _ _ _ h ↦ h

/-- Transitivity of `CQContained`. -/
theorem CQContained.trans.{u', v', w₀', w₁', w₂', w₃', w'} {sig : RelSignature.{u'}}
    {C : Type v'} {F : Type w₀'} {E₁ : Type w₁'} {E₂ : Type w₂'} {E₃ : Type w₃'}
    {q₁ : CQ sig C F E₁} {q₂ : CQ sig C F E₂} {q₃ : CQ sig C F E₃}
    (h₁₂ : CQContained.{u', v', w₀', w₁', w₂', w'} q₁ q₂)
    (h₂₃ : CQContained.{u', v', w₀', w₂', w₃', w'} q₂ q₃) :
    CQContained.{u', v', w₀', w₁', w₃', w'} q₁ q₃ :=
  fun N I α h₁ ↦ h₂₃ N I α (h₁₂ N I α h₁)

/-- Homomorphism characterization of non-Boolean conjunctive query satisfaction: `q.Satisfies I α`
holds iff there exists a homomorphism `h : q.toCanonicalInstance.Hom I` mapping every free
variable `f : F` to `α f`. -/
theorem cq_satisfies_iff_exists_hom {sig : RelSignature.{u}} {C : Type v}
    {F : Type w₀} {E : Type w₁} {N : Type w}
    (q : CQ sig C F E) (I : RelInstance sig C N) (α : F → I.domain) :
    q.Satisfies I α ↔
      ∃ h : q.toCanonicalInstance.Hom I,
        ∀ f : F,
          h ⟨Sum.inr (Sum.inl f), q.sum_inr_mem_toCanonicalInstance_domain (Sum.inl f)⟩ = α f := by
  constructor
  · intro hsat
    rw [CQ.satisfies_iff] at hsat
    obtain ⟨β, hβ⟩ := hsat
    refine ⟨RelInstance.Hom.ofTotal (CQ.termEval α β) ?_ ?_ ?_, ?_⟩
    · intro t ht
      cases t with
      | inl c =>
        rw [CQ.toCanonicalInstance_domain] at ht
        rcases ht with hact | ⟨x, hx⟩
        · rw [RelInstance.mem_activeDomainOfFacts_iff] at hact
          obtain ⟨a, ha, i, hai⟩ := hact
          have hmem : a.map (CQ.termEval α β) ∈ I.facts := hβ a ha
          have hi := I.mem_domain_of_mem_facts hmem i
          simpa [RelAtom.map_args, hai, CQ.termEval_inl] using hi
        · cases hx
      | inr x =>
        exact CQ.termEval_inr_mem_domain α β x
    · intro c _
      exact CQ.termEval_inl α β c
    · intro a ha
      rw [CQ.toCanonicalInstance_facts] at ha
      exact hβ a ha
    · intro f
      apply Subtype.ext
      exact CQ.termEval_inr_inl α β f
  · rintro ⟨h, hf⟩
    rw [CQ.satisfies_iff]
    let β : E → I.domain :=
      fun e ↦ h ⟨Sum.inr (Sum.inr e), q.sum_inr_mem_toCanonicalInstance_domain (Sum.inr e)⟩
    refine ⟨β, fun a ha ↦ ?_⟩
    have ha' : a ∈ q.toCanonicalInstance.facts := by
      rw [CQ.toCanonicalInstance_facts]
      exact ha
    have hmap : h.mapAtom a ha' ∈ I.facts := h.mapAtom_mem ha'
    have hterm :
        ∀ (t : C ⊕ F ⊕ E) (ht : t ∈ q.toCanonicalInstance.domain),
          CQ.termEval α β t = (h ⟨t, ht⟩).1 := by
      rintro (c | (f | e)) ht
      · rw [CQ.termEval_inl]
        exact (h.map_const c ht).symm
      · rw [CQ.termEval_inr_inl]
        exact congrArg Subtype.val (hf f).symm
      · rw [CQ.termEval_inr_inr]
    have heq : a.map (CQ.termEval α β) = h.mapAtom a ha' := by
      rw [RelAtom.map_def, RelInstance.Hom.mapAtom_def]
      congr 1
      funext i
      exact hterm (a.args i) (q.toCanonicalInstance.mem_domain_of_mem_facts ha' i)
    rwa [heq]

/-- **Chandra–Merlin Canonical-Database Containment Theorem (Non-Boolean CQ)**: a conjunctive
query `q₁` is semantically contained in `q₂` if and only if there is a homomorphism
`h : q₂.toCanonicalInstance.Hom q₁.toCanonicalInstance` fixing every free variable `f : F`. -/
theorem chandraMerlin_canonicalDB_cqContainment_iff.{u', v', w₀', w₁', w₂'}
    {sig : RelSignature.{u'}} {C : Type v'} {F : Type w₀'} {E₁ : Type w₁'} {E₂ : Type w₂'}
    (q₁ : CQ sig C F E₁) (q₂ : CQ sig C F E₂) :
    CQContained.{u', v', w₀', w₁', w₂', max w₀' w₁'} q₁ q₂ ↔
      ∃ h : q₂.toCanonicalInstance.Hom q₁.toCanonicalInstance,
        ∀ f : F,
          h ⟨Sum.inr (Sum.inl f), q₂.sum_inr_mem_toCanonicalInstance_domain (Sum.inl f)⟩ =
            ⟨Sum.inr (Sum.inl f), q₁.sum_inr_mem_toCanonicalInstance_domain (Sum.inl f)⟩ := by
  constructor
  · intro hcont
    let α₁ : F → q₁.toCanonicalInstance.domain :=
      fun f ↦ ⟨Sum.inr (Sum.inl f), q₁.sum_inr_mem_toCanonicalInstance_domain (Sum.inl f)⟩
    have hsat₂ : q₂.Satisfies q₁.toCanonicalInstance α₁ :=
      hcont (F ⊕ E₁) q₁.toCanonicalInstance α₁ q₁.self_satisfies_toCanonicalInstance
    exact (cq_satisfies_iff_exists_hom q₂ q₁.toCanonicalInstance α₁).mp hsat₂
  · rintro ⟨φ, hφ⟩ N I α hsat₁
    obtain ⟨ψ, hψ⟩ := (cq_satisfies_iff_exists_hom q₁ I α).mp hsat₁
    refine (cq_satisfies_iff_exists_hom q₂ I α).mpr ⟨ψ.comp φ, fun f ↦ ?_⟩
    rw [RelInstance.Hom.comp_apply, hφ f, hψ f]

/-- Canonical edge-labelled graph database associated to a Boolean conjunctive query over
`graphRelSignature A` with no constants. -/
def bcqCanonicalGraphDB {A : Type u} {E : Type w}
    (q : BCQ (graphRelSignature A) Empty E) : GraphDatabase (Empty ⊕ E) A where
  adj x a y :=
    (⟨a, ![Sum.inr x, Sum.inr y]⟩ :
      RelAtom (graphRelSignature A) (Empty ⊕ (Empty ⊕ E))) ∈ q.atoms

/-- Definitional unfolding of `bcqCanonicalGraphDB`. -/
theorem bcqCanonicalGraphDB_def {A : Type u} {E : Type w}
    (q : BCQ (graphRelSignature A) Empty E) :
    bcqCanonicalGraphDB q =
      { adj := fun x a y ↦
          (⟨a, ![Sum.inr x, Sum.inr y]⟩ :
            RelAtom (graphRelSignature A) (Empty ⊕ (Empty ⊕ E))) ∈ q.atoms } := by rfl

/-- Adjacency characterization of `bcqCanonicalGraphDB q`. -/
@[simp]
theorem bcqCanonicalGraphDB_adj_iff {A : Type u} {E : Type w}
    (q : BCQ (graphRelSignature A) Empty E) (x : Empty ⊕ E) (a : A) (y : Empty ⊕ E) :
    (bcqCanonicalGraphDB q).adj x a y ↔
      (⟨a, ![Sum.inr x, Sum.inr y]⟩ :
        RelAtom (graphRelSignature A) (Empty ⊕ (Empty ⊕ E))) ∈ q.atoms := by
  rfl

/-- Realizing `bcqCanonicalGraphDB q` as a binary relational instance recovers
`q.toCanonicalInstance` identically. -/
theorem graphDatabaseToRelInstance_bcqCanonicalGraphDB {A : Type u} {E : Type w}
    (q : BCQ (graphRelSignature A) Empty E) :
    graphDatabaseToRelInstance (bcqCanonicalGraphDB q) = q.toCanonicalInstance := by
  ext a
  · rw [mem_graphDatabaseToRelInstance_facts_adj_iff, CQ.toCanonicalInstance_facts]
    change (⟨(a.pred : A), ![Sum.inr (Sum.elim Empty.elim id (a.args (0 : Fin 2))),
        Sum.inr (Sum.elim Empty.elim id (a.args (1 : Fin 2)))]⟩ :
        RelAtom (graphRelSignature A) (Empty ⊕ (Empty ⊕ E))) ∈ q.atoms ↔ a ∈ q.atoms
    rw [← relAtom_binary_eq_vec a]
  · simp only [graphDatabaseToRelInstance_domain, Set.mem_univ, true_iff]
    cases a with
    | inl c => exact c.elim
    | inr x => exact q.sum_inr_mem_toCanonicalInstance_domain x

/-- A graph database `G` satisfies a binary Boolean conjunctive query `q` if and only if there is a
graph-database homomorphism from `bcqCanonicalGraphDB q` to `G`. -/
theorem bcq_satisfies_graphDB_iff_nonempty_graphHom {V : Type v} {A : Type u} {E : Type w}
    (q : BCQ (graphRelSignature A) Empty E) (G : GraphDatabase V A) :
    q.Satisfies (graphDatabaseToRelInstance G) Empty.elim ↔
      Nonempty ((bcqCanonicalGraphDB q).Hom G) := by
  rw [BCQ.satisfies_iff_nonempty_hom, ← graphDatabaseToRelInstance_bcqCanonicalGraphDB q,
    ← graphHom_nonempty_iff_relInstanceHom_nonempty]

/-- Graph-database specialization of the Chandra–Merlin containment theorem: `q₁` is contained in
`q₂` iff there exists a graph-database homomorphism from `bcqCanonicalGraphDB q₂` to
`bcqCanonicalGraphDB q₁`. -/
theorem chandraMerlin_graphDB_bcqContainment_iff.{u', w', w₂'} {A : Type u'}
    {E₁ : Type w'} {E₂ : Type w₂'}
    (q₁ : BCQ (graphRelSignature A) Empty E₁) (q₂ : BCQ (graphRelSignature A) Empty E₂) :
    BCQContained.{u', 0, w', w₂', w'} q₁ q₂ ↔
      Nonempty ((bcqCanonicalGraphDB q₂).Hom (bcqCanonicalGraphDB q₁)) := by
  rw [chandraMerlin_canonicalDB_bcqContainment_iff,
    ← graphDatabaseToRelInstance_bcqCanonicalGraphDB q₁,
    ← graphDatabaseToRelInstance_bcqCanonicalGraphDB q₂,
    ← graphHom_nonempty_iff_relInstanceHom_nonempty]

end ChandraMerlin

/-! ### Section 3: Fixed-Length Path Queries as Chain Conjunctive Queries -/

section ChainPathQueries

/-- Vertex variable encoding for a chain conjunctive query of length `m + 1`: endpoint `0` maps to
free variable `0`, endpoint `m + 1` maps to free variable `1`, and intermediate positions `j + 1`
map to existential variable `j : Fin m`. -/
def chainVertexTerm (m : ℕ) (k : Fin (m + 2)) : Empty ⊕ (Fin 2 ⊕ Fin m) :=
  if _ : k.1 = 0 then
    Sum.inr (Sum.inl 0)
  else if _ : k.1 = m + 1 then
    Sum.inr (Sum.inl 1)
  else
    Sum.inr (Sum.inr ⟨k.1 - 1, by omega⟩)

/-- Definitional unfolding of `chainVertexTerm`. -/
theorem chainVertexTerm_def (m : ℕ) :
    chainVertexTerm m = fun k : Fin (m + 2) ↦
      if _ : k.1 = 0 then
        Sum.inr (Sum.inl 0)
      else if _ : k.1 = m + 1 then
        Sum.inr (Sum.inl 1)
      else
        Sum.inr (Sum.inr ⟨k.1 - 1, by omega⟩) := by rfl

/-- The initial chain vertex `0` maps to free variable `0`. -/
@[simp]
theorem chainVertexTerm_zero (m : ℕ) :
    chainVertexTerm m 0 = Sum.inr (Sum.inl 0) := by
  simp [chainVertexTerm]

/-- The terminal chain vertex `Fin.last (m + 1)` maps to free variable `1`. -/
@[simp]
theorem chainVertexTerm_last (m : ℕ) :
    chainVertexTerm m (Fin.last (m + 1)) = Sum.inr (Sum.inl 1) := by
  simp [chainVertexTerm]

/-- Each interior chain vertex `j.castSucc.succ` maps to existential variable `j`. -/
@[simp]
theorem chainVertexTerm_middle (m : ℕ) (j : Fin m) :
    chainVertexTerm m j.castSucc.succ = Sum.inr (Sum.inr j) := by
  have hj : (j : ℕ) ≠ m := Nat.ne_of_lt j.2
  simp [chainVertexTerm, hj]

/-- The `i`-th relational edge atom of the chain query for label tuple `lab : Fin (m + 1) → A`. -/
def chainStepAtom {A : Type u} {m : ℕ} (lab : Fin (m + 1) → A) (i : Fin (m + 1)) :
    RelAtom (graphRelSignature A) (Empty ⊕ (Fin 2 ⊕ Fin m)) :=
  ⟨lab i, ![chainVertexTerm m i.castSucc, chainVertexTerm m i.succ]⟩

/-- Definitional unfolding of `chainStepAtom`. -/
theorem chainStepAtom_def {A : Type u} {m : ℕ} (lab : Fin (m + 1) → A) (i : Fin (m + 1)) :
    chainStepAtom lab i =
      ⟨lab i, ![chainVertexTerm m i.castSucc, chainVertexTerm m i.succ]⟩ := by rfl

/-- The binary chain conjunctive query corresponding to a fixed-length label word
`List.ofFn lab` of length `m + 1`, with two free endpoint variables (`Fin 2`) and `m` existential
interior vertex variables (`Fin m`). -/
noncomputable def chainPathCQ {A : Type u} {m : ℕ}
    (lab : Fin (m + 1) → A) : CQ (graphRelSignature A) Empty (Fin 2) (Fin m) where
  atoms := by
    classical
    exact Finset.univ.image (chainStepAtom lab)

/-- Membership in the atom set of `chainPathCQ lab`. -/
theorem mem_chainPathCQ_atoms_iff {A : Type u} {m : ℕ}
    (lab : Fin (m + 1) → A) (a : RelAtom (graphRelSignature A) (Empty ⊕ (Fin 2 ⊕ Fin m))) :
    a ∈ (chainPathCQ lab).atoms ↔ ∃ i : Fin (m + 1), chainStepAtom lab i = a := by
  classical
  simp [chainPathCQ]

private theorem pathWord_ofFn_iff_exists_vertices {V : Type u} {A : Type v}
    (G : GraphDatabase V A) :
    ∀ {m : ℕ} (lab : Fin (m + 1) → A) (x y : V),
      G.PathWord x (List.ofFn lab) y ↔
        ∃ v : Fin (m + 2) → V,
          v 0 = x ∧ v (Fin.last (m + 1)) = y ∧
            ∀ i : Fin (m + 1), G.adj (v i.castSucc) (lab i) (v i.succ)
  | 0, lab, x, y => by
    rw [List.ofFn_succ, List.ofFn_zero, GraphDatabase.pathWord_singleton_iff]
    constructor
    · intro hxy
      refine ⟨![x, y], rfl, rfl, fun i ↦ ?_⟩
      fin_cases i
      exact hxy
    · rintro ⟨v, hx, hy, hadj⟩
      have h0 := hadj 0
      have hv1 : v 1 = y := by simpa [Fin.last] using hy
      simpa [hx, hv1] using h0
  | m + 1, lab, x, y => by
    rw [List.ofFn_succ, GraphDatabase.pathWord_cons_iff]
    constructor
    · rintro ⟨z, hxz, hrest⟩
      obtain ⟨v', hv0, hvlast, hvadj⟩ :=
        (pathWord_ofFn_iff_exists_vertices G (fun i : Fin (m + 1) ↦ lab i.succ) z y).mp hrest
      refine ⟨Fin.cons x v', by simp, ?_, fun i ↦ ?_⟩
      · have hlast : Fin.last (m + 2) = (Fin.last (m + 1)).succ := by
          ext; simp
        rw [hlast, Fin.cons_succ]
        exact hvlast
      · refine Fin.cases ?_ ?_ i
        · simpa [hv0] using hxz
        · intro j; simpa using hvadj j
    · rintro ⟨v, hv0, hvlast, hvadj⟩
      refine ⟨v (0 : Fin (m + 2)).succ, ?_, ?_⟩
      · have h0 := hvadj 0
        simpa [hv0] using h0
      · refine (pathWord_ofFn_iff_exists_vertices G
            (fun i : Fin (m + 1) ↦ lab i.succ) (v (0 : Fin (m + 2)).succ) y).mpr ?_
        refine ⟨Fin.tail v, rfl, ?_, fun j ↦ ?_⟩
        · have hlast : (Fin.last (m + 1)).succ = Fin.last (m + 1 + 1) := by
            ext; simp
          change v (Fin.last (m + 1)).succ = y
          rwa [hlast]
        · exact hvadj j.succ

/-- **Fixed-Length Path Query as a Chain CQ**: evaluating `chainPathCQ lab` at endpoints `(x, y)`
in `graphDatabaseToRelInstance G` holds if and only if `G` admits a directed path from `x` to `y`
labelled by `List.ofFn lab`. -/
theorem graphDB_fixedLengthPath_asChainCQ {V : Type u} {A : Type v}
    (G : GraphDatabase V A) {m : ℕ} (lab : Fin (m + 1) → A) (x y : V) :
    (chainPathCQ lab).Satisfies (graphDatabaseToRelInstance G)
        (fun i ↦ ⟨Sum.inr (if i = 0 then x else y), trivial⟩) ↔
      G.PathWord x (List.ofFn lab) y := by
  let α : Fin 2 → (graphDatabaseToRelInstance G).domain :=
    fun i ↦ ⟨Sum.inr (if i = 0 then x else y), trivial⟩
  rw [CQ.satisfies_iff, pathWord_ofFn_iff_exists_vertices]
  constructor
  · rintro ⟨β, hβ⟩
    let v : Fin (m + 2) → V :=
      fun k ↦ Sum.elim Empty.elim id (CQ.termEval α β (chainVertexTerm m k))
    refine ⟨v, ?_, ?_, fun i ↦ ?_⟩
    · simp [v, α, CQ.termEval_inr_inl]
    · simp [v, α, CQ.termEval_inr_inl]
    · have hmem : (chainStepAtom lab i).map (CQ.termEval α β) ∈
          (graphDatabaseToRelInstance G).facts :=
        hβ (chainStepAtom lab i) ((mem_chainPathCQ_atoms_iff lab _).mpr ⟨i, rfl⟩)
      exact (G.adjRel_apply _ _ _).mp ((mem_graphDatabaseToRelInstance_facts_iff G _).mp hmem)
  · rintro ⟨v, hv0, hvlast, hvadj⟩
    let β : Fin m → (graphDatabaseToRelInstance G).domain :=
      fun j ↦ ⟨Sum.inr (v j.castSucc.succ), trivial⟩
    have heval : ∀ k : Fin (m + 2), CQ.termEval α β (chainVertexTerm m k) = Sum.inr (v k) := by
      intro k
      by_cases h0 : k.1 = 0
      · have hk : k = 0 := Fin.ext h0
        subst hk
        simp [α, hv0, CQ.termEval_inr_inl]
      · by_cases hlast : k.1 = m + 1
        · have hk : k = Fin.last (m + 1) := Fin.ext hlast
          subst hk
          simp [α, hvlast, CQ.termEval_inr_inl]
        · let j : Fin m := ⟨k.1 - 1, by omega⟩
          have hk : k = j.castSucc.succ := by
            ext; simp only [Fin.val_succ, Fin.val_castSucc, j]; omega
          rw [hk, chainVertexTerm_middle, CQ.termEval_inr_inr]
    refine ⟨β, fun a ha ↦ ?_⟩
    obtain ⟨i, rfl⟩ := (mem_chainPathCQ_atoms_iff lab a).mp ha
    have hmap :
        (chainStepAtom lab i).map (CQ.termEval α β) =
          ⟨lab i, ![Sum.inr (v i.castSucc), Sum.inr (v i.succ)]⟩ := by
      rw [chainStepAtom_def, RelAtom.map_def]
      congr 1
      funext idx
      fin_cases idx
      · simpa using heval i.castSucc
      · simpa using heval i.succ
    rw [hmap]
    exact (graphDatabase_asBinaryRelSignature_simp G (lab i) (v i.castSucc) (v i.succ)).mpr
      (hvadj i)

/-- Singleton regular-path query evaluation `G.PathInLang {List.ofFn lab} x y` coincides with
`chainPathCQ lab` satisfaction on `graphDatabaseToRelInstance G`. -/
theorem graphDB_pathInLang_singleton_asChainCQ {V : Type u} {A : Type v}
    (G : GraphDatabase V A) {m : ℕ} (lab : Fin (m + 1) → A) (x y : V) :
    (chainPathCQ lab).Satisfies (graphDatabaseToRelInstance G)
        (fun i ↦ ⟨Sum.inr (if i = 0 then x else y), trivial⟩) ↔
      G.PathInLang {List.ofFn lab} x y := by
  rw [graphDB_fixedLengthPath_asChainCQ, GraphDatabase.pathInLang_iff]
  constructor
  · intro h
    exact ⟨List.ofFn lab, rfl, h⟩
  · rintro ⟨w, hw, hpath⟩
    change w = List.ofFn lab at hw
    rwa [← hw]

/-- Edge atom for the Boolean chain query `chainPathBCQ lab`. -/
def chainStepAtomBCQ {A : Type u} {m : ℕ} (lab : Fin (m + 1) → A) (i : Fin (m + 1)) :
    RelAtom (graphRelSignature A) (Empty ⊕ (Empty ⊕ Fin (m + 2))) :=
  ⟨lab i, ![Sum.inr (Sum.inr i.castSucc), Sum.inr (Sum.inr i.succ)]⟩

/-- Definitional unfolding of `chainStepAtomBCQ`. -/
theorem chainStepAtomBCQ_def {A : Type u} {m : ℕ} (lab : Fin (m + 1) → A) (i : Fin (m + 1)) :
    chainStepAtomBCQ lab i =
      ⟨lab i, ![Sum.inr (Sum.inr i.castSucc), Sum.inr (Sum.inr i.succ)]⟩ := by rfl

/-- Boolean closure of the chain conjunctive query for `List.ofFn lab`, existentially quantifying
all `m + 2` vertices along the path. -/
noncomputable def chainPathBCQ {A : Type u} {m : ℕ}
    (lab : Fin (m + 1) → A) : BCQ (graphRelSignature A) Empty (Fin (m + 2)) where
  atoms := by
    classical
    exact Finset.univ.image (chainStepAtomBCQ lab)

/-- Membership in the atom set of `chainPathBCQ lab`. -/
theorem mem_chainPathBCQ_atoms_iff {A : Type u} {m : ℕ}
    (lab : Fin (m + 1) → A)
    (a : RelAtom (graphRelSignature A) (Empty ⊕ (Empty ⊕ Fin (m + 2)))) :
    a ∈ (chainPathBCQ lab).atoms ↔ ∃ i : Fin (m + 1), chainStepAtomBCQ lab i = a := by
  classical
  simp [chainPathBCQ]

/-- Satisfaction of the Boolean chain query `chainPathBCQ lab` in `graphDatabaseToRelInstance G`
holds iff `G` contains some directed path labelled by `List.ofFn lab`. -/
theorem graphDB_fixedLengthPath_asChainBCQ {V : Type u} {A : Type v}
    (G : GraphDatabase V A) {m : ℕ} (lab : Fin (m + 1) → A) :
    (chainPathBCQ lab).Satisfies (graphDatabaseToRelInstance G) Empty.elim ↔
      ∃ x y : V, G.PathWord x (List.ofFn lab) y := by
  rw [CQ.satisfies_iff]
  constructor
  · rintro ⟨β, hβ⟩
    let v : Fin (m + 2) → V := fun k ↦ Sum.elim Empty.elim id (β k).1
    refine ⟨v 0, v (Fin.last (m + 1)),
      (pathWord_ofFn_iff_exists_vertices G lab (v 0) (v (Fin.last (m + 1)))).mpr
        ⟨v, rfl, rfl, fun i ↦ ?_⟩⟩
    have hmem : (chainStepAtomBCQ lab i).map (CQ.termEval Empty.elim β) ∈
        (graphDatabaseToRelInstance G).facts :=
      hβ (chainStepAtomBCQ lab i) ((mem_chainPathBCQ_atoms_iff lab _).mpr ⟨i, rfl⟩)
    exact (G.adjRel_apply _ _ _).mp ((mem_graphDatabaseToRelInstance_facts_iff G _).mp hmem)
  · rintro ⟨x, y, hpath⟩
    obtain ⟨v, _, _, hvadj⟩ := (pathWord_ofFn_iff_exists_vertices G lab x y).mp hpath
    refine ⟨fun k ↦ ⟨Sum.inr (v k), trivial⟩, fun a ha ↦ ?_⟩
    obtain ⟨i, rfl⟩ := (mem_chainPathBCQ_atoms_iff lab a).mp ha
    have hmap :
        (chainStepAtomBCQ lab i).map
            (CQ.termEval Empty.elim (fun k : Fin (m + 2) ↦
              (⟨Sum.inr (v k), trivial⟩ : (graphDatabaseToRelInstance G).domain))) =
          ⟨lab i, ![Sum.inr (v i.castSucc), Sum.inr (v i.succ)]⟩ := by
      rw [chainStepAtomBCQ_def, RelAtom.map_def]
      congr 1
      funext idx
      fin_cases idx <;> rfl
    rw [hmap]
    exact (graphDatabase_asBinaryRelSignature_simp G (lab i) (v i.castSucc) (v i.succ)).mpr
      (hvadj i)

end ChainPathQueries

/-! ### Section 4: Concrete Triangle Query and Chandra–Merlin Hierarchy Witnesses -/

section TriangleWitnesses

private def unitEdgeAtom {k : ℕ} (i j : Fin k) :
    RelAtom (graphRelSignature Unit) (Empty ⊕ (Empty ⊕ Fin k)) :=
  ⟨(), ![Sum.inr (Sum.inr i), Sum.inr (Sum.inr j)]⟩

/-- Unlabelled directed triangle Boolean conjunctive query (`0 → 1 → 2 → 0`). -/
noncomputable def triangleBCQ : BCQ (graphRelSignature Unit) Empty (Fin 3) where
  atoms := by
    classical
    exact {unitEdgeAtom (0 : Fin 3) 1, unitEdgeAtom (1 : Fin 3) 2, unitEdgeAtom (2 : Fin 3) 0}

/-- Membership in the atom set of `triangleBCQ`. -/
@[simp]
theorem mem_triangleBCQ_atoms_iff
    (a : RelAtom (graphRelSignature Unit) (Empty ⊕ (Empty ⊕ Fin 3))) :
    a ∈ triangleBCQ.atoms ↔
      a = ⟨(), ![Sum.inr (Sum.inr (0 : Fin 3)), Sum.inr (Sum.inr (1 : Fin 3))]⟩ ∨
      a = ⟨(), ![Sum.inr (Sum.inr (1 : Fin 3)), Sum.inr (Sum.inr (2 : Fin 3))]⟩ ∨
      a = ⟨(), ![Sum.inr (Sum.inr (2 : Fin 3)), Sum.inr (Sum.inr (0 : Fin 3))]⟩ := by
  classical
  simp [triangleBCQ, unitEdgeAtom]

/-- Unlabelled single-edge Boolean conjunctive query (`0 → 1`). -/
noncomputable def edgeBCQ : BCQ (graphRelSignature Unit) Empty (Fin 2) where
  atoms := by
    classical
    exact {unitEdgeAtom (0 : Fin 2) 1}

/-- Membership in the atom set of `edgeBCQ`. -/
@[simp]
theorem mem_edgeBCQ_atoms_iff
    (a : RelAtom (graphRelSignature Unit) (Empty ⊕ (Empty ⊕ Fin 2))) :
    a ∈ edgeBCQ.atoms ↔
      a = ⟨(), ![Sum.inr (Sum.inr (0 : Fin 2)), Sum.inr (Sum.inr (1 : Fin 2))]⟩ := by
  classical
  simp [edgeBCQ, unitEdgeAtom]

/-- Unlabelled self-loop Boolean conjunctive query (`0 → 0`). -/
noncomputable def selfLoopBCQ : BCQ (graphRelSignature Unit) Empty (Fin 1) where
  atoms := by
    classical
    exact {unitEdgeAtom (0 : Fin 1) 0}

/-- Membership in the atom set of `selfLoopBCQ`. -/
@[simp]
theorem mem_selfLoopBCQ_atoms_iff
    (a : RelAtom (graphRelSignature Unit) (Empty ⊕ (Empty ⊕ Fin 1))) :
    a ∈ selfLoopBCQ.atoms ↔
      a = ⟨(), ![Sum.inr (Sum.inr (0 : Fin 1)), Sum.inr (Sum.inr (0 : Fin 1))]⟩ := by
  classical
  simp [selfLoopBCQ, unitEdgeAtom]

/-- Finite `3`-vertex directed cycle graph database `0 → 1 → 2 → 0`. -/
def triangleGraphDB : GraphDatabase (Fin 3) Unit where
  adj x _ y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0)

/-- Definitional unfolding of `triangleGraphDB`. -/
theorem triangleGraphDB_def :
    triangleGraphDB =
      { adj := fun x _ y ↦ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0) } := by rfl

/-- Adjacency characterization of `triangleGraphDB`. -/
theorem triangleGraphDB_adj_iff (x y : Fin 3) (u : Unit) :
    triangleGraphDB.adj x u y ↔
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0) := by
  rfl

/-- Finite `3`-vertex directed path graph database `0 → 1 → 2` (acyclic). -/
def directedPath3GraphDB : GraphDatabase (Fin 3) Unit where
  adj x _ y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)

/-- Definitional unfolding of `directedPath3GraphDB`. -/
theorem directedPath3GraphDB_def :
    directedPath3GraphDB =
      { adj := fun x _ y ↦ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) } := by rfl

/-- Adjacency characterization of `directedPath3GraphDB`. -/
theorem directedPath3GraphDB_adj_iff (x y : Fin 3) (u : Unit) :
    directedPath3GraphDB.adj x u y ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) := by
  rfl

/-- The directed cycle `triangleGraphDB` satisfies `triangleBCQ`. -/
theorem triangleBCQ_satisfies_triangleGraphDB :
    triangleBCQ.Satisfies (graphDatabaseToRelInstance triangleGraphDB) Empty.elim := by
  rw [bcq_satisfies_graphDB_iff_nonempty_graphHom]
  refine ⟨⟨fun t ↦ Sum.elim Empty.elim id t, fun {x a y} hxy ↦ ?_⟩⟩
  rw [bcqCanonicalGraphDB_adj_iff, mem_triangleBCQ_atoms_iff] at hxy
  rcases hxy with h | h | h
  · have hx : x = Sum.inr 0 := by
      have h0 := congrArg (fun r ↦ r.args (0 : Fin 2)) h
      simpa using h0
    have hy : y = Sum.inr 1 := by
      have h1 := congrArg (fun r ↦ r.args (1 : Fin 2)) h
      simpa using h1
    subst hx; subst hy
    simp [triangleGraphDB_adj_iff]
  · have hx : x = Sum.inr 1 := by
      have h0 := congrArg (fun r ↦ r.args (0 : Fin 2)) h
      simpa using h0
    have hy : y = Sum.inr 2 := by
      have h1 := congrArg (fun r ↦ r.args (1 : Fin 2)) h
      simpa using h1
    subst hx; subst hy
    simp [triangleGraphDB_adj_iff]
  · have hx : x = Sum.inr 2 := by
      have h0 := congrArg (fun r ↦ r.args (0 : Fin 2)) h
      simpa using h0
    have hy : y = Sum.inr 0 := by
      have h1 := congrArg (fun r ↦ r.args (1 : Fin 2)) h
      simpa using h1
    subst hx; subst hy
    simp [triangleGraphDB_adj_iff]

/-- The acyclic directed path `directedPath3GraphDB` does not satisfy `triangleBCQ`. -/
theorem triangleBCQ_not_satisfies_directedPath3GraphDB :
    ¬ triangleBCQ.Satisfies (graphDatabaseToRelInstance directedPath3GraphDB) Empty.elim := by
  rw [bcq_satisfies_graphDB_iff_nonempty_graphHom]
  rintro ⟨φ⟩
  have h01 : directedPath3GraphDB.adj (φ (Sum.inr 0)) () (φ (Sum.inr 1)) :=
    φ.map_adj ((bcqCanonicalGraphDB_adj_iff triangleBCQ _ () _).mpr
      ((mem_triangleBCQ_atoms_iff _).mpr (Or.inl rfl)))
  have h12 : directedPath3GraphDB.adj (φ (Sum.inr 1)) () (φ (Sum.inr 2)) :=
    φ.map_adj ((bcqCanonicalGraphDB_adj_iff triangleBCQ _ () _).mpr
      ((mem_triangleBCQ_atoms_iff _).mpr (Or.inr (Or.inl rfl))))
  have h20 : directedPath3GraphDB.adj (φ (Sum.inr 2)) () (φ (Sum.inr 0)) :=
    φ.map_adj ((bcqCanonicalGraphDB_adj_iff triangleBCQ _ () _).mpr
      ((mem_triangleBCQ_atoms_iff _).mpr (Or.inr (Or.inr rfl))))
  have hlt : ∀ {p q : Fin 3}, directedPath3GraphDB.adj p () q → p.1 < q.1 := by
    intro p q hpq
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h1 := hlt h01
  have h2 := hlt h12
  have h3 := hlt h20
  omega

/-- The directed path `directedPath3GraphDB` satisfies `edgeBCQ`. -/
theorem edgeBCQ_satisfies_directedPath3GraphDB :
    edgeBCQ.Satisfies (graphDatabaseToRelInstance directedPath3GraphDB) Empty.elim := by
  rw [bcq_satisfies_graphDB_iff_nonempty_graphHom]
  refine ⟨⟨fun t ↦ Sum.elim Empty.elim (fun i : Fin 2 ↦ i.castSucc) t, fun {x a y} hxy ↦ ?_⟩⟩
  rw [bcqCanonicalGraphDB_adj_iff, mem_edgeBCQ_atoms_iff] at hxy
  have hx : x = Sum.inr 0 := by
    have h0 := congrArg (fun r ↦ r.args (0 : Fin 2)) hxy
    simpa using h0
  have hy : y = Sum.inr 1 := by
    have h1 := congrArg (fun r ↦ r.args (1 : Fin 2)) hxy
    simpa using h1
  subst hx; subst hy
  simp [directedPath3GraphDB_adj_iff]

/-- Every instance satisfying `triangleBCQ` also satisfies `edgeBCQ`. -/
theorem bcqContained_triangle_edge :
    BCQContained.{0, 0, 0, 0, 0} triangleBCQ edgeBCQ := by
  rw [chandraMerlin_graphDB_bcqContainment_iff]
  refine ⟨⟨fun t ↦ Sum.elim Empty.elim (fun i : Fin 2 ↦ Sum.inr i.castSucc) t,
    fun {x a y} hxy ↦ ?_⟩⟩
  rw [bcqCanonicalGraphDB_adj_iff, mem_edgeBCQ_atoms_iff] at hxy
  have hx : x = Sum.inr 0 := by
    have h0 := congrArg (fun r ↦ r.args (0 : Fin 2)) hxy
    simpa using h0
  have hy : y = Sum.inr 1 := by
    have h1 := congrArg (fun r ↦ r.args (1 : Fin 2)) hxy
    simpa using h1
  have ha : a = () := rfl
  subst hx; subst hy; subst ha
  rw [bcqCanonicalGraphDB_adj_iff, mem_triangleBCQ_atoms_iff]
  exact Or.inl rfl

/-- `edgeBCQ` is not contained in `triangleBCQ` (separated by `directedPath3GraphDB`). -/
theorem not_bcqContained_edge_triangle :
    ¬ BCQContained.{0, 0, 0, 0, 0} edgeBCQ triangleBCQ := by
  intro hcont
  exact triangleBCQ_not_satisfies_directedPath3GraphDB
    (hcont (Fin 3) (graphDatabaseToRelInstance directedPath3GraphDB)
      edgeBCQ_satisfies_directedPath3GraphDB)

/-- Every instance satisfying `selfLoopBCQ` also satisfies `triangleBCQ`. -/
theorem bcqContained_selfLoop_triangle :
    BCQContained.{0, 0, 0, 0, 0} selfLoopBCQ triangleBCQ := by
  rw [chandraMerlin_graphDB_bcqContainment_iff]
  refine ⟨⟨fun _ ↦ Sum.inr (0 : Fin 1), fun {x a y} _ ↦ ?_⟩⟩
  have ha : a = () := rfl
  subst ha
  rw [bcqCanonicalGraphDB_adj_iff, mem_selfLoopBCQ_atoms_iff]

/-- `triangleBCQ` is not contained in `selfLoopBCQ` (separated by `triangleGraphDB`). -/
theorem not_bcqContained_triangle_selfLoop :
    ¬ BCQContained.{0, 0, 0, 0, 0} triangleBCQ selfLoopBCQ := by
  intro hcont
  have hsat : selfLoopBCQ.Satisfies (graphDatabaseToRelInstance triangleGraphDB) Empty.elim :=
    hcont (Fin 3) (graphDatabaseToRelInstance triangleGraphDB)
      triangleBCQ_satisfies_triangleGraphDB
  rw [bcq_satisfies_graphDB_iff_nonempty_graphHom] at hsat
  obtain ⟨φ⟩ := hsat
  have hloop : triangleGraphDB.adj (φ (Sum.inr 0)) () (φ (Sum.inr 0)) :=
    φ.map_adj ((bcqCanonicalGraphDB_adj_iff selfLoopBCQ _ () _).mpr
      ((mem_selfLoopBCQ_atoms_iff _).mpr rfl))
  rw [triangleGraphDB_adj_iff] at hloop
  rcases hloop with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact absurd (h1.symm.trans h2) (by decide)

/-- Combined non-vacuity and strict Chandra–Merlin containment hierarchy witness
`selfLoopBCQ ⊂ triangleBCQ ⊂ edgeBCQ` on concrete finite graph databases. -/
private theorem triangleQuery_graphDB_witness :
    triangleBCQ.Satisfies (graphDatabaseToRelInstance triangleGraphDB) Empty.elim ∧
    ¬ triangleBCQ.Satisfies (graphDatabaseToRelInstance directedPath3GraphDB) Empty.elim ∧
    edgeBCQ.Satisfies (graphDatabaseToRelInstance directedPath3GraphDB) Empty.elim ∧
    BCQContained.{0, 0, 0, 0, 0} triangleBCQ edgeBCQ ∧
    ¬ BCQContained.{0, 0, 0, 0, 0} edgeBCQ triangleBCQ ∧
    BCQContained.{0, 0, 0, 0, 0} selfLoopBCQ triangleBCQ ∧
    ¬ BCQContained.{0, 0, 0, 0, 0} triangleBCQ selfLoopBCQ :=
  ⟨triangleBCQ_satisfies_triangleGraphDB,
    triangleBCQ_not_satisfies_directedPath3GraphDB,
    edgeBCQ_satisfies_directedPath3GraphDB,
    bcqContained_triangle_edge,
    not_bcqContained_edge_triangle,
    bcqContained_selfLoop_triangle,
    not_bcqContained_triangle_selfLoop⟩

/-- Reflexivity witness for non-Boolean conjunctive query containment on `chainPathCQ ![()]`. -/
private theorem cqContained_chain_refl :
    CQContained.{0, 0, 0, 0, 0, 0} (chainPathCQ ![()]) (chainPathCQ ![()]) :=
  CQContained.refl _

/-- Negative separation witness for `CQContained`: length-`1` chain CQ is not contained in
length-`2` chain CQ, separated at `(0, 1)` on `directedPath3GraphDB`. -/
theorem not_cqContained_chain_length_two :
    ¬ CQContained.{0, 0, 0, 0, 0, 0} (chainPathCQ ![()]) (chainPathCQ ![(), ()]) := by
  intro hcont
  let α : Fin 2 → (graphDatabaseToRelInstance directedPath3GraphDB).domain :=
    fun i ↦ ⟨Sum.inr (if i = 0 then (0 : Fin 3) else 1), trivial⟩
  have h1 : (chainPathCQ ![()]).Satisfies (graphDatabaseToRelInstance directedPath3GraphDB) α := by
    rw [graphDB_fixedLengthPath_asChainCQ]; simp [List.ofFn_succ, directedPath3GraphDB_adj_iff]
  have h2 := hcont (Fin 3) (graphDatabaseToRelInstance directedPath3GraphDB) α h1
  rw [graphDB_fixedLengthPath_asChainCQ] at h2
  simp only [List.ofFn_succ, List.ofFn_zero, GraphDatabase.pathWord_cons_iff,
    GraphDatabase.pathWord_nil_iff, directedPath3GraphDB_adj_iff] at h2
  rcases h2 with ⟨z, hz1, w, hw1, rfl⟩
  fin_cases z <;> simp at hz1 hw1

end TriangleWitnesses

end

end PaperLib.ModelTheory.RelDBConjQueryInterop
