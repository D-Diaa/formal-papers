module

public import PaperLib.ModelTheory.FiniteModelTheory.Gaifman
public import PaperLib.ModelTheory.UniversalAlgebra.PromiseCSP.Basic
public import PaperLib.ModelTheory.Saturation.Basic
public import TauCeti.ModelTheory.BackAndForth.Karp
public import TauCeti.ModelTheory.Infinitary.GraphTranslation.Relationalize
public import TauCeti.ModelTheory.Infinitary.NegationClosed
public import TauCeti.ModelTheory.ModelExistence.AElementary

import PaperLib.Combinatorics.SimpleGraph.MetricBall
import PaperLib.ModelTheory.Saturation.Defs
import PaperLib.ModelTheory.Saturation.TupleEquivalence
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Image
import Mathlib.ModelTheory.Basic
import Mathlib.ModelTheory.Graph
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Substructures
import Mathlib.ModelTheory.Syntax
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import TauCeti.ModelTheory.BackAndForth.AtomicType
import TauCeti.ModelTheory.BackAndForth.Countable
import TauCeti.ModelTheory.BackAndForth.Presentation
import TauCeti.ModelTheory.BackAndForth.TupleSystem
import TauCeti.ModelTheory.Infinitary.Equiv
import TauCeti.ModelTheory.Infinitary.Fragment
import TauCeti.ModelTheory.Infinitary.GraphTranslation.Language
import TauCeti.ModelTheory.Infinitary.Semantics
import TauCeti.ModelTheory.Infinitary.Symbols
import TauCeti.ModelTheory.Infinitary.Syntax
import TauCeti.ModelTheory.Syntax

/-!
# Relational Graph Expansion, Gaifman Locality, Homomorphism Compactness, and Saturation Bridges

This module develops cross-stack interoperability bridges connecting relational graph expansion
(`FirstOrder.Language.graphLanguage`, `FirstOrder.Language.graphExpansion`,
`FirstOrder.Language.BoundedFormulaInf.relationalize`) and `L_{ω₁,ω}`-fragments
(`FirstOrder.Language.Fragment`, `FirstOrder.Language.Fragment.negationClosure`,
`FirstOrder.Language.AElementary`) with Gaifman graphs and metric balls
(`PaperLib.FirstOrder.Language.gaifmanGraph`, `PaperLib.FirstOrder.Language.gaifmanBall`),
partial homomorphisms and homomorphism compactness (`PaperLib.FirstOrder.Language.PartialHom`),
$\lambda$-saturated back-and-forth constructions (`FirstOrder.Language.IsLambdaSaturated.bfStep`),
and Karp's infinitary equivalence theorem (`TauCeti.IsTupleBFSystem`, `TauCeti.PotentialIso`,
`TauCeti.InfEquivW`, `TauCeti.InfEquivAt`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `termDepth`, `termHasVar`, `homGraphExpansionEquiv`, `embeddingToGraphExpansion`,
  `equivToGraphExpansion`, `graphExpansionGaifmanIso`, `relationalizeSet`, `preimageRelationalize`,
  `homOfCompatiblePartialHom`, `elemEquivTupleSet`.

## Main results

* **Graph expansion and Gaifman locality**: `graphExpansion_gaifmanGraph_adj_iff`,
  `gaifmanGraph_le_graphExpansion`, `graphExpansion_gaifmanGraph_eq_of_isRelational`,
  `graphExpansion_edist_le`, `gaifmanBall_subset_graphExpansion`,
  `graphExpansion_funMap_edist_le_one`, `graphExpansion_edist_term_realize_le_termDepth`,
  `term_realize_mem_graphExpansion_gaifmanBall`
  (in `PaperLib.ModelTheory.InfinitaryGaifmanInterop`).
* **Relationalization and fragment closure**: `relationalize_preserves_fragmentClosure`,
  `relationalize_preserves_negationClosure`,
  `relationsIn_subset_of_mem_generated_relationalizeSet`,
  `functionsIn_eq_empty_of_mem_generated_relationalizeSet`,
  `aElementary_of_embeddingToGraphExpansion`, `aElementary_preimageRelationalize_of_embedding`,
  `aElementary_equivToGraphExpansion`.
* **Partial homomorphisms and compactness**: `hom_edist_gaifmanGraph_le`, `partialHom_edist_le`,
  `partialHom_preserves_gaifmanBall_radius`, `partialHom_restrict_preserves_gaifmanBall_radius`,
  `hom_preserves_gaifmanBall_radius`, `exists_hom_of_finite_graphExpansion_partialHom`,
  `exists_hom_extending_partialHom_of_finite`, `exists_hom_of_gaifmanTupleBall_partialHom`.
* **$\lambda$-Saturation and Karp equivalence**: `exists_aut_bfStep_eq`,
  `lambdaSaturated_bfStep_preserves_infinitary`,
  `lambdaSaturated_bfStep_preserves_boundedFormulaInf`,
  `lambdaSaturated_bfSeq_preserves_infinitary`, `isTupleBFSystem_elemEquivTupleSet`,
  `potentialIso_of_isLambdaSaturated`, `infEquivW_of_isLambdaSaturated`,
  `infEquivAt_of_isLambdaSaturated`, `nonempty_equiv_of_countable_isLambdaSaturated`.

## References

* H. Gaifman, *On Local and Non-Local Properties*, Studies in Logic and the Foundations of
  Mathematics, 1982, DOI `10.1016/s0049-237x(08)71879-2`.
* C. R. Karp, *Languages with Expressions of Infinite Length*, Studies in Logic and the
  Foundations of Mathematics, North-Holland, Amsterdam, 1964,
  DOI `10.1016/s0049-237x(08)x7021-1`.
* W. Hodges, *Model Theory*, Cambridge University Press, 1993,
  DOI `10.1017/cbo9780511551574`.
* L. Libkin, *Elements of Finite Model Theory*, Springer-Verlag, Berlin, 2004,
  DOI `10.1007/978-3-662-07003-1`.
-/

public section

universe u v w w' uκ

namespace PaperLib.ModelTheory.InfinitaryGaifmanInterop

open _root_.FirstOrder _root_.FirstOrder.Language PaperLib.FirstOrder.Language Cardinal

/-! ### 1. Graph Expansion, Gaifman Graphs, and Term-Depth Balls -/

section GraphExpansionGaifman

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Exact adjacency characterization of the Gaifman graph of the relational graph expansion
`FirstOrder.Language.graphExpansion`: two distinct elements are adjacent in the graph expansion
if and only if they are already adjacent in the Gaifman graph of `M` or occur together among the
arguments and output value of some function symbol of `L`. -/
theorem graphExpansion_gaifmanGraph_adj_iff {u v : M} :
    (@gaifmanGraph L.graphLanguage M (graphExpansion L M)).Adj u v ↔
      (gaifmanGraph L M).Adj u v ∨
        (u ≠ v ∧ ∃ (k : ℕ) (f : L.Functions k) (x : Fin k → M),
          (u ∈ Set.range x ∨ u = Structure.funMap f x) ∧
          (v ∈ Set.range x ∨ v = Structure.funMap f x)) := by
  constructor
  · rintro ⟨hne, n, R, y, hrel, ⟨i, hi⟩, ⟨j, hj⟩⟩
    cases R with
    | base R₀ =>
      rw [graphExpansion_relMap_base] at hrel
      exact Or.inl ⟨hne, n, R₀, y, hrel, ⟨i, hi⟩, ⟨j, hj⟩⟩
    | @graph k f =>
      have hfun : Structure.funMap f (Fin.init y) = y (Fin.last k) :=
        (graphExpansion_relMap_graph f y).mp hrel
      refine Or.inr ⟨hne, k, f, Fin.init y, ?_, ?_⟩
      · refine Fin.lastCases (fun hi' ↦ Or.inr (hi'.symm.trans hfun.symm))
          (fun i' hi' ↦ Or.inl ⟨i', hi'⟩) i hi
      · refine Fin.lastCases (fun hj' ↦ Or.inr (hj'.symm.trans hfun.symm))
          (fun j' hj' ↦ Or.inl ⟨j', hj'⟩) j hj
  · rintro (⟨hne, n, R, x, hrel, hu, hv⟩ | ⟨hne, k, f, x, hu, hv⟩)
    · exact ⟨hne, n, GraphRelation.base R, x, (graphExpansion_relMap_base R x).mpr hrel, hu, hv⟩
    · let y : Fin (k + 1) → M := Fin.snoc x (Structure.funMap f x)
      have hrel : (graphExpansion L M).RelMap (GraphRelation.graph f) y := by
        rw [graphExpansion_relMap_graph]
        simp [y]
      have hy_mem : ∀ z : M, (z ∈ Set.range x ∨ z = Structure.funMap f x) → z ∈ Set.range y := by
        rintro z (⟨i, rfl⟩ | rfl)
        · exact ⟨i.castSucc, by simp [y]⟩
        · exact ⟨Fin.last k, by simp [y]⟩
      exact ⟨hne, k + 1, GraphRelation.graph f, y, hrel, hy_mem u hu, hy_mem v hv⟩

/-- Passing to the relational graph expansion can only add edges to the Gaifman graph. -/
theorem gaifmanGraph_le_graphExpansion :
    gaifmanGraph L M ≤ @gaifmanGraph L.graphLanguage M (graphExpansion L M) :=
  fun _ _ h ↦ graphExpansion_gaifmanGraph_adj_iff.mpr (Or.inl h)

/-- Over a relational language, the Gaifman graph of the graph expansion coincides with the
original Gaifman graph. -/
theorem graphExpansion_gaifmanGraph_eq_of_isRelational [L.IsRelational] :
    @gaifmanGraph L.graphLanguage M (graphExpansion L M) = gaifmanGraph L M := by
  ext u v
  rw [graphExpansion_gaifmanGraph_adj_iff]
  constructor
  · rintro (h | ⟨_, _, f, _⟩)
    · exact h
    · exact isEmptyElim f
  · exact Or.inl

/-- Extended distance in the Gaifman graph of `graphExpansion L M` is bounded above by extended
distance in `gaifmanGraph L M`. -/
theorem graphExpansion_edist_le (u v : M) :
    (@gaifmanGraph L.graphLanguage M (graphExpansion L M)).edist u v ≤
      (gaifmanGraph L M).edist u v :=
  SimpleGraph.Hom.edist_le
    (⟨id, fun h ↦ gaifmanGraph_le_graphExpansion h⟩ :
      gaifmanGraph L M →g @gaifmanGraph L.graphLanguage M (graphExpansion L M)) u v

/-- Every closed Gaifman ball in `M` is contained in the corresponding closed Gaifman ball of the
graph expansion `graphExpansion L M`. -/
theorem gaifmanBall_subset_graphExpansion (u : M) (r : ℕ) :
    gaifmanBall L M u r ⊆ @gaifmanBall L.graphLanguage M (graphExpansion L M) u r :=
  fun _ hy ↦ le_trans (graphExpansion_edist_le u _) hy

/-- In the graph expansion of `M`, every argument `x i` of a function symbol `f` has Gaifman
extended distance at most `1` from the output `Structure.funMap f x`. -/
theorem graphExpansion_funMap_edist_le_one {k : ℕ} (f : L.Functions k) (x : Fin k → M)
    (i : Fin k) :
    (@gaifmanGraph L.graphLanguage M (graphExpansion L M)).edist
        (x i) (Structure.funMap f x) ≤ 1 := by
  rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
  by_cases h : x i = Structure.funMap f x
  · exact Or.inr h
  · exact Or.inl (graphExpansion_gaifmanGraph_adj_iff.mpr
      (Or.inr ⟨h, k, f, x, Or.inl ⟨i, rfl⟩, Or.inr rfl⟩))

/-- In the graph expansion of `M`, any two arguments `x i` and `x j` of a function symbol `f`
have Gaifman extended distance at most `1`. -/
theorem graphExpansion_funMap_args_edist_le_one {k : ℕ} (f : L.Functions k) (x : Fin k → M)
    (i j : Fin k) :
    (@gaifmanGraph L.graphLanguage M (graphExpansion L M)).edist (x i) (x j) ≤ 1 := by
  rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
  by_cases h : x i = x j
  · exact Or.inr h
  · exact Or.inl (graphExpansion_gaifmanGraph_adj_iff.mpr
      (Or.inr ⟨h, k, f, x, Or.inl ⟨i, rfl⟩, Or.inl ⟨j, rfl⟩⟩))

/-- Nesting depth of function applications in a first-order term `t : L.Term α`. -/
def termDepth {α : Type*} : L.Term α → ℕ
  | .var _ => 0
  | .func _ ts => (Finset.univ : Finset (Fin _)).sup fun i ↦ termDepth (ts i) + 1

/-- Definitional unfolding of `termDepth`. -/
theorem termDepth_def {α : Type*} (t : L.Term α) :
    termDepth t =
      match t with
      | .var _ => 0
      | .func _ ts => (Finset.univ : Finset (Fin _)).sup fun i ↦ termDepth (ts i) + 1 := by
  cases t <;> rfl

/-- Variables have term depth `0`. -/
@[simp, grind =]
theorem termDepth_var {α : Type*} (a : α) :
    termDepth (Term.var a : L.Term α) = 0 :=
  (rfl)

/-- The term depth of a compound function term is the supremum of `termDepth (ts i) + 1`. -/
@[simp, grind =]
theorem termDepth_func {α : Type*} {k : ℕ} (f : L.Functions k) (ts : Fin k → L.Term α) :
    termDepth (Term.func f ts) =
      (Finset.univ : Finset (Fin k)).sup fun i ↦ termDepth (ts i) + 1 :=
  (rfl)

/-- Predicate expressing that a variable `a : α` occurs in a first-order term `t : L.Term α`. -/
def termHasVar {α : Type*} (a : α) : L.Term α → Prop
  | .var b => a = b
  | .func _ ts => ∃ i, termHasVar a (ts i)

/-- Definitional unfolding of `termHasVar`. -/
theorem termHasVar_def {α : Type*} (a : α) (t : L.Term α) :
    termHasVar a t =
      match t with
      | .var b => a = b
      | .func _ ts => ∃ i, termHasVar a (ts i) := by
  cases t <;> rfl

/-- A variable `a` occurs in `Term.var b` if and only if `a = b`. -/
@[simp, grind =]
theorem termHasVar_var {α : Type*} (a b : α) :
    termHasVar a (Term.var b : L.Term α) ↔ a = b :=
  Iff.rfl

/-- A variable `a` occurs in `Term.func f ts` if and only if it occurs in some argument `ts i`. -/
@[grind =]
theorem termHasVar_func {α : Type*} {k : ℕ} (a : α) (f : L.Functions k) (ts : Fin k → L.Term α) :
    termHasVar a (Term.func f ts) ↔ ∃ i : Fin k, termHasVar a (ts i) :=
  Iff.rfl

/-- Term-depth distance bound in the graph expansion: if variable `a` occurs in a term `t`, then
the Gaifman extended distance from `v a` to `t.realize v` in `graphExpansion L M` is at most
`termDepth t`. -/
theorem graphExpansion_edist_term_realize_le_termDepth {α : Type*} (v : α → M) (a : α)
    (t : L.Term α) (ha : termHasVar a t) :
    (@gaifmanGraph L.graphLanguage M (graphExpansion L M)).edist (v a) (t.realize v) ≤
      termDepth t := by
  induction t with
  | var b =>
    have hab : a = b := ha
    subst hab
    simp
  | func f ts ih =>
    obtain ⟨i, hi⟩ := ha
    have hstep1 : (@gaifmanGraph L.graphLanguage M (graphExpansion L M)).edist
        (v a) ((ts i).realize v) ≤ termDepth (ts i) := ih i hi
    have hstep2 : (@gaifmanGraph L.graphLanguage M (graphExpansion L M)).edist
        ((ts i).realize v) (Structure.funMap f (fun j ↦ (ts j).realize v)) ≤ 1 :=
      graphExpansion_funMap_edist_le_one f (fun j ↦ (ts j).realize v) i
    have hle : termDepth (ts i) + 1 ≤ termDepth (Term.func f ts) :=
      Finset.le_sup (f := fun j ↦ termDepth (ts j) + 1) (Finset.mem_univ i)
    calc (@gaifmanGraph L.graphLanguage M (graphExpansion L M)).edist
          (v a) ((Term.func f ts).realize v)
      _ ≤ (@gaifmanGraph L.graphLanguage M (graphExpansion L M)).edist (v a) ((ts i).realize v) +
            (@gaifmanGraph L.graphLanguage M (graphExpansion L M)).edist
              ((ts i).realize v) (Structure.funMap f (fun j ↦ (ts j).realize v)) :=
        SimpleGraph.edist_triangle
      _ ≤ (termDepth (ts i) : ℕ∞) + 1 := add_le_add hstep1 hstep2
      _ = ((termDepth (ts i) + 1 : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ (termDepth (Term.func f ts) : ℕ∞) := Nat.cast_le.mpr hle

/-- Term-depth Gaifman ball containment: whenever `a` occurs in `t`, the value `t.realize v`
belongs to the closed Gaifman ball of radius `termDepth t` around `v a` in `graphExpansion L M`. -/
theorem term_realize_mem_graphExpansion_gaifmanBall {α : Type*} (v : α → M) (a : α)
    (t : L.Term α) (ha : termHasVar a t) :
    t.realize v ∈
      @gaifmanBall L.graphLanguage M (graphExpansion L M) (v a) (termDepth t) :=
  graphExpansion_edist_term_realize_le_termDepth v a t ha

/-- Equivalence between `L.graphLanguage`-homomorphisms between graph expansions and
`L`-homomorphisms between the underlying structures, valid for arbitrary languages `L`. -/
def homGraphExpansionEquiv (L : Language.{u, v}) (X : Type w) (A : Type w')
    [L.Structure X] [L.Structure A] :
    (@Language.Hom L.graphLanguage X A (graphExpansion L X) (graphExpansion L A)) ≃
      (X →[L] A) :=
  let := graphExpansion L X
  let := graphExpansion L A
  { toFun := fun g ↦
      { toFun := g
        map_fun' := fun {k} f x ↦ by
          have hrel : (graphExpansion L X).RelMap (GraphRelation.graph f)
              (Fin.snoc x (Structure.funMap f x)) := by
            rw [graphExpansion_relMap_graph]
            simp
          have hmap := g.map_rel (GraphRelation.graph f) (Fin.snoc x (Structure.funMap f x)) hrel
          rw [graphExpansion_relMap_graph] at hmap
          have hinit : Fin.init (g ∘ Fin.snoc x (Structure.funMap f x)) = g ∘ x := by
            ext i
            simp [Fin.init_def]
          rw [hinit] at hmap
          simpa [Function.comp_apply, Fin.snoc_last] using hmap.symm
        map_rel' := fun {_} R x h ↦
          (graphExpansion_relMap_base R (g ∘ x)).mp
            (g.map_rel (GraphRelation.base R) x ((graphExpansion_relMap_base R x).mpr h)) }
    invFun := fun f ↦
      { toFun := f
        map_fun' := fun {_} g ↦ PEmpty.elim g
        map_rel' := fun {_} R x h ↦ by
          cases R with
          | base R₀ =>
            rw [graphExpansion_relMap_base] at h ⊢
            exact f.map_rel R₀ x h
          | @graph k g =>
            rw [graphExpansion_relMap_graph] at h ⊢
            have hinit : Fin.init (f ∘ x) = f ∘ Fin.init x := rfl
            rw [hinit, ← f.map_fun g (Fin.init x), h]
            rfl }
    left_inv := fun g ↦ by ext x; rfl
    right_inv := fun f ↦ by ext x; rfl }

/-- Definitional characterization of applying `homGraphExpansionEquiv`. -/
@[simp, grind =]
theorem homGraphExpansionEquiv_apply (g : @Language.Hom L.graphLanguage M N
    (graphExpansion L M) (graphExpansion L N)) (x : M) :
    homGraphExpansionEquiv L M N g x = g x :=
  (rfl)

/-- Definitional characterization of applying the inverse of `homGraphExpansionEquiv`. -/
@[simp, grind =]
theorem homGraphExpansionEquiv_symm_apply (f : M →[L] N) (x : M) :
    (homGraphExpansionEquiv L M N).symm f x = f x :=
  (rfl)

/-- Existence of a homomorphism between `L`-structures is equivalent to existence of a
homomorphism between their relational graph expansions. -/
theorem nonempty_hom_graphExpansion_iff :
    Nonempty (@Language.Hom L.graphLanguage M N (graphExpansion L M) (graphExpansion L N)) ↔
      Nonempty (M →[L] N) :=
  (homGraphExpansionEquiv L M N).nonempty_congr

/-- Functorial lift of an `L`-embedding `f : N ↪[L] M` to an `L.graphLanguage`-embedding between
graph expansions. -/
def embeddingToGraphExpansion (f : N ↪[L] M) :
    @Language.Embedding L.graphLanguage N M (graphExpansion L N) (graphExpansion L M) :=
  let := graphExpansion L N
  let := graphExpansion L M
  { toEmbedding := f.toEmbedding
    map_fun' := fun {_} g ↦ PEmpty.elim g
    map_rel' := fun {_} R x ↦ by
      cases R with
      | base R₀ =>
        rw [graphExpansion_relMap_base, graphExpansion_relMap_base]
        exact f.map_rel R₀ x
      | @graph k g =>
        rw [graphExpansion_relMap_graph, graphExpansion_relMap_graph]
        have hinit : Fin.init (f ∘ x) = f ∘ Fin.init x := rfl
        change Structure.funMap g (Fin.init (f ∘ x)) = f (x (Fin.last k)) ↔
          Structure.funMap g (Fin.init x) = x (Fin.last k)
        rw [hinit, ← f.map_fun g (Fin.init x)]
        exact f.injective.eq_iff }

/-- Pointwise evaluation of `embeddingToGraphExpansion`. -/
@[simp, grind =]
theorem embeddingToGraphExpansion_apply (f : N ↪[L] M) (x : N) :
    embeddingToGraphExpansion f x = f x :=
  (rfl)

/-- Functorial lift of an `L`-isomorphism `e : M ≃[L] N` to an `L.graphLanguage`-isomorphism
between graph expansions. -/
def equivToGraphExpansion (e : M ≃[L] N) :
    @Language.Equiv L.graphLanguage M N (graphExpansion L M) (graphExpansion L N) :=
  let := graphExpansion L M
  let := graphExpansion L N
  { toEquiv := e.toEquiv
    map_fun' := fun {_} g ↦ PEmpty.elim g
    map_rel' := fun {_} R x ↦ by
      cases R with
      | base R₀ =>
        rw [graphExpansion_relMap_base, graphExpansion_relMap_base]
        exact e.map_rel R₀ x
      | @graph k g =>
        rw [graphExpansion_relMap_graph, graphExpansion_relMap_graph]
        have hinit : Fin.init (e ∘ x) = e ∘ Fin.init x := rfl
        change Structure.funMap g (Fin.init (e ∘ x)) = e (x (Fin.last k)) ↔
          Structure.funMap g (Fin.init x) = x (Fin.last k)
        rw [hinit, ← e.map_fun g (Fin.init x)]
        exact e.injective.eq_iff }

/-- Pointwise evaluation of `equivToGraphExpansion`. -/
@[simp, grind =]
theorem equivToGraphExpansion_apply (e : M ≃[L] N) (x : M) :
    equivToGraphExpansion e x = e x :=
  (rfl)

/-- Pointwise evaluation of the inverse of `equivToGraphExpansion`. -/
@[simp, grind =]
theorem equivToGraphExpansion_symm_apply (e : M ≃[L] N) (y : N) :
    (@Language.Equiv.symm L.graphLanguage M N (graphExpansion L M) (graphExpansion L N)
      (equivToGraphExpansion e)) y = e.symm y :=
  (rfl)

/-- An `L`-isomorphism `e : M ≃[L] N` induces a graph isomorphism between the Gaifman graphs of
the graph expansions `graphExpansion L M` and `graphExpansion L N`. -/
def graphExpansionGaifmanIso (e : M ≃[L] N) :
    (@gaifmanGraph L.graphLanguage M (graphExpansion L M)) ≃g
      (@gaifmanGraph L.graphLanguage N (graphExpansion L N)) :=
  let := graphExpansion L M
  let := graphExpansion L N
  Equiv.gaifmanGraphIso (equivToGraphExpansion e)

/-- Pointwise evaluation of `graphExpansionGaifmanIso`. -/
@[simp, grind =]
theorem graphExpansionGaifmanIso_apply (e : M ≃[L] N) (x : M) :
    graphExpansionGaifmanIso e x = e x :=
  (rfl)

/-- Pointwise evaluation of the inverse of `graphExpansionGaifmanIso`. -/
@[simp, grind =]
theorem graphExpansionGaifmanIso_symm_apply (e : M ≃[L] N) (y : N) :
    (graphExpansionGaifmanIso e).symm y = e.symm y :=
  (rfl)

/-- `L`-isomorphisms preserve Gaifman extended distance in the graph expansion. -/
theorem graphExpansion_edist_equiv_eq (e : M ≃[L] N) (u v : M) :
    (@gaifmanGraph L.graphLanguage N (graphExpansion L N)).edist (e u) (e v) =
      (@gaifmanGraph L.graphLanguage M (graphExpansion L M)).edist u v := by
  simpa only [graphExpansionGaifmanIso_apply] using (graphExpansionGaifmanIso e).edist_eq u v

end GraphExpansionGaifman

/-! ### 2. Relationalization, Fragment Closures, Symbol Occurrence, and `A`-Elementarity -/

section RelationalizeFragment

variable {L : Language.{u, v}}

/-- Image of a set of bounded `L_{ω₁,ω}`-formulas under `BoundedFormulaInf.relationalize`. -/
def relationalizeSet (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    Set (Σ n, L.graphLanguage.BoundedFormulaω Empty n) :=
  (fun p ↦ ⟨p.1, p.2.relationalize⟩) '' S

/-- Definitional unfolding of `relationalizeSet`. -/
theorem relationalizeSet_def (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    relationalizeSet S = (fun p ↦ ⟨p.1, p.2.relationalize⟩) '' S :=
  (rfl)

/-- Membership characterization of `relationalizeSet`. -/
@[grind =]
theorem mem_relationalizeSet_iff {S : Set (Σ n, L.BoundedFormulaω Empty n)}
    {q : Σ n, L.graphLanguage.BoundedFormulaω Empty n} :
    q ∈ relationalizeSet S ↔
      ∃ p ∈ S, (⟨p.1, p.2.relationalize⟩ : Σ n, L.graphLanguage.BoundedFormulaω Empty n) = q :=
  Iff.rfl

/-- Monotonicity of `relationalizeSet`. -/
theorem relationalizeSet_mono {S T : Set (Σ n, L.BoundedFormulaω Empty n)} (h : S ⊆ T) :
    relationalizeSet S ⊆ relationalizeSet T :=
  Set.image_mono h

/-- `relationalizeSet` preserves countability. -/
theorem relationalizeSet_countable {S : Set (Σ n, L.BoundedFormulaω Empty n)} (hS : S.Countable) :
    (relationalizeSet S).Countable :=
  hS.image _

/-- Pullback of a fragment of `L.graphLanguage` along `BoundedFormulaInf.relationalize`. -/
def preimageRelationalize (B : Fragment L.graphLanguage) : Fragment L where
  toSet := { p | (⟨p.1, p.2.relationalize⟩ : Σ n, L.graphLanguage.BoundedFormulaω Empty n) ∈ B }
  imp_left_mem' {n φ ψ} h := by
    change (⟨n, (φ.imp ψ).relationalize⟩ : Σ n, L.graphLanguage.BoundedFormulaω Empty n) ∈ B at h
    rw [BoundedFormulaInf.relationalize_imp] at h
    exact B.imp_left_mem h
  imp_right_mem' {n φ ψ} h := by
    change (⟨n, (φ.imp ψ).relationalize⟩ : Σ n, L.graphLanguage.BoundedFormulaω Empty n) ∈ B at h
    rw [BoundedFormulaInf.relationalize_imp] at h
    exact B.imp_right_mem h
  all_mem' {n φ} h := by
    change (⟨n, φ.all.relationalize⟩ : Σ n, L.graphLanguage.BoundedFormulaω Empty n) ∈ B at h
    rw [BoundedFormulaInf.relationalize_all] at h
    exact B.all_mem h
  iInf_mem' {n φs} h k := by
    change (⟨n, (BoundedFormulaInf.iInf φs).relationalize⟩ :
      Σ n, L.graphLanguage.BoundedFormulaω Empty n) ∈ B at h
    rw [BoundedFormulaInf.relationalize_iInf] at h
    exact B.iInf_mem h k
  iSup_mem' {n φs} h k := by
    change (⟨n, (BoundedFormulaInf.iSup φs).relationalize⟩ :
      Σ n, L.graphLanguage.BoundedFormulaω Empty n) ∈ B at h
    rw [BoundedFormulaInf.relationalize_iSup] at h
    exact B.iSup_mem h k

/-- Membership characterization of `preimageRelationalize`. -/
@[simp, grind =]
theorem mem_preimageRelationalize_iff {B : Fragment L.graphLanguage}
    {p : Σ n, L.BoundedFormulaω Empty n} :
    p ∈ preimageRelationalize B ↔
      (⟨p.1, p.2.relationalize⟩ : Σ n, L.graphLanguage.BoundedFormulaω Empty n) ∈ B := by
  rw [← Fragment.mem_toSet]
  rfl

/-- Galois adjunction characterization between `relationalizeSet` and `preimageRelationalize`. -/
theorem relationalizeSet_subset_iff {S : Set (Σ n, L.BoundedFormulaω Empty n)}
    {B : Fragment L.graphLanguage} :
    relationalizeSet S ⊆ (B : Set (Σ n, L.graphLanguage.BoundedFormulaω Empty n)) ↔
      S ⊆ (preimageRelationalize B : Set (Σ n, L.BoundedFormulaω Empty n)) := by
  rw [relationalizeSet_def, Set.image_subset_iff]
  exact ⟨fun h p hp ↦ mem_preimageRelationalize_iff.mpr (h hp),
    fun h p hp ↦ mem_preimageRelationalize_iff.mp (h hp)⟩

/-- Pulling back a negation-closed fragment along `BoundedFormulaInf.relationalize` preserves
negation closure. -/
theorem preimageRelationalize_negationClosed {B : Fragment L.graphLanguage}
    (hB : B.NegationClosed) : (preimageRelationalize B).NegationClosed where
  not_mem h := by
    rw [mem_preimageRelationalize_iff] at h ⊢
    simpa only [BoundedFormulaInf.relationalize_not] using hB.not_mem h

/-- Relationalization commutes with fragment generation: generating a fragment over `L` before
relationalizing yields the same `L.graphLanguage`-fragment as relationalizing the generators
first. -/
theorem relationalize_preserves_fragmentClosure (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    Fragment.generated
        (relationalizeSet ((Fragment.generated S : Fragment L) :
          Set (Σ n, L.BoundedFormulaω Empty n))) =
      Fragment.generated (relationalizeSet S) := by
  apply le_antisymm
  · rw [Fragment.generated_le_iff, relationalizeSet_subset_iff]
    change Fragment.generated S ≤
      preimageRelationalize (Fragment.generated (relationalizeSet S))
    rw [Fragment.generated_le_iff, ← relationalizeSet_subset_iff]
    exact Fragment.subset_generated (relationalizeSet S)
  · exact Fragment.generated_mono (relationalizeSet_mono (Fragment.subset_generated S))

/-- Relationalization commutes with negation-closed fragment closure. -/
theorem relationalize_preserves_negationClosure (S : Set (Σ n, L.BoundedFormulaω Empty n)) :
    Fragment.negationClosure
        (relationalizeSet ((Fragment.negationClosure S : Fragment L) :
          Set (Σ n, L.BoundedFormulaω Empty n))) =
      Fragment.negationClosure (relationalizeSet S) := by
  apply le_antisymm
  · rw [Fragment.negationClosure_le_iff (Fragment.negationClosed_negationClosure _),
      relationalizeSet_subset_iff]
    change Fragment.negationClosure S ≤
      preimageRelationalize (Fragment.negationClosure (relationalizeSet S))
    rw [Fragment.negationClosure_le_iff
      (preimageRelationalize_negationClosed (Fragment.negationClosed_negationClosure _)),
      ← relationalizeSet_subset_iff]
    exact Fragment.subset_negationClosure (relationalizeSet S)
  · exact Fragment.negationClosure_mono
      (relationalizeSet_mono (Fragment.subset_negationClosure S))

/-- Every formula in the fragment generated by `relationalizeSet S` uses only graph-language
relation symbols corresponding to function and relation symbols occurring in `S`. -/
theorem relationsIn_subset_of_mem_generated_relationalizeSet
    {S : Set (Σ n, L.BoundedFormulaω Empty n)}
    {q : Σ n, L.graphLanguage.BoundedFormulaω Empty n}
    (hq : q ∈ Fragment.generated (relationalizeSet S)) :
    q.2.relationsIn ⊆
      relSym (⋃ p ∈ S, p.2.functionsIn) (⋃ p ∈ S, p.2.relationsIn) := by
  have hgen : Fragment.GeneratedFrom (relationalizeSet S) q :=
    Fragment.mem_generated.mp hq
  clear hq
  induction hgen with
  | base hp =>
    obtain ⟨p, hpS, rfl⟩ := hp
    rw [BoundedFormulaInf.relationsIn_relationalize]
    intro r hr
    rw [relSym_def] at hr ⊢
    rcases hr with ⟨R, hR, rfl⟩ | ⟨f, hf, rfl⟩
    · exact Or.inl ⟨R, Set.mem_biUnion hpS hR, rfl⟩
    · exact Or.inr ⟨f, Set.mem_biUnion hpS hf, rfl⟩
  | imp_left _ ih =>
    intro r hr
    apply ih
    rw [BoundedFormulaInf.relationsIn_imp]
    exact Or.inl hr
  | imp_right _ ih =>
    intro r hr
    apply ih
    rw [BoundedFormulaInf.relationsIn_imp]
    exact Or.inr hr
  | all_body _ ih =>
    intro r hr
    apply ih
    rwa [BoundedFormulaInf.relationsIn_all]
  | @iInf_comp _ _ k _ ih =>
    intro r hr
    apply ih
    rw [BoundedFormulaInf.relationsIn_iInf]
    exact Set.mem_iUnion.mpr ⟨k, hr⟩
  | @iSup_comp _ _ k _ ih =>
    intro r hr
    apply ih
    rw [BoundedFormulaInf.relationsIn_iSup]
    exact Set.mem_iUnion.mpr ⟨k, hr⟩

/-- Every formula in the fragment generated by `relationalizeSet S` mentions no function symbols. -/
theorem functionsIn_eq_empty_of_mem_generated_relationalizeSet
    {S : Set (Σ n, L.BoundedFormulaω Empty n)}
    {q : Σ n, L.graphLanguage.BoundedFormulaω Empty n}
    (hq : q ∈ Fragment.generated (relationalizeSet S)) :
    q.2.functionsIn = ∅ := by
  have hgen : Fragment.GeneratedFrom (relationalizeSet S) q := Fragment.mem_generated.mp hq
  clear hq
  induction hgen with
  | base hp =>
    obtain ⟨p, _, rfl⟩ := hp
    exact BoundedFormulaInf.functionsIn_relationalize p.2
  | imp_left _ ih =>
    rw [BoundedFormulaInf.functionsIn_imp] at ih
    exact Set.eq_empty_of_subset Set.subset_union_left ih
  | imp_right _ ih =>
    rw [BoundedFormulaInf.functionsIn_imp] at ih
    exact Set.eq_empty_of_subset Set.subset_union_right ih
  | all_body _ ih => rwa [BoundedFormulaInf.functionsIn_all] at ih
  | @iInf_comp _ φs k _ ih =>
    rw [BoundedFormulaInf.functionsIn_iInf] at ih
    exact Set.eq_empty_of_subset (Set.subset_iUnion (fun i ↦ (φs i).functionsIn) k) ih
  | @iSup_comp _ φs k _ ih =>
    rw [BoundedFormulaInf.functionsIn_iSup] at ih
    exact Set.eq_empty_of_subset (Set.subset_iUnion (fun i ↦ (φs i).functionsIn) k) ih

/-- If the lifted embedding `embeddingToGraphExpansion f` is elementary for the fragment
generated by `relationalizeSet A`, then `f` is `A`-elementary. -/
theorem aElementary_of_embeddingToGraphExpansion {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (A : Fragment L) (f : N ↪[L] M)
    (h : let := graphExpansion L M; let := graphExpansion L N
      AElementary
        (Fragment.generated
          (relationalizeSet (A : Set (Σ n, L.BoundedFormulaω Empty n))))
        (embeddingToGraphExpansion f)) :
    AElementary A f := by
  let := graphExpansion L M
  let := graphExpansion L N
  rw [aElementary_iff]
  intro n φ hφ a
  have hmem :
      (⟨n, φ.relationalize⟩ : Σ n, L.graphLanguage.BoundedFormulaω Empty n) ∈
        Fragment.generated (relationalizeSet (A : Set (Σ n, L.BoundedFormulaω Empty n))) :=
    Fragment.subset_generated _ ⟨⟨n, φ⟩, hφ, rfl⟩
  have hrel := h.realize_iff hmem a
  rw [BoundedFormulaInf.realize_relationalize, BoundedFormulaInf.realize_relationalize] at hrel
  have hcomp : (embeddingToGraphExpansion f : N → M) ∘ a = (f : N → M) ∘ a :=
    funext fun i ↦ embeddingToGraphExpansion_apply f (a i)
  rwa [hcomp] at hrel

/-- Pulling back `B`-elementarity of `embeddingToGraphExpansion f` along `preimageRelationalize`
yields `(preimageRelationalize B)`-elementarity of `f`. -/
theorem aElementary_preimageRelationalize_of_embedding {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (B : Fragment L.graphLanguage) (f : N ↪[L] M)
    (h : let := graphExpansion L M; let := graphExpansion L N
      AElementary B (embeddingToGraphExpansion f)) :
    AElementary (preimageRelationalize B) f := by
  let := graphExpansion L M
  let := graphExpansion L N
  rw [aElementary_iff]
  intro n φ hφ a
  have hrel := h.realize_iff (mem_preimageRelationalize_iff.mp hφ) a
  rw [BoundedFormulaInf.realize_relationalize, BoundedFormulaInf.realize_relationalize] at hrel
  have hcomp : (embeddingToGraphExpansion f : N → M) ∘ a = (f : N → M) ∘ a :=
    funext fun i ↦ embeddingToGraphExpansion_apply f (a i)
  rwa [hcomp] at hrel

/-- Any `L`-isomorphism lifts to a `B`-elementary embedding between graph expansions for every
fragment `B` of `L.graphLanguage`. -/
theorem aElementary_equivToGraphExpansion {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (B : Fragment L.graphLanguage) (e : N ≃[L] M) :
    let := graphExpansion L M
    let := graphExpansion L N
    AElementary B (equivToGraphExpansion e).toEmbedding := by
  let := graphExpansion L M
  let := graphExpansion L N
  exact Equiv.aElementary B (equivToGraphExpansion e)

end RelationalizeFragment

/-! ### 3. Partial Homomorphisms, Gaifman Balls, and Homomorphism Compactness -/

section PartialHomGaifmanCompact

private lemma hom_edist_le_walk_length {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : M →[L] N) {u v : M}
    (p : (gaifmanGraph L M).Walk u v) :
    (gaifmanGraph L N).edist (f u) (f v) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x z y hxz p' ih =>
    have hstep : (gaifmanGraph L N).edist (f x) (f z) ≤ 1 := by
      rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
      by_cases heq : f x = f z
      · exact Or.inr heq
      · obtain ⟨_, n, R, t, hrel, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hxz
        exact Or.inl ⟨heq, n, R, f ∘ t, f.map_rel R t hrel,
          ⟨i, congrArg f hi⟩, ⟨j, congrArg f hj⟩⟩
    calc (gaifmanGraph L N).edist (f x) (f y)
      _ ≤ (gaifmanGraph L N).edist (f x) (f z) + (gaifmanGraph L N).edist (f z) (f y) :=
        SimpleGraph.edist_triangle
      _ ≤ 1 + p'.length := add_le_add hstep ih
      _ = ((p'.length + 1 : ℕ) : ℕ∞) := by push_cast; ac_rfl

/-- Any `L`-homomorphism (not assumed injective) cannot increase Gaifman extended distance. -/
theorem hom_edist_gaifmanGraph_le {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : M →[L] N) (u v : M) :
    (gaifmanGraph L N).edist (f u) (f v) ≤ (gaifmanGraph L M).edist u v := by
  by_cases htop : (gaifmanGraph L M).edist u v = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
    rw [← hp]
    exact hom_edist_le_walk_length f p

/-- A partial homomorphism over a relational language (without injectivity) cannot increase
Gaifman extended distance relative to the induced substructure on its domain `S`. -/
theorem partialHom_edist_le {L : Language.{u, v}} [L.IsRelational] {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {S : Set M} (f : PartialHom L M N S)
    (u v : PaperLib.FirstOrder.Language.Substructure.ofSet L S) :
    (gaifmanGraph L N).edist (f u) (f v) ≤
      (gaifmanGraph L (PaperLib.FirstOrder.Language.Substructure.ofSet L S)).edist u v :=
  hom_edist_gaifmanGraph_le f u v

/-- A single-center tuple ball `gaifmanTupleBall L M ![c] R` coincides with
`gaifmanBall L M c R`. -/
private lemma gaifmanTupleBall_single {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (c : M) (R : ℕ) :
    gaifmanTupleBall L M ![c] R = gaifmanBall L M c R := by
  ext y
  simp only [mem_gaifmanTupleBall_iff, mem_gaifmanBall_iff]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    exact hi
  · intro hy
    exact ⟨0, hy⟩

/-- Partial homomorphisms preserve closed Gaifman balls inside their domain: if
`gaifmanBall L M c R ⊆ S` and `r ≤ R`, then any `f : PartialHom L M N S` maps every element of
`gaifmanBall L M c r` into `gaifmanBall L N (f ⟨c, ...⟩) r`. -/
theorem partialHom_preserves_gaifmanBall_radius {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {S : Set M} (f : PartialHom L M N S) {c y : M} {r R : ℕ}
    (hS : gaifmanBall L M c R ⊆ S) (hr : r ≤ R) (hy : y ∈ gaifmanBall L M c r) :
    f ⟨y, hS (gaifmanBall_mono hr hy)⟩ ∈
      gaifmanBall L N (f ⟨c, hS (self_mem_gaifmanBall L M c R)⟩) r := by
  have hle : gaifmanBallSubstructure L M ![c] R ≤
      PaperLib.FirstOrder.Language.Substructure.ofSet L S := by
    intro x hx
    have hx' : x ∈ gaifmanBall L M c R := by
      have : x ∈ gaifmanTupleBall L M ![c] R := hx
      rwa [gaifmanTupleBall_single] at this
    exact hS hx'
  let g : gaifmanBallSubstructure L M ![c] R →[L] N :=
    f.comp (Substructure.inclusion hle).toHom
  let c' : gaifmanBallSubstructure L M ![c] R :=
    ⟨c, apply_mem_gaifmanBallSubstructure L M ![c] R 0⟩
  let y' : gaifmanBallSubstructure L M ![c] R :=
    ⟨y, mem_gaifmanBallSubstructure_iff.mpr ⟨0, gaifmanBall_mono hr hy⟩⟩
  have hgc : g c' = f ⟨c, hS (self_mem_gaifmanBall L M c R)⟩ := rfl
  have hgy : g y' = f ⟨y, hS (gaifmanBall_mono hr hy)⟩ := rfl
  rw [mem_gaifmanBall_iff, ← hgc, ← hgy]
  calc (gaifmanGraph L N).edist (g c') (g y')
    _ ≤ (gaifmanGraph L (gaifmanBallSubstructure L M ![c] R)).edist c' y' :=
      hom_edist_gaifmanGraph_le g c' y'
    _ = (gaifmanGraph L M).edist c y :=
      edist_gaifmanBallSubstructure_single_center_eq c R y'
    _ ≤ r := hy

/-- Restriction variant of `partialHom_preserves_gaifmanBall_radius`: restricting `f` to a subset
`V ⊆ S` still containing `gaifmanBall L M c R` preserves closed Gaifman balls of radius `r ≤ R`. -/
theorem partialHom_restrict_preserves_gaifmanBall_radius {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {V S : Set M} (hVS : V ⊆ S) (f : PartialHom L M N S) {c y : M} {r R : ℕ}
    (hV : gaifmanBall L M c R ⊆ V) (hr : r ≤ R) (hy : y ∈ gaifmanBall L M c r) :
    PartialHom.restrict hVS f ⟨y, hV (gaifmanBall_mono hr hy)⟩ ∈
      gaifmanBall L N (PartialHom.restrict hVS f ⟨c, hV (self_mem_gaifmanBall L M c R)⟩) r :=
  partialHom_preserves_gaifmanBall_radius (PartialHom.restrict hVS f) hV hr hy

/-- Global `L`-homomorphisms (without assuming injectivity or relationality) map closed Gaifman
balls of radius `r` into closed Gaifman balls of radius `r`. -/
theorem hom_preserves_gaifmanBall_radius {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : M →[L] N) {c y : M} {r : ℕ}
    (hy : y ∈ gaifmanBall L M c r) :
    f y ∈ gaifmanBall L N (f c) r :=
  le_trans (hom_edist_gaifmanGraph_le f c y) hy

/-- De Bruijn–Erdős homomorphism compactness for arbitrary (possibly functional) languages `L`:
if `A` is finite and every finite subset of `X` admits a partial homomorphism between the
relational graph expansions `graphExpansion L X` and `graphExpansion L A`, then there exists a
global `L`-homomorphism `X →[L] A`. -/
theorem exists_hom_of_finite_graphExpansion_partialHom {L : Language.{u, v}}
    {X : Type w'} {A : Type w} [L.Structure X] [L.Structure A] [Finite A]
    (h : ∀ S : Set X, S.Finite →
      Nonempty (@PartialHom L.graphLanguage X A (graphExpansion L X) (graphExpansion L A) _ S)) :
    Nonempty (X →[L] A) := by
  let := graphExpansion L X
  let := graphExpansion L A
  have hgraph : Nonempty (@Language.Hom L.graphLanguage X A
      (graphExpansion L X) (graphExpansion L A)) :=
    exists_hom_of_finite_substructures h
  exact (nonempty_hom_graphExpansion_iff).mp hgraph

/-- Tychonoff compactness extension theorem for partial homomorphisms: if `A` is finite over a
relational language `L` and a fixed partial homomorphism `f₀ : PartialHom L X A S₀` extends to
`S₀ ∪ F` for every finite subset `F : Set X`, then `f₀` extends to a global homomorphism
`g : X →[L] A`. -/
theorem exists_hom_extending_partialHom_of_finite {L : Language.{u, v}} [L.IsRelational]
    {X : Type w'} {A : Type w} [L.Structure X] [L.Structure A] [Finite A]
    {S₀ : Set X} (f₀ : PartialHom L X A S₀)
    (h : ∀ F : Set X, F.Finite →
      ∃ f : PartialHom L X A (S₀ ∪ F), PartialHom.restrict Set.subset_union_left f = f₀) :
    ∃ g : X →[L] A, PartialHom.ofGlobal g S₀ = f₀ := by
  by_cases hA : Nonempty A
  · obtain ⟨a₀⟩ := hA
    let _ : TopologicalSpace A := ⊥
    have : DiscreteTopology A := ⟨rfl⟩
    let Idx :=
      (Σ (n : ℕ) (R : L.Relations n), { t : Fin n → X // Structure.RelMap R t }) ⊕
        PaperLib.FirstOrder.Language.Substructure.ofSet L S₀
    let C : Idx → Set (X → A) := fun c ↦
      match c with
      | .inl ⟨_, R, ⟨t, _⟩⟩ => { g : X → A | Structure.RelMap R (g ∘ t) }
      | .inr x => { g : X → A | g x.1 = f₀ x }
    have hclosed : ∀ c : Idx, IsClosed (C c) := by
      rintro (⟨n, R, ⟨t, _⟩⟩ | x)
      · have hev : Continuous (fun (g : X → A) (i : Fin n) ↦ g (t i)) :=
          continuous_pi fun i ↦ continuous_apply (t i)
        exact (isClosed_discrete { y : Fin n → A | Structure.RelMap R y }).preimage hev
      · exact (isClosed_discrete ({f₀ x} : Set A)).preimage (f := fun g : X → A ↦ g x.1)
          (continuous_apply x.1)
    have hfip : ∀ s : Finset Idx, (⋂ c ∈ s, C c).Nonempty := fun s ↦ by
      let pts : Idx → Set X := fun c ↦
        match c with
        | .inl ⟨_, _, ⟨t, _⟩⟩ => Set.range t
        | .inr _ => ∅
      let F : Set X := ⋃ c ∈ (s : Set Idx), pts c
      have hFfin : F.Finite := s.finite_toSet.biUnion fun c _ ↦ by
        rcases c with ⟨_, _, ⟨t, _⟩⟩ | _
        · exact Set.finite_range t
        · exact Set.finite_empty
      obtain ⟨f, hf⟩ := h F hFfin
      classical
      refine ⟨fun x ↦ if hx : x ∈ S₀ ∪ F then f ⟨x, hx⟩ else a₀, Set.mem_iInter₂.mpr ?_⟩
      rintro (⟨n, R, ⟨t, ht⟩⟩ | x) hc
      · let t' : Fin n → PaperLib.FirstOrder.Language.Substructure.ofSet L (S₀ ∪ F) :=
          fun i ↦ ⟨t i, Or.inr (Set.mem_biUnion hc ⟨i, rfl⟩)⟩
        have ht' : Structure.RelMap R t' :=
          (PaperLib.FirstOrder.Language.Substructure.relMap_ofSet R t').mpr ht
        have hmap : Structure.RelMap R (f ∘ t') := f.map_rel R t' ht'
        have heq :
            ((fun x ↦ if hx : x ∈ S₀ ∪ F then f ⟨x, hx⟩ else a₀) ∘ t) = f ∘ t' := by
          ext i
          dsimp only [Function.comp_apply]
          split_ifs with hx
          · rfl
          · exact (hx (Or.inr (Set.mem_biUnion hc ⟨i, rfl⟩))).elim
        change Structure.RelMap R ((fun x ↦ if hx : x ∈ S₀ ∪ F then f ⟨x, hx⟩ else a₀) ∘ t)
        rwa [heq]
      · change (if hx : x.1 ∈ S₀ ∪ F then f ⟨x.1, hx⟩ else a₀) = f₀ x
        have hx : x.1 ∈ S₀ ∪ F := Or.inl x.2
        split_ifs
        exact congrArg (fun (h'' : PartialHom L X A S₀) ↦ h'' x) hf
    obtain ⟨g, hg⟩ := CompactSpace.iInter_nonempty hclosed hfip
    refine ⟨⟨g, fun {_} F ↦ isEmptyElim F,
      fun {n} R t ht ↦ Set.mem_iInter.mp hg (.inl ⟨n, R, ⟨t, ht⟩⟩)⟩, ?_⟩
    ext x
    exact Set.mem_iInter.mp hg (.inr x)
  · have : IsEmpty A := not_nonempty_iff.mp hA
    by_cases hX : Nonempty X
    · obtain ⟨x₀⟩ := hX
      obtain ⟨f, _⟩ := h ({x₀} : Set X) (Set.finite_singleton x₀)
      exact isEmptyElim (f ⟨x₀, Or.inr (Set.mem_singleton x₀)⟩)
    · have : IsEmpty X := not_nonempty_iff.mp hX
      obtain ⟨f, _⟩ := h (∅ : Set X) Set.finite_empty
      refine ⟨⟨isEmptyElim, fun {_} F ↦ isEmptyElim F, fun {n} R x hx ↦ ?_⟩, ?_⟩
      · cases n with
        | zero =>
          let x' : Fin 0 → PaperLib.FirstOrder.Language.Substructure.ofSet L (S₀ ∪ ∅) := finZeroElim
          have hx' : Structure.RelMap R x' := by
            rw [PaperLib.FirstOrder.Language.Substructure.relMap_ofSet]
            convert hx
          convert f.map_rel R x' hx' using 1
        | succ _ => exact isEmptyElim (x 0)
      · ext x
        exact isEmptyElim x.1

/-- Direct-limit gluing of a compatible `Finset`-indexed family of partial homomorphisms into an
arbitrary target structure `A` (no finiteness assumption on `A`). -/
def homOfCompatiblePartialHom {L : Language.{u, v}} [L.IsRelational]
    {X : Type w'} {A : Type w} [L.Structure X] [L.Structure A]
    (F : ∀ s : Finset X, PartialHom L X A (s : Set X))
    (hcompat : ∀ {s t : Finset X} (hst : s ⊆ t),
      PartialHom.restrict (Finset.coe_subset.mpr hst) (F t) = F s) :
    X →[L] A where
  toFun x := F {x} ⟨x, by simp⟩
  map_fun' {_} f := isEmptyElim f
  map_rel' {n} R t ht := by
    classical
    let s : Finset X := Finset.univ.image t
    let t' : Fin n → PaperLib.FirstOrder.Language.Substructure.ofSet L (s : Set X) :=
      fun i ↦ ⟨t i, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩
    have ht' : Structure.RelMap R t' :=
      (PaperLib.FirstOrder.Language.Substructure.relMap_ofSet R t').mpr ht
    have hmap : Structure.RelMap R (F s ∘ t') := (F s).map_rel R t' ht'
    have heq : (fun i ↦ F {t i} ⟨t i, by simp⟩) = F s ∘ t' := by
      ext i
      have hsub : ({t i} : Finset X) ⊆ s :=
        Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      have hres := congrArg
        (fun (h : PartialHom L X A (({t i} : Finset X) : Set X)) ↦ h ⟨t i, by simp⟩)
        (hcompat hsub)
      exact hres.symm
    change Structure.RelMap R (fun i ↦ F {t i} ⟨t i, by simp⟩)
    rwa [heq]

/-- Pointwise evaluation of `homOfCompatiblePartialHom`. -/
@[simp, grind =]
theorem homOfCompatiblePartialHom_apply {L : Language.{u, v}} [L.IsRelational]
    {X : Type w'} {A : Type w} [L.Structure X] [L.Structure A]
    (F : ∀ s : Finset X, PartialHom L X A (s : Set X))
    (hcompat : ∀ {s t : Finset X} (hst : s ⊆ t),
      PartialHom.restrict (Finset.coe_subset.mpr hst) (F t) = F s)
    (x : X) :
    homOfCompatiblePartialHom F hcompat x = F {x} ⟨x, by simp⟩ :=
  (rfl)

/-- Restricting `homOfCompatiblePartialHom F hcompat` to any finite set `s : Finset X` recovers
`F s`. -/
theorem partialHom_ofGlobal_homOfCompatiblePartialHom {L : Language.{u, v}} [L.IsRelational]
    {X : Type w'} {A : Type w} [L.Structure X] [L.Structure A]
    (F : ∀ s : Finset X, PartialHom L X A (s : Set X))
    (hcompat : ∀ {s t : Finset X} (hst : s ⊆ t),
      PartialHom.restrict (Finset.coe_subset.mpr hst) (F t) = F s)
    (s : Finset X) :
    PartialHom.ofGlobal (homOfCompatiblePartialHom F hcompat) (s : Set X) = F s := by
  ext x
  have hsub : ({x.1} : Finset X) ⊆ s := Finset.singleton_subset_iff.mpr (Finset.mem_coe.mp x.2)
  have hres := congrArg
    (fun (h : PartialHom L X A (({x.1} : Finset X) : Set X)) ↦ h ⟨x.1, by simp⟩)
    (hcompat hsub)
  exact hres.symm

/-- Uniqueness of a global homomorphism extending a compatible `Finset`-indexed family of partial
homomorphisms. -/
theorem homOfCompatiblePartialHom_unique {L : Language.{u, v}} [L.IsRelational]
    {X : Type w'} {A : Type w} [L.Structure X] [L.Structure A]
    (F : ∀ s : Finset X, PartialHom L X A (s : Set X))
    (hcompat : ∀ {s t : Finset X} (hst : s ⊆ t),
      PartialHom.restrict (Finset.coe_subset.mpr hst) (F t) = F s)
    (g : X →[L] A)
    (hg : ∀ s : Finset X, PartialHom.ofGlobal g (s : Set X) = F s) :
    g = homOfCompatiblePartialHom F hcompat := by
  ext x
  have hres := congrArg
    (fun (h : PartialHom L X A (({x} : Finset X) : Set X)) ↦ h ⟨x, by simp⟩) (hg {x})
  exact hres

/-- Local-to-global homomorphism compactness from Gaifman tuple balls: if `A` is finite over a
relational language `L` and every closed Gaifman `r`-ball around a finite tuple in `X` admits a
partial homomorphism into `A`, then `X` admits a global homomorphism into `A`. -/
theorem exists_hom_of_gaifmanTupleBall_partialHom {L : Language.{u, v}} [L.IsRelational]
    {X : Type w'} {A : Type w} [L.Structure X] [L.Structure A] [Finite A] (r : ℕ)
    (h : ∀ (n : ℕ) (a : Fin n → X), Nonempty (PartialHom L X A (gaifmanTupleBall L X a r))) :
    Nonempty (X →[L] A) := by
  refine exists_hom_of_finite_substructures fun S hS ↦ ?_
  have _ : Finite S := hS.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
  let a : Fin n → X := fun i ↦ (e.symm i).1
  obtain ⟨f⟩ := h n a
  have hsub : S ⊆ gaifmanTupleBall L X a r := by
    intro x hx
    have hmem0 : x ∈ gaifmanTupleBall L X a 0 := by
      rw [gaifmanTupleBall_zero]
      exact ⟨e ⟨x, hx⟩, by simp [a]⟩
    exact gaifmanTupleBall_mono a (Nat.zero_le r) hmem0
  exact ⟨PartialHom.restrict hsub f⟩

end PartialHomGaifmanCompact

/-! ### 4. $\lambda$-Saturation, Back-and-Forth Steps, and Karp Infinitary Equivalence -/

section SaturationKarpBridge

/-- For any countable $\aleph_0$-saturated structure `M`, the left and right tuples produced by
`IsLambdaSaturated.bfStep` are conjugate by an `L`-automorphism of `M`. -/
theorem exists_aut_bfStep_eq {L : Language.{u, v}} {M : Type w} [L.Structure M] [Countable M]
    (hsat : L.IsLambdaSaturated M ℵ₀) (enum : ℕ → M) {I : Type w} [Finite I] (n : ℕ)
    (s : IsLambdaSaturated.BFState (L := L) (M := M) I n) :
    ∃ σ : M ≃[L] M,
      σ ∘ (IsLambdaSaturated.bfStep hsat enum n s).1.1 =
        (IsLambdaSaturated.bfStep hsat enum n s).1.2 := by
  have hhom := hsat.isStronglyElementarilyHomogeneous_aleph0
  have hcard : #(IsLambdaSaturated.BackAndForthIdx I (n + 1)) < ℵ₀ :=
    Cardinal.lt_aleph0_of_finite _
  exact isStronglyElementarilyHomogeneous_iff.mp hhom hcard
    (IsLambdaSaturated.bfStep hsat enum n s).1.1
    (IsLambdaSaturated.bfStep hsat enum n s).1.2
    (IsLambdaSaturated.bfStep hsat enum n s).2

/-- In a countable $\aleph_0$-saturated structure `M`, the tuples produced by
`IsLambdaSaturated.bfStep` satisfy the same infinitary `L_{∞,ω}`-formulas for every branching
index type `κ`. -/
theorem lambdaSaturated_bfStep_preserves_infinitary {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Countable M] (hsat : L.IsLambdaSaturated M ℵ₀) (enum : ℕ → M)
    {I : Type w} [Finite I] (n : ℕ) (s : IsLambdaSaturated.BFState (L := L) (M := M) I n)
    {κ : Type uκ} (φ : L.FormulaInf κ (IsLambdaSaturated.BackAndForthIdx I (n + 1))) :
    φ.Realize (IsLambdaSaturated.bfStep hsat enum n s).1.1 ↔
      φ.Realize (IsLambdaSaturated.bfStep hsat enum n s).1.2 := by
  obtain ⟨σ, hσ⟩ := exists_aut_bfStep_eq hsat enum n s
  rw [← hσ]
  exact (StrongHomClass.realize_formulaInf σ φ).symm

/-- Bounded-formula variant of `lambdaSaturated_bfStep_preserves_infinitary`: there exists an
automorphism `σ : M ≃[L] M` transporting the stage-`(n + 1)` left tuple to the right tuple and
preserving realization of every infinitary bounded formula on all bound-variable tuples. -/
theorem lambdaSaturated_bfStep_preserves_boundedFormulaInf {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Countable M] (hsat : L.IsLambdaSaturated M ℵ₀) (enum : ℕ → M)
    {I : Type w} [Finite I] (n : ℕ) (s : IsLambdaSaturated.BFState (L := L) (M := M) I n) :
    ∃ σ : M ≃[L] M,
      σ ∘ (IsLambdaSaturated.bfStep hsat enum n s).1.1 =
        (IsLambdaSaturated.bfStep hsat enum n s).1.2 ∧
      ∀ {κ : Type uκ} {m : ℕ}
        (φ : L.BoundedFormulaInf κ (IsLambdaSaturated.BackAndForthIdx I (n + 1)) m)
        (xs : Fin m → M),
        φ.Realize (IsLambdaSaturated.bfStep hsat enum n s).1.1 xs ↔
          φ.Realize (IsLambdaSaturated.bfStep hsat enum n s).1.2 (σ ∘ xs) := by
  obtain ⟨σ, hσ⟩ := exists_aut_bfStep_eq hsat enum n s
  refine ⟨σ, hσ, fun φ xs ↦ ?_⟩
  rw [← hσ]
  exact (StrongHomClass.realize_boundedFormulaInf σ φ).symm

/-- Stage-`n` variant for `IsLambdaSaturated.bfSeq`: at every stage `n`, the left and right
tuples of `bfSeq` are conjugate by an `L`-automorphism of `M`. -/
theorem exists_aut_bfSeq_eq {L : Language.{u, v}} {M : Type w} [L.Structure M] [Countable M]
    (hsat : L.IsLambdaSaturated M ℵ₀) (enum : ℕ → M) {I : Type w} [Finite I]
    (a b : I → M) (hab : L.ElementarilyEquivalentOnTuples a b) (n : ℕ) :
    ∃ σ : M ≃[L] M,
      σ ∘ (IsLambdaSaturated.bfSeq hsat enum a b hab n).1.1 =
        (IsLambdaSaturated.bfSeq hsat enum a b hab n).1.2 := by
  have hhom := hsat.isStronglyElementarilyHomogeneous_aleph0
  have hcard : #(IsLambdaSaturated.BackAndForthIdx I n) < ℵ₀ :=
    Cardinal.lt_aleph0_of_finite _
  exact isStronglyElementarilyHomogeneous_iff.mp hhom hcard
    (IsLambdaSaturated.bfSeq hsat enum a b hab n).1.1
    (IsLambdaSaturated.bfSeq hsat enum a b hab n).1.2
    (IsLambdaSaturated.bfSeq hsat enum a b hab n).2

/-- At every stage `n`, the left and right tuples of `IsLambdaSaturated.bfSeq` satisfy the same
infinitary `L_{∞,ω}`-formulas for every branching index type `κ`. -/
theorem lambdaSaturated_bfSeq_preserves_infinitary {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Countable M] (hsat : L.IsLambdaSaturated M ℵ₀) (enum : ℕ → M)
    {I : Type w} [Finite I] (a b : I → M) (hab : L.ElementarilyEquivalentOnTuples a b) (n : ℕ)
    {κ : Type uκ} (φ : L.FormulaInf κ (IsLambdaSaturated.BackAndForthIdx I n)) :
    φ.Realize (IsLambdaSaturated.bfSeq hsat enum a b hab n).1.1 ↔
      φ.Realize (IsLambdaSaturated.bfSeq hsat enum a b hab n).1.2 := by
  obtain ⟨σ, hσ⟩ := exists_aut_bfSeq_eq hsat enum a b hab n
  rw [← hσ]
  exact (StrongHomClass.realize_formulaInf σ φ).symm

/-- Reindexing invariance of `ElementarilyEquivalentOnTuples` along any map `g : J → I`. -/
private lemma elementarilyEquivalentOnTuples_comp {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {I J : Type*} {a : I → M} {b : I → N}
    (hab : L.ElementarilyEquivalentOnTuples a b) (g : J → I) :
    L.ElementarilyEquivalentOnTuples (a ∘ g) (b ∘ g) := by
  rw [elementarilyEquivalentOnTuples_iff] at hab ⊢
  intro φ
  have hM : Formula.Realize (BoundedFormula.mapFreeVar g φ) a ↔ φ.Realize (a ∘ g) :=
    BoundedFormula.realize_mapFreeVar g φ a default
  have hN : Formula.Realize (BoundedFormula.mapFreeVar g φ) b ↔ φ.Realize (b ∘ g) :=
    BoundedFormula.realize_mapFreeVar g φ b default
  exact hM.symm.trans ((hab (BoundedFormula.mapFreeVar g φ)).trans hN)

/-- The set of pairs of finite tuples `(a, b)` in `M × N` that have the same first-order type
(`ElementarilyEquivalentOnTuples`). -/
def elemEquivTupleSet (L : Language.{u, v}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] : Set (Σ n, (Fin n → M) × (Fin n → N)) :=
  { p | L.ElementarilyEquivalentOnTuples p.2.1 p.2.2 }

/-- Definitional unfolding of `elemEquivTupleSet`. -/
theorem elemEquivTupleSet_def (L : Language.{u, v}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] :
    elemEquivTupleSet L M N = { p | L.ElementarilyEquivalentOnTuples p.2.1 p.2.2 } :=
  (rfl)

/-- Membership characterization of `elemEquivTupleSet`. -/
@[simp, grind =]
theorem mem_elemEquivTupleSet_iff {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {p : Σ n, (Fin n → M) × (Fin n → N)} :
    p ∈ elemEquivTupleSet L M N ↔ L.ElementarilyEquivalentOnTuples p.2.1 p.2.2 :=
  Iff.rfl

/-- Over a relational language, if `M` and `N` are elementarily equivalent and each is
$\lambda$-saturated for some infinite cardinal ($\ge \aleph_0$), then `elemEquivTupleSet L M N`
forms a Karp tuple back-and-forth system (with no countability hypothesis on `M` or `N`). -/
theorem isTupleBFSystem_elemEquivTupleSet {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {lamM : Cardinal.{w}} {lamN : Cardinal.{w'}}
    (hlamM : ℵ₀ ≤ lamM) (hlamN : ℵ₀ ≤ lamN)
    (hsatM : L.IsLambdaSaturated M lamM) (hsatN : L.IsLambdaSaturated N lamN)
    (hMN : M ≅[L] N) :
    TauCeti.IsTupleBFSystem (L := L) (elemEquivTupleSet L M N) where
  empty_mem := (elementarilyEquivalentOnTuples_of_isEmpty_iff Fin.elim0 Fin.elim0).mpr hMN
  sameAtomicType {n} {a} {b} hab := by
    rw [TauCeti.sameAtomicType_iff]
    constructor
    · intro i j
      have h := elementarilyEquivalentOnTuples_iff.mp hab
        ((Term.var (Sum.inl i)).bdEqual (Term.var (Sum.inl j)))
      simpa [Formula.Realize, BoundedFormula.realize_bdEqual] using h
    · intro k r f
      have h := elementarilyEquivalentOnTuples_iff.mp hab
        (r.boundedFormula (fun j ↦ Term.var (Sum.inl (f j))))
      simpa [Formula.Realize, BoundedFormula.realize_rel, Function.comp_def] using h
  forth {n} {a} {b} hab x := by
    have hcard : #(ULift.{w'} (Fin n)) < lamN :=
      lt_of_lt_of_le (Cardinal.lt_aleph0_of_finite _) hlamN
    have hab' : L.ElementarilyEquivalentOnTuples
        (b ∘ (ULift.down : ULift.{w'} (Fin n) → Fin n))
        (a ∘ (ULift.down : ULift.{w'} (Fin n) → Fin n)) :=
      (elementarilyEquivalentOnTuples_comp hab ULift.down).symm
    obtain ⟨y, hy⟩ := hsatN.exists_elementarilyEquivalentOnTuples_extend (κ := Unit)
      hcard (b ∘ ULift.down) (a ∘ ULift.down) hab' x
    let e : Fin (n + 1) → ULift.{w'} (Fin n) ⊕ Unit :=
      Fin.lastCases (Sum.inr ()) (fun i ↦ Sum.inl (ULift.up i))
    have hcomp := (elementarilyEquivalentOnTuples_comp hy e).symm
    have ha : (Sum.elim (a ∘ ULift.down) (fun _ : Unit ↦ x)) ∘ e = Fin.snoc a x := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [e]
      · simp [e]
    have hb : (Sum.elim (b ∘ ULift.down) (fun _ : Unit ↦ y)) ∘ e = Fin.snoc b y := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [e]
      · simp [e]
    rw [ha, hb] at hcomp
    exact ⟨y, hcomp⟩
  back {n} {a} {b} hab y := by
    have hcard : #(ULift.{w} (Fin n)) < lamM :=
      lt_of_lt_of_le (Cardinal.lt_aleph0_of_finite _) hlamM
    have hab' : L.ElementarilyEquivalentOnTuples
        (a ∘ (ULift.down : ULift.{w} (Fin n) → Fin n))
        (b ∘ (ULift.down : ULift.{w} (Fin n) → Fin n)) :=
      elementarilyEquivalentOnTuples_comp hab ULift.down
    obtain ⟨x, hx⟩ := hsatM.exists_elementarilyEquivalentOnTuples_extend (κ := Unit)
      hcard (a ∘ ULift.down) (b ∘ ULift.down) hab' y
    let e : Fin (n + 1) → ULift.{w} (Fin n) ⊕ Unit :=
      Fin.lastCases (Sum.inr ()) (fun i ↦ Sum.inl (ULift.up i))
    have hcomp := elementarilyEquivalentOnTuples_comp hx e
    have ha : (Sum.elim (a ∘ ULift.down) (fun _ : Unit ↦ x)) ∘ e = Fin.snoc a x := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [e]
      · simp [e]
    have hb : (Sum.elim (b ∘ ULift.down) (fun _ : Unit ↦ y)) ∘ e = Fin.snoc b y := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [e]
      · simp [e]
    rw [ha, hb] at hcomp
    exact ⟨x, hcomp⟩

/-- Elementarily equivalent $\lambda$-saturated structures (with $\lambda \ge \aleph_0$) over a
relational language are potentially isomorphic in Karp's sense, without countability. -/
theorem potentialIso_of_isLambdaSaturated {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {lamM : Cardinal.{w}} {lamN : Cardinal.{w'}}
    (hlamM : ℵ₀ ≤ lamM) (hlamN : ℵ₀ ≤ lamN)
    (hsatM : L.IsLambdaSaturated M lamM) (hsatN : L.IsLambdaSaturated N lamN)
    (hMN : M ≅[L] N) :
    TauCeti.PotentialIso (L := L) M N :=
  (isTupleBFSystem_elemEquivTupleSet hlamM hlamN hsatM hsatN hMN).potentialIso

/-- Elementarily equivalent $\lambda$-saturated structures (with $\lambda \ge \aleph_0$) over a
relational language satisfy full `L_{∞,ω}`-equivalence `TauCeti.InfEquivW`. -/
theorem infEquivW_of_isLambdaSaturated {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {lamM : Cardinal.{w}} {lamN : Cardinal.{w'}}
    (hlamM : ℵ₀ ≤ lamM) (hlamN : ℵ₀ ≤ lamN)
    (hsatM : L.IsLambdaSaturated M lamM) (hsatN : L.IsLambdaSaturated N lamN)
    (hMN : M ≅[L] N) :
    TauCeti.InfEquivW (L := L) M N :=
  TauCeti.karp_theorem.mp (potentialIso_of_isLambdaSaturated hlamM hlamN hsatM hsatN hMN)

/-- Elementarily equivalent $\lambda$-saturated structures (with $\lambda \ge \aleph_0$) over a
relational language satisfy `L_{∞,ω}`-equivalence at every branching index carrier `κ`. -/
theorem infEquivAt_of_isLambdaSaturated {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {lamM : Cardinal.{w}} {lamN : Cardinal.{w'}}
    (hlamM : ℵ₀ ≤ lamM) (hlamN : ℵ₀ ≤ lamN)
    (hsatM : L.IsLambdaSaturated M lamM) (hsatN : L.IsLambdaSaturated N lamN)
    (hMN : M ≅[L] N) (κ : Type uκ) :
    TauCeti.InfEquivAt (L := L) κ M N :=
  (potentialIso_of_isLambdaSaturated hlamM hlamN hsatM hsatN hMN).infEquivAt κ

/-- Countable uniqueness corollary via Karp's theorem: countable elementarily equivalent
$\lambda$-saturated structures ($\lambda \ge \aleph_0$) over a relational language are
isomorphic. -/
theorem nonempty_equiv_of_countable_isLambdaSaturated {L : Language.{u, v}} [L.IsRelational]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    [Countable M] [Countable N]
    {lamM : Cardinal.{w}} {lamN : Cardinal.{w'}}
    (hlamM : ℵ₀ ≤ lamM) (hlamN : ℵ₀ ≤ lamN)
    (hsatM : L.IsLambdaSaturated M lamM) (hsatN : L.IsLambdaSaturated N lamN)
    (hMN : M ≅[L] N) :
    Nonempty (M ≃[L] N) :=
  TauCeti.countable_infEquivAt_nat_iff_iso.mp
    (infEquivAt_of_isLambdaSaturated hlamM hlamN hsatM hsatN hMN ℕ)

end SaturationKarpBridge

/-! ### 5. Concrete Non-Degenerate Witnesses -/

section NonDegenerateWitnesses

/-- Positive non-degenerate witness on `Fin 3` with the cyclic unary successor `x ↦ x + 1`:
the original Gaifman graph is discrete (`⊥`), whereas in the relational graph expansion `0` and
`1` become adjacent and the depth-`2` term `f(f(v))` sends `0` to `2` inside the radius-`2`
graph-expansion Gaifman ball around `0`. -/
private theorem exists_graphExpansion_gaifmanGraph_strict_witness :
    ∃ (L : Language.{0, 0}) (_ : L.Structure (Fin 3)) (t : L.Term Unit),
      ¬ (gaifmanGraph L (Fin 3)).Adj 0 1 ∧
      (@gaifmanGraph L.graphLanguage (Fin 3) (graphExpansion L (Fin 3))).Adj 0 1 ∧
      termDepth t = 2 ∧
      t.realize (fun _ ↦ (0 : Fin 3)) = 2 ∧
      t.realize (fun _ ↦ (0 : Fin 3)) ∈
        @gaifmanBall L.graphLanguage (Fin 3) (graphExpansion L (Fin 3)) 0 (termDepth t) := by
  let L : Language.{0, 0} := ⟨fun | 1 => PUnit | _ => PEmpty, fun _ ↦ PEmpty⟩
  let S : L.Structure (Fin 3) :=
    { funMap := fun {n} f x ↦ match n, f with | 1, PUnit.unit => x 0 + 1
      RelMap := fun {_} r ↦ PEmpty.elim r }
  let _ : L.Structure (Fin 3) := S
  let t : L.Term Unit :=
    Term.func (L := L) (l := 1) PUnit.unit
      ![Term.func (L := L) (l := 1) PUnit.unit ![Term.var ()] ]
  have hnot : ¬ (gaifmanGraph L (Fin 3)).Adj 0 1 := fun ⟨_, _, r, _⟩ ↦ PEmpty.elim r
  have hadj : (@gaifmanGraph L.graphLanguage (Fin 3) (graphExpansion L (Fin 3))).Adj 0 1 := by
    rw [graphExpansion_gaifmanGraph_adj_iff]
    refine Or.inr ⟨by decide, 1, PUnit.unit, ![0], Or.inl ⟨0, rfl⟩, Or.inr ?_⟩
    decide
  have hdepth : termDepth t = 2 := by simp [t]
  have hreal : t.realize (fun _ ↦ (0 : Fin 3)) = 2 := by decide
  have hhas : termHasVar () t := ⟨0, ⟨0, rfl⟩⟩
  exact ⟨L, S, t, hnot, hadj, hdepth, hreal,
    term_realize_mem_graphExpansion_gaifmanBall (L := L) (M := Fin 3)
      (fun _ ↦ (0 : Fin 3)) () t hhas⟩

private def path4SimpleGraph : SimpleGraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨
    (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableRelPath4SimpleGraph : DecidableRel path4SimpleGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private def edge2SimpleGraph : SimpleGraph (Fin 2) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableRelEdge2SimpleGraph : DecidableRel edge2SimpleGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- Non-degenerate witness on the `4`-vertex path `0-1-2-3` for
`partialHom_preserves_gaifmanBall_radius`: on the proper subset `S = {0, 1, 2}` containing the
radius-`2` ball around `0`, the non-injective folding partial homomorphism `0 ↦ 0, 1 ↦ 1, 2 ↦ 0`
into the single edge on `Fin 2` preserves closed Gaifman balls around `0` without injectivity. -/
private theorem exists_partialHom_gaifmanBall_noninjective_witness :
    ∃ (S₁ : Language.graph.Structure (Fin 4)) (S₂ : Language.graph.Structure (Fin 2))
      (S : Set (Fin 4)) (f : @PartialHom Language.graph (Fin 4) (Fin 2) S₁ S₂ _ S)
      (hS : @gaifmanBall Language.graph (Fin 4) S₁ 0 2 ⊆ S)
      (h2 : (2 : Fin 4) ∈ @gaifmanBall Language.graph (Fin 4) S₁ 0 2),
      S ≠ Set.univ ∧
      ¬ Function.Injective f ∧
      f ⟨2, hS h2⟩ ∈
        @gaifmanBall Language.graph (Fin 2) S₂
          (f ⟨0, hS (@self_mem_gaifmanBall Language.graph (Fin 4) S₁ 0 2)⟩) 2 := by
  let S₁ : Language.graph.Structure (Fin 4) := path4SimpleGraph.structure
  let S₂ : Language.graph.Structure (Fin 2) := edge2SimpleGraph.structure
  let S : Set (Fin 4) := {x | x ≠ 3}
  have hadj01 : (@gaifmanGraph Language.graph (Fin 4) S₁).Adj 0 1 := by
    rw [gaifmanGraph_graph_eq]; decide
  have hadj12 : (@gaifmanGraph Language.graph (Fin 4) S₁).Adj 1 2 := by
    rw [gaifmanGraph_graph_eq]; decide
  have hnadj02 : ¬ (@gaifmanGraph Language.graph (Fin 4) S₁).Adj 0 2 := by
    rw [gaifmanGraph_graph_eq]; decide
  have hnadj03 : ¬ (@gaifmanGraph Language.graph (Fin 4) S₁).Adj 0 3 := by
    rw [gaifmanGraph_graph_eq]; decide
  have hnadj13 : ¬ (@gaifmanGraph Language.graph (Fin 4) S₁).Adj 1 3 := by
    rw [gaifmanGraph_graph_eq]; decide
  have h2 : (2 : Fin 4) ∈ @gaifmanBall Language.graph (Fin 4) S₁ 0 2 := by
    rw [mem_gaifmanBall_iff]
    calc (@gaifmanGraph Language.graph (Fin 4) S₁).edist 0 2
      _ ≤ (@gaifmanGraph Language.graph (Fin 4) S₁).edist 0 1 +
            (@gaifmanGraph Language.graph (Fin 4) S₁).edist 1 2 := SimpleGraph.edist_triangle
      _ = 1 + 1 := by
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj01,
          SimpleGraph.edist_eq_one_iff_adj.mpr hadj12]
      _ = 2 := by norm_num
  have hS : @gaifmanBall Language.graph (Fin 4) S₁ 0 2 ⊆ S := by
    intro x hx h3; subst h3
    have hgt : (2 : ℕ∞) < (@gaifmanGraph Language.graph (Fin 4) S₁).edist 0 3 := by
      rw [SimpleGraph.two_lt_edist_iff]
      refine ⟨by decide, hnadj03, ?_⟩
      ext w; simp only [SimpleGraph.mem_commonNeighbors, Set.mem_empty_iff_false, iff_false,
        not_and]
      fin_cases w <;> dsimp only
      · intro h; exact False.elim (h.ne rfl)
      · intro _ h; exact hnadj13 h.symm
      · intro h; exact False.elim (hnadj02 h)
      · intro _ h; exact False.elim (h.ne rfl)
    exact (not_le_of_gt hgt) hx
  let f : @PartialHom Language.graph (Fin 4) (Fin 2) S₁ S₂ _ S :=
    { toFun := fun x ↦ ⟨x.1.val % 2, Nat.mod_lt _ (by decide)⟩
      map_fun' := fun {_} fn ↦ isEmptyElim fn
      map_rel' := fun {_} R t ht ↦ by
        cases R with
        | adj =>
          have hpair : ∀ a b : Fin 4, path4SimpleGraph.Adj a b →
              edge2SimpleGraph.Adj
                ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩
                ⟨b.val % 2, Nat.mod_lt _ (by decide)⟩ := by decide
          exact hpair (t 0).1 (t 1).1 ht }
  have hne_univ : S ≠ Set.univ :=
    fun heq ↦ (by rw [heq]; exact Set.mem_univ 3 : (3 : Fin 4) ∈ S) rfl
  have hnotinj : ¬ Function.Injective f := fun hinj ↦
    absurd (congrArg Subtype.val (hinj (by decide :
      f ⟨0, PaperLib.FirstOrder.Language.Substructure.mem_ofSet.mpr (by decide)⟩ =
        f ⟨2, PaperLib.FirstOrder.Language.Substructure.mem_ofSet.mpr (by decide)⟩))) (by decide)
  exact ⟨S₁, S₂, S, f, hS, h2, hne_univ, hnotinj,
    @partialHom_preserves_gaifmanBall_radius Language.graph _ (Fin 4) (Fin 2) S₁ S₂ S f 0 2 2 2
      hS le_rfl h2⟩

/-- Non-degenerate witness on `Fin 2` over `Language.empty` for both
`lambdaSaturated_bfStep_preserves_infinitary` and the Karp back-and-forth bridge: the distinct
tuples `0` and `1` form a nontrivial `BFState` whose `bfStep` extension preserves every
`L_{∞,ω}`-formula and witnesses a nontrivial `IsTupleBFSystem` yielding `PotentialIso` and
`InfEquivW`. -/
private theorem exists_bfStep_infinitary_and_karp_witness :
    ∃ (_ : Language.empty.Structure (Fin 2))
      (hsat : Language.empty.IsLambdaSaturated (Fin 2) ℵ₀)
      (enum : ℕ → Fin 2)
      (s : IsLambdaSaturated.BFState (L := Language.empty) (M := Fin 2) (Fin 1) 0),
      s.1.1 ≠ s.1.2 ∧
      (∀ (κ : Type)
        (φ : Language.empty.FormulaInf κ (IsLambdaSaturated.BackAndForthIdx (Fin 1) 1)),
        φ.Realize (IsLambdaSaturated.bfStep hsat enum 0 s).1.1 ↔
          φ.Realize (IsLambdaSaturated.bfStep hsat enum 0 s).1.2) ∧
      TauCeti.IsTupleBFSystem (L := Language.empty)
        (elemEquivTupleSet Language.empty (Fin 2) (Fin 2)) ∧
      TauCeti.PotentialIso (L := Language.empty) (Fin 2) (Fin 2) ∧
      TauCeti.InfEquivW (L := Language.empty) (Fin 2) (Fin 2) := by
  let S : Language.empty.Structure (Fin 2) := Language.emptyStructure
  have hsat : Language.empty.IsLambdaSaturated (Fin 2) ℵ₀ := IsLambdaSaturated.of_finite ℵ₀
  let enum : ℕ → Fin 2 := fun n ↦ ⟨n % 2, Nat.mod_lt n (by decide)⟩
  let swapAut : Fin 2 ≃[Language.empty] Fin 2 :=
    { toEquiv := _root_.Equiv.swap (0 : Fin 2) 1
      map_fun' := fun {_} f ↦ Empty.elim f
      map_rel' := fun {_} r ↦ Empty.elim r }
  let a : Fin 1 → Fin 2 := fun _ ↦ 0
  let b : Fin 1 → Fin 2 := fun _ ↦ 1
  have hab : Language.empty.ElementarilyEquivalentOnTuples a b := by
    have hcomp : (swapAut : Fin 2 → Fin 2) ∘ a = b := by
      funext i; change _root_.Equiv.swap (0 : Fin 2) 1 0 = 1; decide
    rw [← hcomp]
    exact (ElementarilyEquivalentOnTuples.of_elementaryEmbedding
      swapAut.toElementaryEmbedding a).symm
  let s : IsLambdaSaturated.BFState (L := Language.empty) (M := Fin 2) (Fin 1) 0 := ⟨(a, b), hab⟩
  have hne : s.1.1 ≠ s.1.2 :=
    fun h ↦ absurd (congrFun h (0 : Fin 1)) (show (0 : Fin 2) ≠ 1 by decide)
  have hrefl : (Fin 2) ≅[Language.empty] (Fin 2) := elementarilyEquivalent_iff.mpr fun _ ↦ Iff.rfl
  exact ⟨S, hsat, enum, s, hne,
    fun κ φ ↦ lambdaSaturated_bfStep_preserves_infinitary hsat enum 0 s φ,
    isTupleBFSystem_elemEquivTupleSet le_rfl le_rfl hsat hsat hrefl,
    potentialIso_of_isLambdaSaturated le_rfl le_rfl hsat hsat hrefl,
    infEquivW_of_isLambdaSaturated le_rfl le_rfl hsat hsat hrefl⟩

end NonDegenerateWitnesses

end PaperLib.ModelTheory.InfinitaryGaifmanInterop
