/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Interpretation.ParameterizedInterpretation
public import PaperLib.ModelTheory.Interpretation.VertexCodedGraph

import PaperLib.ModelTheory.Interpretation.ParameterLiftTransitivity

/-!
# Hodges Structure-to-Graph Coding Recovery and Interpretability

This module packages Hodges's vertex-coded simple graph on `ℕ` into the one-dimensional
`∅`-interpretation `PaperLib.FirstOrder.Language.codedSimpleGraphInterpretation`, proving that
every countable simple graph (and every first-order structure interpretable in a countable simple
graph) is interpretable in a simple graph on `ℕ`. It then lifts the domain, function-graph, and
relation recovery formulas of Hodges's structure-coding graph `structureCodingGraph L M` to
constant-expanded formulas over `∅ : Set (StructureCodingVertex L M)`, assembles Hodges's
one-dimensional `∅`-interpretation `PaperLib.FirstOrder.Language.structureCodingInterpretation`,
and proves Hodges's interpretability theorems for arbitrary and countable structures over finite
first-order languages.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.FirstOrder.Language.codedSimpleGraphInterpretation`: one-dimensional `∅`-interpretation
  of a simple graph `(V, Γ)` in `(ℕ, codedSimpleGraph Γ enc)` for an injection `enc : V ↪ ℕ`.
* `PaperLib.FirstOrder.Language.structureCodingDomainFormula`,
  `PaperLib.FirstOrder.Language.structureCodingCoord`,
  `PaperLib.FirstOrder.Language.structureCodingFunFormula`,
  `PaperLib.FirstOrder.Language.structureCodingRelFormula`: constant-expanded domain,
  function-graph, and relation recovery formulas and coordinate decoding map in
  `structureCodingGraph L M`.
* `PaperLib.FirstOrder.Language.structureCodingInterpretation`: Hodges's one-dimensional
  `∅`-interpretation of `(L, M)` in `structureCodingGraph L M` for any finite language `L`.

## Main results

Inside `PaperLib.FirstOrder.Language`:

* `exists_simpleGraph_nat_emptyInterpretable_of_countable`,
  `exists_simpleGraph_nat_interpretable_of_countable`,
  `exists_simpleGraph_nat_emptyInterpretable_of_emptyInterpretable_graph`,
  `exists_simpleGraph_nat_interpretable_of_interpretable_graph`: interpretability of countable
  simple graphs (and structures interpretable in them) in simple graphs on `ℕ`.
* `realize_structureCodingDomainFormula_iff`, `realize_structureCodingFunFormula_iff`,
  `realize_structureCodingRelFormula_iff`: semantic recovery of the domain, function graphs, and
  relations of `(L, M)` along `structureCodingCoord`.
* `emptyInterpretable_structureCodingGraph`, `interpretable_structureCodingGraph`,
  `exists_simpleGraph_emptyInterpretable_of_finite_language`,
  `exists_simpleGraph_interpretable_of_finite_language`,
  `exists_simpleGraph_nat_emptyInterpretable_of_countable_structure`,
  `exists_simpleGraph_nat_interpretable_of_countable_structure`: Hodges's structure-to-graph
  interpretability theorems for finite languages and countable structures.

## References

* Wilfrid Hodges, *Model Theory*, Encyclopedia of Mathematics and Its Applications, Vol. 42,
  Cambridge University Press, 1993, §5.5 (Theorem 5.5.1, pp. 235–240),
  ISBN 978-0-521-30442-9, doi:10.1017/CBO9780511551574.
* [Wilfrid Hodges, *A Shorter Model Theory*][Hodges97], Cambridge University Press, 1997,
  §4.3 (Theorem 4.3.1), ISBN 978-0-521-58713-6.

## Tags

model theory, first-order interpretation, Hodges coding, simple graph, countable structure
-/

public section

open FirstOrder FirstOrder.Language

namespace PaperLib.FirstOrder.Language

section CodedSimpleGraphInterpretation

/- Explicit universes `u₁, v₁, w₁` allow an arbitrary structure `(L, M)` interpretable in a
countable simple graph `(V, Γ)` to inhabit independent universe levels. -/
universe u₁ v₁ w₁

/-- One-dimensional $\emptyset$-interpretation of a simple graph `(V, Γ)` in
`(ℕ, codedSimpleGraph Γ enc)` for any type `V` and injection `enc : V ↪ ℕ`. -/
@[expose]
noncomputable def codedSimpleGraphInterpretation {V : Type*} (Γ : SimpleGraph V)
    (enc : V ↪ ℕ) :
    @Interpretation Language.graph V Γ.structure Language.graph ℕ
      (codedSimpleGraph Γ enc).structure (∅ : Set ℕ) :=
  let _ : Language.graph.Structure V := Γ.structure
  let _ : Language.graph.Structure ℕ := (codedSimpleGraph Γ enc).structure
  Interpretation.ofGraph 1 codedSimpleGraphDomainFormula
    (Term.equal (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0)))
    (codedSimpleGraphCoord Γ enc) (surjective_codedSimpleGraphCoord Γ enc)
    (realize_equal_iff_codedSimpleGraphCoord_eq Γ enc)
    codedSimpleGraphAdjFormula (realize_codedSimpleGraphAdjFormula_iff Γ enc)

/-- The tuple dimension of `codedSimpleGraphInterpretation Γ enc` is `1`. -/
@[simp, grind =]
theorem codedSimpleGraphInterpretation_dim {V : Type*} (Γ : SimpleGraph V) (enc : V ↪ ℕ) :
    @Interpretation.dim Language.graph V Γ.structure Language.graph ℕ
      (codedSimpleGraph Γ enc).structure (∅ : Set ℕ) (codedSimpleGraphInterpretation Γ enc) = 1 :=
  rfl

/-- The domain formula of `codedSimpleGraphInterpretation Γ enc` is
`codedSimpleGraphDomainFormula`. -/
@[simp, grind =]
theorem codedSimpleGraphInterpretation_domainFormula {V : Type*} (Γ : SimpleGraph V)
    (enc : V ↪ ℕ) :
    @Interpretation.domainFormula Language.graph V Γ.structure Language.graph ℕ
      (codedSimpleGraph Γ enc).structure (∅ : Set ℕ) (codedSimpleGraphInterpretation Γ enc) =
      codedSimpleGraphDomainFormula :=
  rfl

/-- The equivalence formula of `codedSimpleGraphInterpretation Γ enc` is syntactic equality. -/
@[simp, grind =]
theorem codedSimpleGraphInterpretation_equivFormula {V : Type*} (Γ : SimpleGraph V)
    (enc : V ↪ ℕ) :
    @Interpretation.equivFormula Language.graph V Γ.structure Language.graph ℕ
      (codedSimpleGraph Γ enc).structure (∅ : Set ℕ) (codedSimpleGraphInterpretation Γ enc) =
      Term.equal (Term.var (Sum.inl (0 : Fin 1))) (Term.var (Sum.inr (0 : Fin 1))) :=
  rfl

/-- The coordinate map of `codedSimpleGraphInterpretation Γ enc` is
`codedSimpleGraphCoord Γ enc`. -/
@[simp, grind =]
theorem codedSimpleGraphInterpretation_coord {V : Type*} (Γ : SimpleGraph V) (enc : V ↪ ℕ) :
    @Interpretation.coord Language.graph V Γ.structure Language.graph ℕ
      (codedSimpleGraph Γ enc).structure (∅ : Set ℕ) (codedSimpleGraphInterpretation Γ enc) =
      codedSimpleGraphCoord Γ enc :=
  rfl

/-- Evaluating `(codedSimpleGraphInterpretation Γ enc).coord` on `fun _ ↦ 3 * enc u` yields `u`. -/
theorem codedSimpleGraphInterpretation_coord_three_mul {V : Type*} (Γ : SimpleGraph V)
    (enc : V ↪ ℕ) (u : V)
    (hx : @Formula.Realize _ ℕ
      (@Language.withConstantsStructure Language.graph ℕ (codedSimpleGraph Γ enc).structure
        (∅ : Set ℕ) _)
      _ codedSimpleGraphDomainFormula (fun _ : Fin 1 ↦ 3 * enc u)) :
    @Interpretation.coord Language.graph V Γ.structure Language.graph ℕ
      (codedSimpleGraph Γ enc).structure (∅ : Set ℕ) (codedSimpleGraphInterpretation Γ enc)
      ⟨fun _ ↦ 3 * enc u, hx⟩ = u :=
  codedSimpleGraphCoord_three_mul Γ enc u hx

/-- Every countable simple graph `(V, Γ)` is $\emptyset$-interpretable in a simple graph on
`ℕ`. -/
theorem exists_simpleGraph_nat_emptyInterpretable_of_countable {V : Type*} [Countable V]
    (Γ : SimpleGraph V) :
    ∃ G : SimpleGraph ℕ,
      @EmptyInterpretable Language.graph V Γ.structure Language.graph ℕ G.structure := by
  obtain ⟨f, hf⟩ := exists_injective_nat V
  exact ⟨codedSimpleGraph Γ ⟨f, hf⟩, ⟨codedSimpleGraphInterpretation Γ ⟨f, hf⟩⟩⟩

/-- Every countable simple graph `(V, Γ)` is interpretable in a simple graph on `ℕ`. -/
theorem exists_simpleGraph_nat_interpretable_of_countable {V : Type*} [Countable V]
    (Γ : SimpleGraph V) :
    ∃ G : SimpleGraph ℕ,
      @Interpretable Language.graph V Γ.structure Language.graph ℕ G.structure := by
  obtain ⟨G, hG⟩ := exists_simpleGraph_nat_emptyInterpretable_of_countable Γ
  let _ := Γ.structure
  let _ := G.structure
  exact ⟨G, Interpretable.of_emptyInterpretable hG⟩

/-- Any structure `(L, M)` that is $\emptyset$-interpretable in a countable simple graph `(V, Γ)`
is $\emptyset$-interpretable in a simple graph on `ℕ`. -/
theorem exists_simpleGraph_nat_emptyInterpretable_of_emptyInterpretable_graph
    {L : Language.{u₁, v₁}} {M : Type w₁} [L.Structure M] {V : Type*} [Countable V]
    (Γ : SimpleGraph V) (hI : @EmptyInterpretable L M _ Language.graph V Γ.structure) :
    ∃ G : SimpleGraph ℕ,
      @EmptyInterpretable L M _ Language.graph ℕ G.structure := by
  obtain ⟨G, hG⟩ := exists_simpleGraph_nat_emptyInterpretable_of_countable Γ
  let _ := Γ.structure
  let _ := G.structure
  exact ⟨G, hI.trans hG⟩

/-- Any structure `(L, M)` that is interpretable in a countable simple graph `(V, Γ)` is
interpretable in a simple graph on `ℕ`. -/
theorem exists_simpleGraph_nat_interpretable_of_interpretable_graph
    {L : Language.{u₁, v₁}} {M : Type w₁} [L.Structure M] {V : Type*} [Countable V]
    (Γ : SimpleGraph V) (hI : @Interpretable L M _ Language.graph V Γ.structure) :
    ∃ G : SimpleGraph ℕ,
      @Interpretable L M _ Language.graph ℕ G.structure := by
  obtain ⟨G, hG⟩ := exists_simpleGraph_nat_interpretable_of_countable Γ
  let _ := Γ.structure
  let _ := G.structure
  exact ⟨G, hI.trans hG⟩

end CodedSimpleGraphInterpretation

section StructureCodingInterpretation

/- Explicit universe parameters `u u₁ u₂` allow the coding vertex carrier
`StructureCodingVertex L M : Type u` to inhabit the same universe `u` as `M : Type u` while keeping
the finite language `L : Language.{u₁, u₂}` polymorphic across `u₁, u₂`. -/
universe u u₁ u₂

variable {L : Language.{u₁, u₂}} {M : Type u} [L.Structure M]
variable [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]

variable (L M) in
/-- Domain formula of Hodges's $1$-dimensional $\emptyset$-interpretation of `(L, M)` in
`structureCodingGraph L M`. -/
noncomputable def structureCodingDomainFormula :
    Language.graph[[(∅ : Set (StructureCodingVertex L M))]].Formula (Fin 1) :=
  (Language.graph.lhomWithConstants (∅ : Set (StructureCodingVertex L M))).onFormula
    graphDomainFormula

/-- A unary tuple `x : Fin 1 → StructureCodingVertex L M` realizes
`structureCodingDomainFormula L M` in `structureCodingGraph L M` expanded by `∅` if and only if
`x 0 = .elem a` for some `a : M`. -/
theorem realize_structureCodingDomainFormula_iff (x : Fin 1 → StructureCodingVertex L M) :
    @Formula.Realize _ (StructureCodingVertex L M)
      (@Language.withConstantsStructure Language.graph (StructureCodingVertex L M)
        (structureCodingGraph L M).structure (∅ : Set (StructureCodingVertex L M)) _)
      _ (structureCodingDomainFormula L M) x ↔
      ∃ a : M, x 0 = .elem a := by
  let _ : Language.graph.Structure (StructureCodingVertex L M) :=
    (structureCodingGraph L M).structure
  change ((Language.graph.lhomWithConstants (∅ : Set (StructureCodingVertex L M))).onFormula
    graphDomainFormula).Realize x ↔ _
  rw [LHom.realize_onFormula, realize_graphDomainFormula_iff]

/-- Coordinate map sending each unary domain tuple realizing `structureCodingDomainFormula L M` to
its unique underlying structure element in `M`. -/
noncomputable def structureCodingCoord
    (x : {x : Fin 1 → StructureCodingVertex L M //
      @Formula.Realize _ (StructureCodingVertex L M)
        (@Language.withConstantsStructure Language.graph (StructureCodingVertex L M)
          (structureCodingGraph L M).structure (∅ : Set (StructureCodingVertex L M)) _)
        _ (structureCodingDomainFormula L M) x}) : M :=
  ((realize_structureCodingDomainFormula_iff x.1).mp x.2).choose

/-- Every unary tuple `x` realizing `structureCodingDomainFormula L M` has entry `x.1 0` equal to
`.elem (structureCodingCoord x)`. -/
lemma elem_structureCodingCoord
    (x : {x : Fin 1 → StructureCodingVertex L M //
      @Formula.Realize _ (StructureCodingVertex L M)
        (@Language.withConstantsStructure Language.graph (StructureCodingVertex L M)
          (structureCodingGraph L M).structure (∅ : Set (StructureCodingVertex L M)) _)
        _ (structureCodingDomainFormula L M) x}) :
    x.1 0 = .elem (structureCodingCoord x) :=
  ((realize_structureCodingDomainFormula_iff x.1).mp x.2).choose_spec

/-- On the canonical domain tuple `fun _ ↦ .elem a`, `structureCodingCoord` evaluates to `a`. -/
@[simp]
theorem structureCodingCoord_elem (a : M)
    (hx : @Formula.Realize _ (StructureCodingVertex L M)
      (@Language.withConstantsStructure Language.graph (StructureCodingVertex L M)
        (structureCodingGraph L M).structure (∅ : Set (StructureCodingVertex L M)) _)
      _ (structureCodingDomainFormula L M) (fun _ : Fin 1 ↦ .elem a)) :
    structureCodingCoord ⟨fun _ ↦ .elem a, hx⟩ = a := by
  have hspec := elem_structureCodingCoord ⟨fun _ ↦ .elem a, hx⟩
  injection hspec with hspec
  exact hspec.symm

/-- The coordinate map `structureCodingCoord` is surjective onto `M`. -/
lemma surjective_structureCodingCoord :
    Function.Surjective (structureCodingCoord (L := L) (M := M)) := fun a ↦
  ⟨⟨fun _ ↦ .elem a, (realize_structureCodingDomainFormula_iff _).mpr ⟨a, rfl⟩⟩,
    structureCodingCoord_elem a _⟩

/-- Syntactic equality on unary domain tuples in `structureCodingGraph L M` characterizes equality
of their `structureCodingCoord` values. -/
lemma realize_equal_iff_structureCodingCoord_eq
    (x y : {x : Fin 1 → StructureCodingVertex L M //
      @Formula.Realize _ (StructureCodingVertex L M)
        (@Language.withConstantsStructure Language.graph (StructureCodingVertex L M)
          (structureCodingGraph L M).structure (∅ : Set (StructureCodingVertex L M)) _)
        _ (structureCodingDomainFormula L M) x}) :
    @Formula.Realize _ (StructureCodingVertex L M)
      (@Language.withConstantsStructure Language.graph (StructureCodingVertex L M)
        (structureCodingGraph L M).structure (∅ : Set (StructureCodingVertex L M)) _)
      _ (Term.equal (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0))) (Sum.elim x.1 y.1) ↔
      structureCodingCoord x = structureCodingCoord y := by
  let _ : Language.graph.Structure (StructureCodingVertex L M) :=
    (structureCodingGraph L M).structure
  have hx := elem_structureCodingCoord x
  have hy := elem_structureCodingCoord y
  simp only [Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h ↦ by rw [hx, hy] at h; injection h, fun h ↦ by rw [hx, hy, h]⟩

variable (M) in
/-- Constant-expanded function-graph formula for an `l`-ary function symbol `f : L.Functions l` in
`structureCodingGraph L M`. -/
noncomputable def structureCodingFunFormula {l : ℕ} (f : L.Functions l) :
    Language.graph[[(∅ : Set (StructureCodingVertex L M))]].Formula
      ((Fin l × Fin 1) ⊕ Fin 1) :=
  (Language.graph.lhomWithConstants (∅ : Set (StructureCodingVertex L M))).onFormula
    (graphFunFormula (funSymCode L ⟨l, f⟩) l)

/-- Realization of `structureCodingFunFormula M f` on unary domain tuples agrees with the graph of
`Structure.funMap f` along `structureCodingCoord`. -/
@[simp]
lemma realize_structureCodingFunFormula_iff {l : ℕ} (f : L.Functions l)
    (x : Fin l → {v : Fin 1 → StructureCodingVertex L M //
      @Formula.Realize _ (StructureCodingVertex L M)
        (@Language.withConstantsStructure Language.graph (StructureCodingVertex L M)
          (structureCodingGraph L M).structure (∅ : Set (StructureCodingVertex L M)) _)
        _ (structureCodingDomainFormula L M) v})
    (y : {v : Fin 1 → StructureCodingVertex L M //
      @Formula.Realize _ (StructureCodingVertex L M)
        (@Language.withConstantsStructure Language.graph (StructureCodingVertex L M)
          (structureCodingGraph L M).structure (∅ : Set (StructureCodingVertex L M)) _)
        _ (structureCodingDomainFormula L M) v}) :
    @Formula.Realize _ (StructureCodingVertex L M)
      (@Language.withConstantsStructure Language.graph (StructureCodingVertex L M)
        (structureCodingGraph L M).structure (∅ : Set (StructureCodingVertex L M)) _)
      _ (structureCodingFunFormula M f)
      (Sum.elim (fun p : Fin l × Fin 1 ↦ (x p.1).1 p.2) y.1) ↔
      Structure.funMap f (fun i ↦ structureCodingCoord (x i)) = structureCodingCoord y := by
  let _ : Language.graph.Structure (StructureCodingVertex L M) :=
    (structureCodingGraph L M).structure
  let a : Fin l → M := fun i ↦ structureCodingCoord (x i)
  let b : M := structureCodingCoord y
  change ((Language.graph.lhomWithConstants (∅ : Set (StructureCodingVertex L M))).onFormula
    (graphFunFormula (funSymCode L ⟨l, f⟩) l)).Realize _ ↔ _
  rw [LHom.realize_onFormula]
  have htuple :
      Sum.elim (fun p : Fin l × Fin 1 ↦ (x p.1).1 p.2) y.1 =
        Sum.elim (fun p : Fin l × Fin 1 ↦ .elem (a p.1)) (fun _ : Fin 1 ↦ .elem b) := by
    ext (⟨i, j⟩ | j)
    · simp only [a, Sum.elim_inl, Subsingleton.elim j 0, elem_structureCodingCoord (x i)]
    · simp only [b, Sum.elim_inr, Subsingleton.elim j 0, elem_structureCodingCoord y]
  rw [htuple, realize_graphFunFormula_iff]

variable (M) in
/-- Constant-expanded relation formula for an `l`-ary relation symbol `R : L.Relations l` in
`structureCodingGraph L M`. -/
noncomputable def structureCodingRelFormula {l : ℕ} (R : L.Relations l) :
    Language.graph[[(∅ : Set (StructureCodingVertex L M))]].Formula (Fin l × Fin 1) :=
  (Language.graph.lhomWithConstants (∅ : Set (StructureCodingVertex L M))).onFormula
    (graphRelFormula (relSymCode L ⟨l, R⟩) l)

/-- Realization of `structureCodingRelFormula M R` on unary domain tuples agrees with
`Structure.RelMap R` along `structureCodingCoord`. -/
@[simp]
lemma realize_structureCodingRelFormula_iff {l : ℕ} (R : L.Relations l)
    (x : Fin l → {v : Fin 1 → StructureCodingVertex L M //
      @Formula.Realize _ (StructureCodingVertex L M)
        (@Language.withConstantsStructure Language.graph (StructureCodingVertex L M)
          (structureCodingGraph L M).structure (∅ : Set (StructureCodingVertex L M)) _)
        _ (structureCodingDomainFormula L M) v}) :
    @Formula.Realize _ (StructureCodingVertex L M)
      (@Language.withConstantsStructure Language.graph (StructureCodingVertex L M)
        (structureCodingGraph L M).structure (∅ : Set (StructureCodingVertex L M)) _)
      _ (structureCodingRelFormula M R)
      (fun p : Fin l × Fin 1 ↦ (x p.1).1 p.2) ↔
      Structure.RelMap R (fun i ↦ structureCodingCoord (x i)) := by
  let _ : Language.graph.Structure (StructureCodingVertex L M) :=
    (structureCodingGraph L M).structure
  let a : Fin l → M := fun i ↦ structureCodingCoord (x i)
  change ((Language.graph.lhomWithConstants (∅ : Set (StructureCodingVertex L M))).onFormula
    (graphRelFormula (relSymCode L ⟨l, R⟩) l)).Realize _ ↔ _
  rw [LHom.realize_onFormula]
  have htuple :
      (fun p : Fin l × Fin 1 ↦ (x p.1).1 p.2) =
        (fun p : Fin l × Fin 1 ↦ .elem (a p.1)) := by
    ext ⟨i, j⟩
    simp only [a, Subsingleton.elim j 0, elem_structureCodingCoord (x i)]
  rw [htuple, realize_graphRelFormula_iff]

variable (L M) in
/-- Hodges's $1$-dimensional $\emptyset$-interpretation of an `L`-structure `M` in a finite
language `L` into the simple graph `structureCodingGraph L M` on `StructureCodingVertex L M`. -/
@[expose]
noncomputable def structureCodingInterpretation :
    @Interpretation L M _ Language.graph (StructureCodingVertex L M)
      (structureCodingGraph L M).structure (∅ : Set (StructureCodingVertex L M)) :=
  let _ : Language.graph.Structure (StructureCodingVertex L M) :=
    (structureCodingGraph L M).structure
  Interpretation.ofAtomic 1 (structureCodingDomainFormula L M)
    (Term.equal (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0)))
    structureCodingCoord surjective_structureCodingCoord realize_equal_iff_structureCodingCoord_eq
    (fun f ↦ structureCodingFunFormula M f) realize_structureCodingFunFormula_iff
    (fun R ↦ structureCodingRelFormula M R) realize_structureCodingRelFormula_iff

variable (L M) in
/-- The tuple dimension of `structureCodingInterpretation L M` is `1`. -/
@[simp, grind =]
theorem structureCodingInterpretation_dim :
    @Interpretation.dim L M _ Language.graph (StructureCodingVertex L M)
      (structureCodingGraph L M).structure (∅ : Set (StructureCodingVertex L M))
      (structureCodingInterpretation L M) = 1 :=
  rfl

variable (L M) in
/-- The domain formula of `structureCodingInterpretation L M` is
`structureCodingDomainFormula L M`. -/
@[simp, grind =]
theorem structureCodingInterpretation_domainFormula :
    @Interpretation.domainFormula L M _ Language.graph (StructureCodingVertex L M)
      (structureCodingGraph L M).structure (∅ : Set (StructureCodingVertex L M))
      (structureCodingInterpretation L M) = structureCodingDomainFormula L M :=
  rfl

variable (L M) in
/-- The equivalence formula of `structureCodingInterpretation L M` is syntactic equality. -/
@[simp, grind =]
theorem structureCodingInterpretation_equivFormula :
    @Interpretation.equivFormula L M _ Language.graph (StructureCodingVertex L M)
      (structureCodingGraph L M).structure (∅ : Set (StructureCodingVertex L M))
      (structureCodingInterpretation L M) =
      Term.equal (Term.var (Sum.inl (0 : Fin 1))) (Term.var (Sum.inr (0 : Fin 1))) :=
  rfl

variable (L M) in
/-- The coordinate map of `structureCodingInterpretation L M` is `structureCodingCoord`. -/
@[simp, grind =]
theorem structureCodingInterpretation_coord :
    @Interpretation.coord L M _ Language.graph (StructureCodingVertex L M)
      (structureCodingGraph L M).structure (∅ : Set (StructureCodingVertex L M))
      (structureCodingInterpretation L M) = structureCodingCoord (L := L) (M := M) :=
  rfl

/-- Evaluating `(structureCodingInterpretation L M).coord` on `fun _ ↦ .elem a` yields `a`. -/
theorem structureCodingInterpretation_coord_elem (a : M)
    (hx : @Formula.Realize _ (StructureCodingVertex L M)
      (@Language.withConstantsStructure Language.graph (StructureCodingVertex L M)
        (structureCodingGraph L M).structure (∅ : Set (StructureCodingVertex L M)) _)
      _ (structureCodingDomainFormula L M) (fun _ : Fin 1 ↦ .elem a)) :
    @Interpretation.coord L M _ Language.graph (StructureCodingVertex L M)
      (structureCodingGraph L M).structure (∅ : Set (StructureCodingVertex L M))
      (structureCodingInterpretation L M) ⟨fun _ ↦ .elem a, hx⟩ = a :=
  structureCodingCoord_elem a hx

variable (L M) in
/-- Every structure `(L, M)` in a finite language `L` is $\emptyset$-interpretable in its
structure-coding simple graph `structureCodingGraph L M` on `StructureCodingVertex L M`. -/
theorem emptyInterpretable_structureCodingGraph :
    @EmptyInterpretable L M _ Language.graph (StructureCodingVertex L M)
      (structureCodingGraph L M).structure :=
  ⟨structureCodingInterpretation L M⟩

variable (L M) in
/-- Every structure `(L, M)` in a finite language `L` is interpretable in its structure-coding
simple graph `structureCodingGraph L M` on `StructureCodingVertex L M`. -/
theorem interpretable_structureCodingGraph :
    @Interpretable L M _ Language.graph (StructureCodingVertex L M)
      (structureCodingGraph L M).structure := by
  let _ : Language.graph.Structure (StructureCodingVertex L M) :=
    (structureCodingGraph L M).structure
  exact Interpretable.of_emptyInterpretable (emptyInterpretable_structureCodingGraph L M)

variable (L M) in
/-- For any first-order language `L` with finitely many function and relation symbols and any
`L`-structure `M : Type u`, there exist an infinite vertex type `V : Type u` and a simple graph
`Γ : SimpleGraph V` such that `(L, M)` is $\emptyset$-interpretable in `(V, Γ)`. -/
theorem exists_simpleGraph_emptyInterpretable_of_finite_language :
    ∃ (V : Type u) (_ : Infinite V) (Γ : SimpleGraph V),
      @EmptyInterpretable L M _ Language.graph V Γ.structure :=
  ⟨StructureCodingVertex L M, inferInstance, structureCodingGraph L M,
    emptyInterpretable_structureCodingGraph L M⟩

variable (L M) in
/-- For any first-order language `L` with finitely many function and relation symbols and any
`L`-structure `M : Type u`, there exist an infinite vertex type `V : Type u` and a simple graph
`Γ : SimpleGraph V` such that `(L, M)` is interpretable in `(V, Γ)`. -/
theorem exists_simpleGraph_interpretable_of_finite_language :
    ∃ (V : Type u) (_ : Infinite V) (Γ : SimpleGraph V),
      @Interpretable L M _ Language.graph V Γ.structure :=
  ⟨StructureCodingVertex L M, inferInstance, structureCodingGraph L M,
    interpretable_structureCodingGraph L M⟩

variable (L M) in
/-- For any first-order language `L` with finitely many function and relation symbols and any
countable `L`-structure `M`, there exists a simple graph `Γ` on `ℕ` such that `(L, M)` is
$\emptyset$-interpretable in `(ℕ, Γ)`. -/
theorem exists_simpleGraph_nat_emptyInterpretable_of_countable_structure [Countable M] :
    ∃ Γ : SimpleGraph ℕ,
      @EmptyInterpretable L M _ Language.graph ℕ Γ.structure :=
  exists_simpleGraph_nat_emptyInterpretable_of_emptyInterpretable_graph
    (structureCodingGraph L M) (emptyInterpretable_structureCodingGraph L M)

variable (L M) in
/-- For any first-order language `L` with finitely many function and relation symbols and any
countable `L`-structure `M`, there exists a simple graph `Γ` on `ℕ` such that `(L, M)` is
interpretable in `(ℕ, Γ)`. -/
theorem exists_simpleGraph_nat_interpretable_of_countable_structure [Countable M] :
    ∃ Γ : SimpleGraph ℕ,
      @Interpretable L M _ Language.graph ℕ Γ.structure :=
  exists_simpleGraph_nat_interpretable_of_interpretable_graph
    (structureCodingGraph L M) (interpretable_structureCodingGraph L M)

end StructureCodingInterpretation

section ConcreteHodgesWitness

-- Concrete nontrivial witness for Hodges's countable structure-to-graph interpretability theorem:
-- the ring of integers `(ℤ, +, *, -, 0, 1)` over `Language.ring` is `∅`-interpretable in a
-- simple graph on `ℕ`.
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing in
example :
    ∃ Γ : SimpleGraph ℕ,
      @EmptyInterpretable Language.ring ℤ inferInstance Language.graph ℕ Γ.structure := by
  have hF : Finite (Σ l, Language.ring.Functions l) :=
    Finite.of_injective (fun x : Σ l, Language.ring.Functions l ↦
      (Sum.inl x : Language.ring.Symbols)) Sum.inl_injective
  have hR : Finite (Σ l, Language.ring.Relations l) :=
    @Finite.of_subsingleton _ ⟨fun ⟨_, r⟩ _ ↦ r.elim⟩
  exact exists_simpleGraph_nat_emptyInterpretable_of_countable_structure Language.ring ℤ

-- Concrete witness for countable simple-graph interpretability: the complete graph on `ℤ` is
-- `∅`-interpretable in a simple graph on `ℕ`.
example :
    ∃ G : SimpleGraph ℕ,
      @EmptyInterpretable Language.graph ℤ (⊤ : SimpleGraph ℤ).structure
        Language.graph ℕ G.structure :=
  exists_simpleGraph_nat_emptyInterpretable_of_countable (⊤ : SimpleGraph ℤ)

end ConcreteHodgesWitness

end PaperLib.FirstOrder.Language
