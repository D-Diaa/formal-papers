module

public import PaperLib.ModelTheory.Interpretation.HodgesCodingGraph

import Mathlib.Tactic.FinCases

/-!
# Hodges's Vertex-Coded Graph and Atomic Recovery Formulas

This module constructs Hodges's vertex-coded simple graph `codedSimpleGraph Γ enc` on `ℕ` for any
simple graph `Γ` on `V` equipped with an injection `enc : V ↪ ℕ`, together with its
constant-expanded domain formula `codedSimpleGraphDomainFormula`, coordinate decoding map
`codedSimpleGraphCoord`, and constant-expanded adjacency formula `codedSimpleGraphAdjFormula`. It
then establishes triangle localization and vertex-degree bounds in Hodges's structure-coding graph
`structureCodingGraph L M`, defines the first-order domain formula `graphDomainFormula` and the
existential function-graph and relation recovery formulas `graphFunFormula` and `graphRelFormula` in
`FirstOrder.Language.graph`, and proves that they recover the carrier, function graphs, and
relations of any structure `M` over a finite first-order language `L`.

## Main declarations

- `FirstOrder.Language.codedSimpleGraph`, `FirstOrder.Language.codedSimpleGraphDomainFormula`,
  `FirstOrder.Language.codedSimpleGraphCoord`, `FirstOrder.Language.codedSimpleGraphAdjFormula`:
  Hodges's vertex-coded simple graph on `ℕ` and its constant-expanded domain formula, coordinate
  decoding map, and adjacency formula.
- `FirstOrder.Language.codedSimpleGraph_adj_iff`,
  `FirstOrder.Language.codedSimpleGraph_adj_three_mul_three_mul_iff`,
  `FirstOrder.Language.realize_codedSimpleGraphDomainFormula_iff`,
  `FirstOrder.Language.codedSimpleGraphCoord_three_mul`,
  `FirstOrder.Language.surjective_codedSimpleGraphCoord`,
  `FirstOrder.Language.realize_equal_iff_codedSimpleGraphCoord_eq`,
  `FirstOrder.Language.realize_codedSimpleGraphAdjFormula_iff`: semantic characterizations of
  adjacency, domain realization, and coordinate decoding in `codedSimpleGraph Γ enc`.
- `FirstOrder.Language.vertexParity_ne_of_adj`, `FirstOrder.Language.adj_of_isTriHelper`,
  `FirstOrder.Language.elem_hasAtLeastNeighborsFormula_three`: parity alternation outside triangle
  helpers, neighborhood localization around triangle helpers, and minimum degree $3$ of element
  vertices in `structureCodingGraph L M`.
- `FirstOrder.Language.graphDomainFormula`, `FirstOrder.Language.graphDomainVar`,
  `FirstOrder.Language.realize_graphDomainFormula_iff`,
  `FirstOrder.Language.not_realize_graphDomainFormula_iff`: first-order domain formula in
  `Language.graph` and its semantic characterization in `structureCodingGraph L M`.
- `FirstOrder.Language.graphFunFormula`, `FirstOrder.Language.graphRelFormula`,
  `FirstOrder.Language.realize_graphFunFormula_iff`,
  `FirstOrder.Language.realize_graphRelFormula_iff`: existential `Language.graph` formulas
  recovering atomic function graphs and relations in `structureCodingGraph L M`.
-/

@[expose] public section

section VertexCodedSimpleGraph

open FirstOrder

namespace FirstOrder.Language

private lemma codedSimpleGraph_loopless {V : Type*} (Γ : SimpleGraph V) (enc : V ↪ ℕ) :
    Std.Irrefl (fun x y : ℕ ↦
      (∃ u v : V, x = 3 * enc u ∧ y = 3 * enc v ∧ Γ.Adj u v) ∨
        (∃ u : V,
          (x = 3 * enc u ∧ (y = 3 * enc u + 1 ∨ y = 3 * enc u + 2)) ∨
            ((x = 3 * enc u + 1 ∨ x = 3 * enc u + 2) ∧ y = 3 * enc u))) :=
  ⟨by
    rintro x (⟨u, v, hx, hy, hadj⟩ | ⟨u, ⟨hx, hy | hy⟩ | ⟨hx | hx, hy⟩⟩)
    · exact Γ.ne_of_adj hadj (enc.injective (by omega))
    all_goals omega⟩

/-- Vertex-coded simple graph on `ℕ` associated to a simple graph `Γ` on `V` and an injection
`enc : V ↪ ℕ`, with edges `{3 * enc u, 3 * enc v}` for `Γ.Adj u v` together with two pendant leaf
edges `{3 * enc u, 3 * enc u + 1}` and `{3 * enc u, 3 * enc u + 2}` for each `u : V`. -/
def codedSimpleGraph {V : Type*} (Γ : SimpleGraph V) (enc : V ↪ ℕ) : SimpleGraph ℕ where
  Adj x y :=
    (∃ u v : V, x = 3 * enc u ∧ y = 3 * enc v ∧ Γ.Adj u v) ∨
      (∃ u : V,
        (x = 3 * enc u ∧ (y = 3 * enc u + 1 ∨ y = 3 * enc u + 2)) ∨
          ((x = 3 * enc u + 1 ∨ x = 3 * enc u + 2) ∧ y = 3 * enc u))
  symm := ⟨fun
    | _, _, Or.inl ⟨u, v, hx, hy, hadj⟩ => Or.inl ⟨v, u, hy, hx, hadj.symm⟩
    | _, _, Or.inr ⟨u, Or.inl h⟩ => Or.inr ⟨u, Or.inr ⟨h.2, h.1⟩⟩
    | _, _, Or.inr ⟨u, Or.inr h⟩ => Or.inr ⟨u, Or.inl ⟨h.2, h.1⟩⟩⟩
  loopless := by exact codedSimpleGraph_loopless Γ enc

/-- Definitional characterization of adjacency in `codedSimpleGraph Γ enc`. -/
@[grind =]
theorem codedSimpleGraph_adj_iff {V : Type*} (Γ : SimpleGraph V) (enc : V ↪ ℕ) (x y : ℕ) :
    (codedSimpleGraph Γ enc).Adj x y ↔
      (∃ u v : V, x = 3 * enc u ∧ y = 3 * enc v ∧ Γ.Adj u v) ∨
        (∃ u : V,
          (x = 3 * enc u ∧ (y = 3 * enc u + 1 ∨ y = 3 * enc u + 2)) ∨
            ((x = 3 * enc u + 1 ∨ x = 3 * enc u + 2) ∧ y = 3 * enc u)) :=
  Iff.rfl

/-- Two code vertices `3 * enc u` and `3 * enc v` are adjacent in `codedSimpleGraph Γ enc` if and
only if `u` and `v` are adjacent in `Γ`. -/
@[grind =]
theorem codedSimpleGraph_adj_three_mul_three_mul_iff {V : Type*} (Γ : SimpleGraph V)
    (enc : V ↪ ℕ) (u v : V) :
    (codedSimpleGraph Γ enc).Adj (3 * enc u) (3 * enc v) ↔ Γ.Adj u v := by
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨u, v, rfl, rfl, h⟩⟩
  rw [codedSimpleGraph_adj_iff] at h
  rcases h with ⟨u', v', hu, hv, hadj⟩ | ⟨u', ⟨_, hy | hy⟩ | ⟨hx | hx, _⟩⟩
  · obtain rfl : u' = u := enc.injective (by omega)
    obtain rfl : v' = v := enc.injective (by omega)
    exact hadj
  all_goals omega

/-- Constant-expanded two-neighbors domain formula on `ℕ` over `(∅ : Set ℕ)`, defined by lifting
`graphHasAtLeastNeighborsFormula 2` along `Language.graph.lhomWithConstants (∅ : Set ℕ)`. -/
noncomputable def codedSimpleGraphDomainFormula :
    Language.graph[[(∅ : Set ℕ)]].Formula (Fin 1) :=
  (Language.graph.lhomWithConstants (∅ : Set ℕ)).onFormula (graphHasAtLeastNeighborsFormula 2)

/-- Definitional expansion of `codedSimpleGraphDomainFormula`. -/
theorem codedSimpleGraphDomainFormula_def :
    codedSimpleGraphDomainFormula =
      (Language.graph.lhomWithConstants (∅ : Set ℕ)).onFormula
        (graphHasAtLeastNeighborsFormula 2) :=
  rfl

/-- A unary tuple `x : Fin 1 → ℕ` realizes `codedSimpleGraphDomainFormula` in
`codedSimpleGraph Γ enc` expanded by `(∅ : Set ℕ)` if and only if `x 0 = 3 * enc u` for some
`u : V`. -/
theorem realize_codedSimpleGraphDomainFormula_iff {V : Type*} (Γ : SimpleGraph V)
    (enc : V ↪ ℕ) (x : Fin 1 → ℕ) :
    @Formula.Realize _ ℕ
      (@Language.withConstantsStructure Language.graph ℕ (codedSimpleGraph Γ enc).structure
        (∅ : Set ℕ) _)
      _ codedSimpleGraphDomainFormula x ↔
      ∃ u : V, x 0 = 3 * enc u := by
  let _ : Language.graph.Structure ℕ := (codedSimpleGraph Γ enc).structure
  rw [codedSimpleGraphDomainFormula_def, LHom.realize_onFormula,
    realize_graphHasAtLeastNeighborsFormula_iff]
  refine ⟨fun ⟨w, hne⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hadj0 : (codedSimpleGraph Γ enc).Adj (x 0) (w 0).1 := (w 0).2
    have hadj1 : (codedSimpleGraph Γ enc).Adj (x 0) (w 1).1 := (w 1).2
    have hw01 : (w 0).1 ≠ (w 1).1 := fun h ↦
      absurd (hne (Subtype.ext h)) (by decide)
    rw [codedSimpleGraph_adj_iff] at hadj0 hadj1
    rcases hadj0 with ⟨u, _, hx, _, _⟩ | ⟨u, ⟨hx, _⟩ | ⟨hx, hy0⟩⟩
    · exact ⟨u, hx⟩
    · exact ⟨u, hx⟩
    · exfalso
      rcases hadj1 with ⟨u', _, hx', _, _⟩ | ⟨u', ⟨hx', _⟩ | ⟨hx', hy1⟩⟩ <;> omega
  · have h1 : (codedSimpleGraph Γ enc).Adj (x 0) (3 * enc u + 1) :=
      Or.inr ⟨u, Or.inl ⟨hu, Or.inl rfl⟩⟩
    have h2 : (codedSimpleGraph Γ enc).Adj (x 0) (3 * enc u + 2) :=
      Or.inr ⟨u, Or.inl ⟨hu, Or.inr rfl⟩⟩
    refine ⟨![⟨3 * enc u + 1, h1⟩, ⟨3 * enc u + 2, h2⟩], fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Coordinate map sending each unary domain tuple realizing `codedSimpleGraphDomainFormula` in
`codedSimpleGraph Γ enc` to its unique decoded vertex in `V`. -/
noncomputable def codedSimpleGraphCoord {V : Type*} (Γ : SimpleGraph V) (enc : V ↪ ℕ)
    (x : {x : Fin 1 → ℕ //
      @Formula.Realize _ ℕ
        (@Language.withConstantsStructure Language.graph ℕ (codedSimpleGraph Γ enc).structure
          (∅ : Set ℕ) _)
        _ codedSimpleGraphDomainFormula x}) : V :=
  ((realize_codedSimpleGraphDomainFormula_iff Γ enc x.1).mp x.2).choose

/-- Definitional expansion of `codedSimpleGraphCoord`. -/
theorem codedSimpleGraphCoord_def {V : Type*} (Γ : SimpleGraph V) (enc : V ↪ ℕ)
    (x : {x : Fin 1 → ℕ //
      @Formula.Realize _ ℕ
        (@Language.withConstantsStructure Language.graph ℕ (codedSimpleGraph Γ enc).structure
          (∅ : Set ℕ) _)
        _ codedSimpleGraphDomainFormula x}) :
    codedSimpleGraphCoord Γ enc x =
      ((realize_codedSimpleGraphDomainFormula_iff Γ enc x.1).mp x.2).choose :=
  rfl

/-- Every unary tuple `x` realizing `codedSimpleGraphDomainFormula` has coordinate `x.1 0` equal to
`3 * enc (codedSimpleGraphCoord Γ enc x)`. -/
lemma three_mul_enc_codedSimpleGraphCoord {V : Type*} (Γ : SimpleGraph V) (enc : V ↪ ℕ)
    (x : {x : Fin 1 → ℕ //
      @Formula.Realize _ ℕ
        (@Language.withConstantsStructure Language.graph ℕ (codedSimpleGraph Γ enc).structure
          (∅ : Set ℕ) _)
        _ codedSimpleGraphDomainFormula x}) :
    x.1 0 = 3 * enc (codedSimpleGraphCoord Γ enc x) :=
  ((realize_codedSimpleGraphDomainFormula_iff Γ enc x.1).mp x.2).choose_spec

/-- On the canonical code tuple `fun _ ↦ 3 * enc u`, `codedSimpleGraphCoord Γ enc` evaluates to
`u`. -/
@[simp]
theorem codedSimpleGraphCoord_three_mul {V : Type*} (Γ : SimpleGraph V) (enc : V ↪ ℕ) (u : V)
    (hx : @Formula.Realize _ ℕ
      (@Language.withConstantsStructure Language.graph ℕ (codedSimpleGraph Γ enc).structure
        (∅ : Set ℕ) _)
      _ codedSimpleGraphDomainFormula (fun _ : Fin 1 ↦ 3 * enc u)) :
    codedSimpleGraphCoord Γ enc ⟨fun _ ↦ 3 * enc u, hx⟩ = u := by
  have hspec := three_mul_enc_codedSimpleGraphCoord Γ enc ⟨fun _ ↦ 3 * enc u, hx⟩
  dsimp only at hspec
  exact enc.injective (by omega)

/-- The coordinate map `codedSimpleGraphCoord Γ enc` is surjective onto `V`. -/
lemma surjective_codedSimpleGraphCoord {V : Type*} (Γ : SimpleGraph V) (enc : V ↪ ℕ) :
    Function.Surjective (codedSimpleGraphCoord Γ enc) := fun u ↦
  ⟨⟨fun _ ↦ 3 * enc u, (realize_codedSimpleGraphDomainFormula_iff Γ enc _).mpr ⟨u, rfl⟩⟩,
    codedSimpleGraphCoord_three_mul Γ enc u _⟩

/-- Syntactic equality on unary domain tuples in `codedSimpleGraph Γ enc` characterizes equality of
their `codedSimpleGraphCoord` values. -/
lemma realize_equal_iff_codedSimpleGraphCoord_eq {V : Type*} (Γ : SimpleGraph V) (enc : V ↪ ℕ)
    (x y : {x : Fin 1 → ℕ //
      @Formula.Realize _ ℕ
        (@Language.withConstantsStructure Language.graph ℕ (codedSimpleGraph Γ enc).structure
          (∅ : Set ℕ) _)
        _ codedSimpleGraphDomainFormula x}) :
    @Formula.Realize _ ℕ
      (@Language.withConstantsStructure Language.graph ℕ (codedSimpleGraph Γ enc).structure
        (∅ : Set ℕ) _)
      _ (Term.equal (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0))) (Sum.elim x.1 y.1) ↔
      codedSimpleGraphCoord Γ enc x = codedSimpleGraphCoord Γ enc y := by
  let _ : Language.graph.Structure ℕ := (codedSimpleGraph Γ enc).structure
  have hx := three_mul_enc_codedSimpleGraphCoord Γ enc x
  have hy := three_mul_enc_codedSimpleGraphCoord Γ enc y
  simp only [Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h ↦ enc.injective (by omega), fun h ↦ by rw [hx, hy, h]⟩

/-- Constant-expanded binary adjacency formula on `ℕ` over `(∅ : Set ℕ)`, obtained by lifting
`graphAdjFormula` along `Language.graph.lhomWithConstants (∅ : Set ℕ)`. -/
def codedSimpleGraphAdjFormula :
    Language.graph[[(∅ : Set ℕ)]].Formula (Fin 1 ⊕ Fin 1) :=
  (Language.graph.lhomWithConstants (∅ : Set ℕ)).onFormula graphAdjFormula

/-- Definitional expansion of `codedSimpleGraphAdjFormula`. -/
theorem codedSimpleGraphAdjFormula_def :
    codedSimpleGraphAdjFormula =
      (Language.graph.lhomWithConstants (∅ : Set ℕ)).onFormula graphAdjFormula :=
  rfl

/-- Realization of `codedSimpleGraphAdjFormula` on unary domain tuples `x, y` agrees with adjacency
of their `codedSimpleGraphCoord` images in `Γ`. -/
@[simp]
lemma realize_codedSimpleGraphAdjFormula_iff {V : Type*} (Γ : SimpleGraph V) (enc : V ↪ ℕ)
    (x y : {x : Fin 1 → ℕ //
      @Formula.Realize _ ℕ
        (@Language.withConstantsStructure Language.graph ℕ (codedSimpleGraph Γ enc).structure
          (∅ : Set ℕ) _)
        _ codedSimpleGraphDomainFormula x}) :
    @Formula.Realize _ ℕ
      (@Language.withConstantsStructure Language.graph ℕ (codedSimpleGraph Γ enc).structure
        (∅ : Set ℕ) _)
      _ codedSimpleGraphAdjFormula (Sum.elim x.1 y.1) ↔
      @Structure.RelMap Language.graph V Γ.structure 2 Language.adj
        ![codedSimpleGraphCoord Γ enc x, codedSimpleGraphCoord Γ enc y] := by
  let _ : Language.graph.Structure V := Γ.structure
  let _ : Language.graph.Structure ℕ := (codedSimpleGraph Γ enc).structure
  rw [codedSimpleGraphAdjFormula_def, LHom.realize_onFormula, realize_graphAdjFormula_iff,
    three_mul_enc_codedSimpleGraphCoord Γ enc x, three_mul_enc_codedSimpleGraphCoord Γ enc y,
    codedSimpleGraph_adj_three_mul_three_mul_iff]
  exact Iff.rfl

/-- Positive and negative adjacency witnesses on the nontrivial carrier `Fin 2`: under
`Fin.valEmbedding : Fin 2 ↪ ℕ`, code vertices `0` and `3` are adjacent in
`codedSimpleGraph (⊤ : SimpleGraph (Fin 2)) Fin.valEmbedding`, whereas `0` and `3` are not adjacent
in `codedSimpleGraph (⊥ : SimpleGraph (Fin 2)) Fin.valEmbedding` and pendant leaves `1` and `2` are
not adjacent in `codedSimpleGraph (⊤ : SimpleGraph (Fin 2)) Fin.valEmbedding`. -/
theorem codedSimpleGraph_adj_top_and_not_adj_bot_fin_two :
    (codedSimpleGraph (⊤ : SimpleGraph (Fin 2)) Fin.valEmbedding).Adj 0 3 ∧
      ¬ (codedSimpleGraph (⊥ : SimpleGraph (Fin 2)) Fin.valEmbedding).Adj 0 3 ∧
      ¬ (codedSimpleGraph (⊤ : SimpleGraph (Fin 2)) Fin.valEmbedding).Adj 1 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h03 :
        (codedSimpleGraph (⊤ : SimpleGraph (Fin 2)) Fin.valEmbedding).Adj
          (3 * Fin.valEmbedding (0 : Fin 2)) (3 * Fin.valEmbedding (1 : Fin 2)) :=
      (codedSimpleGraph_adj_three_mul_three_mul_iff _ _ 0 1).mpr (by decide)
    exact h03
  · have h03 :
        ¬ (codedSimpleGraph (⊥ : SimpleGraph (Fin 2)) Fin.valEmbedding).Adj
          (3 * Fin.valEmbedding (0 : Fin 2)) (3 * Fin.valEmbedding (1 : Fin 2)) := by
      rw [codedSimpleGraph_adj_three_mul_three_mul_iff]
      exact SimpleGraph.bot_adj 0 1 |>.mp
    exact h03
  · rw [codedSimpleGraph_adj_iff]
    rintro (⟨u, v, hu, hv, _⟩ | ⟨u, ⟨hu, _⟩ | ⟨_, hv⟩⟩) <;> omega

/-- Positive and negative domain-formula witnesses on `Fin 2`: in
`codedSimpleGraph (⊤ : SimpleGraph (Fin 2)) Fin.valEmbedding`, vertex `0` realizes
`codedSimpleGraphDomainFormula` whereas pendant leaf `1` does not. -/
theorem realize_codedSimpleGraphDomainFormula_zero_and_not_one_fin_two :
    @Formula.Realize _ ℕ
        (@Language.withConstantsStructure Language.graph ℕ
          (codedSimpleGraph (⊤ : SimpleGraph (Fin 2)) Fin.valEmbedding).structure
          (∅ : Set ℕ) _)
        _ codedSimpleGraphDomainFormula (fun _ ↦ 0) ∧
      ¬ @Formula.Realize _ ℕ
          (@Language.withConstantsStructure Language.graph ℕ
            (codedSimpleGraph (⊤ : SimpleGraph (Fin 2)) Fin.valEmbedding).structure
            (∅ : Set ℕ) _)
          _ codedSimpleGraphDomainFormula (fun _ ↦ 1) := by
  rw [realize_codedSimpleGraphDomainFormula_iff, realize_codedSimpleGraphDomainFormula_iff]
  exact ⟨⟨0, rfl⟩, fun ⟨_, hu⟩ ↦ by omega⟩

end FirstOrder.Language

end VertexCodedSimpleGraph

section TriangleLocalization

/- Explicit universe parameters `u u₁ u₂` allow the coding vertex carrier
`StructureCodingVertex L M : Type u` to inhabit the same universe `u` as `M : Type u` while keeping
the finite language `L : Language.{u₁, u₂}` polymorphic across `u₁, u₂`. -/
universe u u₁ u₂

open FirstOrder

namespace FirstOrder.Language

variable {L : Language.{u₁, u₂}} {M : Type u} [L.Structure M]
variable [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]

/-- Any two adjacent vertices in `structureCodingGraph L M` outside the triangle helper vertices
have opposite `vertexParity`. -/
theorem vertexParity_ne_of_adj {x y : StructureCodingVertex L M}
    (hx : isTriHelper x = false) (hy : isTriHelper y = false)
    (h : (structureCodingGraph L M).Adj x y) :
    vertexParity x ≠ vertexParity y := by
  rcases x with a | v
  · rcases y with b | w
    · exact h.elim
    · exact (vertexParity_ne_of_adj_nonElem hy h.symm).symm
  · exact vertexParity_ne_of_adj_nonElem hx h

/-- Every neighbor of a triangle helper vertex in `structureCodingGraph L M` is either a domain
element vertex `.elem a` or another triangle helper vertex. -/
theorem adj_of_isTriHelper {z u : StructureCodingVertex L M}
    (hz : isTriHelper z = true) (hadj : (structureCodingGraph L M).Adj z u) :
    (∃ a : M, u = .elem a) ∨ isTriHelper u = true := by
  rcases z with a | ⟨⟨a | a | _ | _ | _ | _ | _ | _ | _ | _⟩ | _ | _ | _⟩ <;>
    try (cases hz; done)
  all_goals
    simp only [structureCodingGraph_adj_nonElem_left, nonElemDeg_core_elemTri₁,
      nonElemDeg_core_elemTri₂, nonElemNeighbor_core_elemTri₁, nonElemNeighbor_core_elemTri₂,
      Fin.exists_cases_eq_iff, Fin.exists_fin_one] at hadj
    rcases hadj with rfl | rfl
    · exact Or.inl ⟨a, rfl⟩
    · simp

/-- Every domain element vertex `.elem a` in `structureCodingGraph L M` has at least three pairwise
distinct neighbors and therefore realizes `graphHasAtLeastNeighborsFormula 3`. -/
theorem elem_hasAtLeastNeighborsFormula_three (a : M) :
    @Formula.Realize Language.graph _ (structureCodingGraph L M).structure _
      (graphHasAtLeastNeighborsFormula 3) (fun _ ↦ .elem a) := by
  rw [realize_graphHasAtLeastNeighborsFormula_iff]
  have h0 : (structureCodingGraph L M).Adj (.elem a) (.nonElem (.core (.elemTri₁ a))) :=
    ⟨(0 : Fin 2), rfl⟩
  have h1 : (structureCodingGraph L M).Adj (.elem a) (.nonElem (.core (.elemTri₂ a))) :=
    ⟨(0 : Fin 2), rfl⟩
  have h2 : (structureCodingGraph L M).Adj (.elem a) (.nonElem (.elemLeaf a)) :=
    ⟨(0 : Fin 1), rfl⟩
  refine ⟨![⟨_, h0⟩, ⟨_, h1⟩, ⟨_, h2⟩], fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

end FirstOrder.Language

end TriangleLocalization

section GraphDomainFormula

open FirstOrder

namespace FirstOrder.Language

/-- Domain `Language.graph` formula $\delta_{\mathrm{dom}}(x_0)$ asserting that $x_0$ lies in a
triangle and has at least three pairwise distinct neighbors. -/
noncomputable def graphDomainFormula : Language.graph.Formula (Fin 1) :=
  graphHasTriangleFormula ⊓ graphHasAtLeastNeighborsFormula 3

/-- Definitional expansion of `graphDomainFormula`. -/
theorem graphDomainFormula_def :
    graphDomainFormula = graphHasTriangleFormula ⊓ graphHasAtLeastNeighborsFormula 3 :=
  rfl

/-- Relabeling of `graphDomainFormula` to variable `a : α`. -/
noncomputable def graphDomainVar {α : Type*} (a : α) : Language.graph.Formula α :=
  graphDomainFormula.relabel (fun _ ↦ a)

/-- Definitional expansion of `graphDomainVar`. -/
theorem graphDomainVar_def {α : Type*} (a : α) :
    graphDomainVar a = graphDomainFormula.relabel (fun _ ↦ a) :=
  rfl

/-- Realization of `graphDomainVar a` under `v : α → V` reduces to realization of
`graphDomainFormula` at `fun _ ↦ v a`. -/
@[simp]
theorem realize_graphDomainVar {V : Type*} (Γ : SimpleGraph V) {α : Type*} (a : α) (v : α → V) :
    @Formula.Realize Language.graph V Γ.structure α (graphDomainVar a) v ↔
      @Formula.Realize Language.graph V Γ.structure (Fin 1)
        graphDomainFormula (fun _ ↦ v a) := by
  let _ := Γ.structure
  rw [graphDomainVar_def, Formula.realize_relabel]
  rfl

end FirstOrder.Language

end GraphDomainFormula

section DomainAndConnectorCharacterization

/- Explicit universe parameters `u u₁ u₂` allow the coding vertex carrier
`StructureCodingVertex L M : Type u` to inhabit the same universe `u` as `M : Type u` while keeping
the finite language `L : Language.{u₁, u₂}` polymorphic across `u₁, u₂`. -/
universe u u₁ u₂

open FirstOrder

namespace FirstOrder.Language

variable {L : Language.{u₁, u₂}} {M : Type u} [L.Structure M]
variable [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]

/-- A unary tuple `x : Fin 1 → StructureCodingVertex L M` realizes `graphDomainFormula` in
`structureCodingGraph L M` if and only if `x 0` is a domain element vertex `.elem a`. -/
theorem realize_graphDomainFormula_iff (x : Fin 1 → StructureCodingVertex L M) :
    @Formula.Realize Language.graph _ (structureCodingGraph L M).structure _
      graphDomainFormula x ↔ ∃ a : M, x 0 = .elem a := by
  let _ := (structureCodingGraph L M).structure
  rw [graphDomainFormula_def, Formula.realize_inf]
  constructor
  · rintro ⟨htri_f, hdeg⟩
    rw [realize_graphHasTriangleFormula_iff] at htri_f
    rcases htri_f with ⟨w₀, w₁, h0, h1, h01⟩
    have htri : isTriHelper (x 0) = true ∨ isTriHelper w₀ = true ∨ isTriHelper w₁ = true := by
      by_contra! hnot
      simp only [Bool.not_eq_true] at hnot
      have hp0 := vertexParity_ne_of_adj hnot.1 hnot.2.1 h0
      have hp1 := vertexParity_ne_of_adj hnot.1 hnot.2.2 h1
      have hp01 := vertexParity_ne_of_adj hnot.2.1 hnot.2.2 h01
      revert hp0 hp1 hp01
      cases vertexParity (x 0) <;> cases vertexParity w₀ <;> cases vertexParity w₁ <;> decide
    have hcase : (∃ a : M, x 0 = .elem a) ∨ isTriHelper (x 0) = true := by
      rcases htri with hx | hw0 | hw1
      · exact Or.inr hx
      · exact adj_of_isTriHelper hw0 h0.symm
      · exact adj_of_isTriHelper hw1 h1.symm
    rcases hcase with h | htri_x
    · exact h
    · rw [show x = fun _ ↦ x 0 from funext fun i ↦ congrArg x (Subsingleton.elim i 0)] at hdeg
      generalize x 0 = x₀ at htri_x hdeg
      rcases x₀ with a | ⟨⟨a | a | _ | _ | _ | _ | _ | _ | _ | _⟩ | _ | _ | _⟩ <;>
        try (cases htri_x; done)
      all_goals
        rw [realize_graphHasAtLeastNeighborsFormula_nonElem_iff] at hdeg
        simp only [nonElemDeg_core_elemTri₁, nonElemDeg_core_elemTri₂] at hdeg
        omega
  · rintro ⟨a, hx⟩
    rw [show x = fun _ ↦ .elem a from
      funext fun i ↦ (congrArg x (Subsingleton.elim i 0)).trans hx]
    rw [realize_graphHasTriangleFormula_iff]
    refine ⟨⟨.nonElem (.core (.elemTri₁ a)), .nonElem (.core (.elemTri₂ a)),
      ⟨(0 : Fin 2), rfl⟩, ⟨(0 : Fin 2), rfl⟩, ⟨(1 : Fin 2), rfl⟩⟩,
      elem_hasAtLeastNeighborsFormula_three a⟩

/-- A vertex `x : StructureCodingVertex L M` fails to realize `graphDomainFormula` in
`structureCodingGraph L M` if and only if `x` is a non-element vertex `.nonElem v`. -/
theorem not_realize_graphDomainFormula_iff (x : StructureCodingVertex L M) :
    ¬ @Formula.Realize Language.graph _ (structureCodingGraph L M).structure _
        graphDomainFormula (fun _ ↦ x) ↔
      ∃ v : NonElemVertex L M, x = .nonElem v := by
  rcases x with a | v <;> simp [realize_graphDomainFormula_iff]

/-- Positive and negative witnesses for `graphDomainFormula` on any nontrivial `L`-structure `M`:
there exist two distinct vertices `x₁ ≠ x₂` in `StructureCodingVertex L M` both realizing
`graphDomainFormula`, together with a third vertex `y` realizing `graphHasTriangleFormula` that
does not realize `graphDomainFormula`. -/
theorem exists_graphDomainFormula_pos_and_neg_of_nontrivial [Nontrivial M] :
    ∃ x₁ x₂ y : StructureCodingVertex L M,
      x₁ ≠ x₂ ∧
        @Formula.Realize Language.graph _ (structureCodingGraph L M).structure _
          graphDomainFormula (fun _ ↦ x₁) ∧
        @Formula.Realize Language.graph _ (structureCodingGraph L M).structure _
          graphDomainFormula (fun _ ↦ x₂) ∧
        @Formula.Realize Language.graph _ (structureCodingGraph L M).structure _
          graphHasTriangleFormula (fun _ ↦ y) ∧
        ¬ @Formula.Realize Language.graph _ (structureCodingGraph L M).structure _
          graphDomainFormula (fun _ ↦ y) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne M
  refine ⟨.elem a, .elem b, .nonElem (.core (.elemTri₁ a)),
    fun h ↦ hab (by injection h),
    (realize_graphDomainFormula_iff _).mpr ⟨a, rfl⟩,
    (realize_graphDomainFormula_iff _).mpr ⟨b, rfl⟩, ?_, by simp [realize_graphDomainFormula_iff]⟩
  rw [realize_graphHasTriangleFormula_iff]
  exact ⟨.elem a, .nonElem (.core (.elemTri₂ a)),
    ⟨(0 : Fin 2), rfl⟩, ⟨(1 : Fin 2), rfl⟩, ⟨(0 : Fin 2), rfl⟩⟩

/-- Every non-element neighbor `.nonElem w` of a function hub `.nonElem (.core (.funHub t))` in
`structureCodingGraph L M` satisfies `2 ≤ nonElemDeg w`. -/
theorem two_le_nonElemDeg_of_adj_funHub {t : FunWitness L M} {w : NonElemVertex L M}
    (h : (structureCodingGraph L M).Adj (.nonElem (.core (.funHub t))) (.nonElem w)) :
    2 ≤ nonElemDeg w := by
  simp only [structureCodingGraph_adj_nonElem_left, nonElemDeg_core_funHub,
    nonElemNeighbor_core_funHub, Fin.exists_cases_eq_iff, StructureCodingVertex.nonElem.injEq] at h
  rcases h with rfl | rfl | ⟨i, rfl⟩ <;>
    simp only [nonElemDeg_core_funSymTag, nonElemDeg_core_funOutConn,
      nonElemDeg_core_funInConn] <;> omega

/-- Every non-element neighbor `.nonElem w` of a relation hub `.nonElem (.core (.relHub t))` in
`structureCodingGraph L M` satisfies `2 ≤ nonElemDeg w`. -/
theorem two_le_nonElemDeg_of_adj_relHub {t : RelWitness L M} {w : NonElemVertex L M}
    (h : (structureCodingGraph L M).Adj (.nonElem (.core (.relHub t))) (.nonElem w)) :
    2 ≤ nonElemDeg w := by
  simp only [structureCodingGraph_adj_nonElem_left, nonElemDeg_core_relHub,
    nonElemNeighbor_core_relHub, Fin.exists_cases_eq_iff, StructureCodingVertex.nonElem.injEq] at h
  rcases h with rfl | rfl | ⟨i, rfl⟩ <;>
    simp only [nonElemDeg_core_relSymTag, nonElemDeg_core_relHubPad,
      nonElemDeg_core_relConn] <;> omega

/-- Any vertex `leaf : StructureCodingVertex L M` that fails to realize
`graphHasAtLeastNeighborsFormula 2` in `structureCodingGraph L M` is a non-element vertex
`.nonElem w` with `nonElemDeg w < 2`. -/
theorem exists_nonElem_of_not_hasAtLeastNeighborsFormula_two {leaf : StructureCodingVertex L M}
    (hleaf : ¬ @Formula.Realize Language.graph _ (structureCodingGraph L M).structure _
      (graphHasAtLeastNeighborsFormula 2) (fun _ ↦ leaf)) :
    ∃ w : NonElemVertex L M, leaf = .nonElem w ∧ nonElemDeg w < 2 := by
  rcases leaf with a | w
  · exfalso
    have h3 := elem_hasAtLeastNeighborsFormula_three (L := L) a
    rw [realize_graphHasAtLeastNeighborsFormula_iff] at h3 hleaf
    obtain ⟨u, hu⟩ := h3
    exact hleaf ⟨fun i : Fin 2 ↦ u (Fin.castLE (by decide) i),
      hu.comp (Fin.castLE_injective (by decide))⟩
  · rw [realize_graphHasAtLeastNeighborsFormula_nonElem_iff] at hleaf
    exact ⟨w, rfl, by omega⟩

/-- The output connector `.nonElem (.core (.funOutConn t))` of a function witness `t` is adjacent to
`.elem b` in `structureCodingGraph L M` if and only if `b` equals the output `t.1.2.2.2`. -/
theorem adj_funOutConn_elem_iff (t : FunWitness L M) (b : M) :
    (structureCodingGraph L M).Adj (.nonElem (.core (.funOutConn t))) (.elem b) ↔
      b = t.1.2.2.2 := by
  simp only [structureCodingGraph_adj_nonElem_left, nonElemDeg_core_funOutConn,
    nonElemNeighbor_core_funOutConn, Fin.exists_cases_eq_iff]
  simp [eq_comm]

/-- The `r`-th input connector `.nonElem (.core (.funInConn t r))` of a function witness `t` is
adjacent to `.elem a` in `structureCodingGraph L M` if and only if `a` equals the `r`-th input
`t.1.2.2.1 r`. -/
theorem adj_funInConn_elem_iff (t : FunWitness L M) (r : Fin t.1.2.1) (a : M) :
    (structureCodingGraph L M).Adj (.nonElem (.core (.funInConn t r))) (.elem a) ↔
      a = t.1.2.2.1 r := by
  simp only [structureCodingGraph_adj_nonElem_left, nonElemDeg_core_funInConn,
    nonElemNeighbor_core_funInConn, Fin.exists_cases_eq_iff]
  simp [eq_comm]

/-- The `r`-th argument connector `.nonElem (.core (.relConn t r))` of a relation witness `t` is
adjacent to `.elem a` in `structureCodingGraph L M` if and only if `a` equals the `r`-th argument
`t.1.2.2 r`. -/
theorem adj_relConn_elem_iff (t : RelWitness L M) (r : Fin t.1.2.1) (a : M) :
    (structureCodingGraph L M).Adj (.nonElem (.core (.relConn t r))) (.elem a) ↔
      a = t.1.2.2 r := by
  simp only [structureCodingGraph_adj_nonElem_left, nonElemDeg_core_relConn,
    nonElemNeighbor_core_relConn, Fin.exists_cases_eq_iff]
  simp [eq_comm]

end FirstOrder.Language

end DomainAndConnectorCharacterization

section AtomicRecoveryFormulas

open FirstOrder

namespace FirstOrder.Language

/-- First-order `Language.graph` formula translating the graph of an `l`-ary function symbol with
symbol code `c` via its hub, symbol-tag, output-connector, and input-connector vertices. -/
noncomputable def graphFunFormula (c l : ℕ) :
    Language.graph.Formula ((Fin l × Fin 1) ⊕ Fin 1) :=
  let hVar : ((Fin l × Fin 1) ⊕ Fin 1) ⊕ (Fin 4 ⊕ Fin l) := Sum.inr (Sum.inl 0)
  let sVar : ((Fin l × Fin 1) ⊕ Fin 1) ⊕ (Fin 4 ⊕ Fin l) := Sum.inr (Sum.inl 1)
  let leafVar : ((Fin l × Fin 1) ⊕ Fin 1) ⊕ (Fin 4 ⊕ Fin l) := Sum.inr (Sum.inl 2)
  let uOutVar : ((Fin l × Fin 1) ⊕ Fin 1) ⊕ (Fin 4 ⊕ Fin l) := Sum.inr (Sum.inl 3)
  let uInVar (i : Fin l) : ((Fin l × Fin 1) ⊕ Fin 1) ⊕ (Fin 4 ⊕ Fin l) := Sum.inr (Sum.inr i)
  let xVar (i : Fin l) : ((Fin l × Fin 1) ⊕ Fin 1) ⊕ (Fin 4 ⊕ Fin l) :=
    Sum.inl (Sum.inl (i, 0))
  let yVar : ((Fin l × Fin 1) ⊕ Fin 1) ⊕ (Fin 4 ⊕ Fin l) := Sum.inl (Sum.inr 0)
  Formula.iExs (Fin 4 ⊕ Fin l)
    (∼(graphDomainVar sVar) ⊓
      (graphHasExactNeighborsVar (4 * c + 5) sVar ⊓
        (graphAdjVar sVar leafVar ⊓
          (∼(graphHasAtLeastNeighborsVar 2 leafVar) ⊓
            (graphAdjVar sVar hVar ⊓
              (graphHasAtLeastNeighborsVar 2 hVar ⊓
                (graphAdjVar hVar uOutVar ⊓
                  (graphHasExactNeighborsVar 4 uOutVar ⊓
                    (graphAdjVar uOutVar yVar ⊓
                      (Formula.iInf fun i : Fin l ↦
                        graphAdjVar hVar (uInVar i) ⊓
                          (graphHasExactNeighborsVar (2 * i.1 + 6) (uInVar i) ⊓
                            graphAdjVar (uInVar i) (xVar i))))))))))))

/-- Definitional expansion of `graphFunFormula`. -/
theorem graphFunFormula_def (c l : ℕ) :
    graphFunFormula c l =
      let hVar : ((Fin l × Fin 1) ⊕ Fin 1) ⊕ (Fin 4 ⊕ Fin l) := Sum.inr (Sum.inl 0)
      let sVar : ((Fin l × Fin 1) ⊕ Fin 1) ⊕ (Fin 4 ⊕ Fin l) := Sum.inr (Sum.inl 1)
      let leafVar : ((Fin l × Fin 1) ⊕ Fin 1) ⊕ (Fin 4 ⊕ Fin l) := Sum.inr (Sum.inl 2)
      let uOutVar : ((Fin l × Fin 1) ⊕ Fin 1) ⊕ (Fin 4 ⊕ Fin l) := Sum.inr (Sum.inl 3)
      let uInVar (i : Fin l) : ((Fin l × Fin 1) ⊕ Fin 1) ⊕ (Fin 4 ⊕ Fin l) := Sum.inr (Sum.inr i)
      let xVar (i : Fin l) : ((Fin l × Fin 1) ⊕ Fin 1) ⊕ (Fin 4 ⊕ Fin l) :=
        Sum.inl (Sum.inl (i, 0))
      let yVar : ((Fin l × Fin 1) ⊕ Fin 1) ⊕ (Fin 4 ⊕ Fin l) := Sum.inl (Sum.inr 0)
      Formula.iExs (Fin 4 ⊕ Fin l)
        (∼(graphDomainVar sVar) ⊓
          (graphHasExactNeighborsVar (4 * c + 5) sVar ⊓
            (graphAdjVar sVar leafVar ⊓
              (∼(graphHasAtLeastNeighborsVar 2 leafVar) ⊓
                (graphAdjVar sVar hVar ⊓
                  (graphHasAtLeastNeighborsVar 2 hVar ⊓
                    (graphAdjVar hVar uOutVar ⊓
                      (graphHasExactNeighborsVar 4 uOutVar ⊓
                        (graphAdjVar uOutVar yVar ⊓
                          (Formula.iInf fun i : Fin l ↦
                            graphAdjVar hVar (uInVar i) ⊓
                              (graphHasExactNeighborsVar (2 * i.1 + 6) (uInVar i) ⊓
                                graphAdjVar (uInVar i) (xVar i)))))))))))) :=
  rfl

/-- First-order `Language.graph` formula translating an `l`-ary relation symbol with symbol code
`c` via its hub, symbol-tag, and argument-connector vertices. -/
noncomputable def graphRelFormula (c l : ℕ) :
    Language.graph.Formula (Fin l × Fin 1) :=
  let hVar : (Fin l × Fin 1) ⊕ (Fin 3 ⊕ Fin l) := Sum.inr (Sum.inl 0)
  let sVar : (Fin l × Fin 1) ⊕ (Fin 3 ⊕ Fin l) := Sum.inr (Sum.inl 1)
  let leafVar : (Fin l × Fin 1) ⊕ (Fin 3 ⊕ Fin l) := Sum.inr (Sum.inl 2)
  let uVar (i : Fin l) : (Fin l × Fin 1) ⊕ (Fin 3 ⊕ Fin l) := Sum.inr (Sum.inr i)
  let xVar (i : Fin l) : (Fin l × Fin 1) ⊕ (Fin 3 ⊕ Fin l) := Sum.inl (i, 0)
  Formula.iExs (Fin 3 ⊕ Fin l)
    (∼(graphDomainVar sVar) ⊓
      (graphHasExactNeighborsVar (4 * c + 7) sVar ⊓
        (graphAdjVar sVar leafVar ⊓
          (∼(graphHasAtLeastNeighborsVar 2 leafVar) ⊓
            (graphAdjVar sVar hVar ⊓
              (graphHasAtLeastNeighborsVar 2 hVar ⊓
                (Formula.iInf fun i : Fin l ↦
                  graphAdjVar hVar (uVar i) ⊓
                    (graphHasExactNeighborsVar (2 * i.1 + 6) (uVar i) ⊓
                      graphAdjVar (uVar i) (xVar i)))))))))

/-- Definitional expansion of `graphRelFormula`. -/
theorem graphRelFormula_def (c l : ℕ) :
    graphRelFormula c l =
      let hVar : (Fin l × Fin 1) ⊕ (Fin 3 ⊕ Fin l) := Sum.inr (Sum.inl 0)
      let sVar : (Fin l × Fin 1) ⊕ (Fin 3 ⊕ Fin l) := Sum.inr (Sum.inl 1)
      let leafVar : (Fin l × Fin 1) ⊕ (Fin 3 ⊕ Fin l) := Sum.inr (Sum.inl 2)
      let uVar (i : Fin l) : (Fin l × Fin 1) ⊕ (Fin 3 ⊕ Fin l) := Sum.inr (Sum.inr i)
      let xVar (i : Fin l) : (Fin l × Fin 1) ⊕ (Fin 3 ⊕ Fin l) := Sum.inl (i, 0)
      Formula.iExs (Fin 3 ⊕ Fin l)
        (∼(graphDomainVar sVar) ⊓
          (graphHasExactNeighborsVar (4 * c + 7) sVar ⊓
            (graphAdjVar sVar leafVar ⊓
              (∼(graphHasAtLeastNeighborsVar 2 leafVar) ⊓
                (graphAdjVar sVar hVar ⊓
                  (graphHasAtLeastNeighborsVar 2 hVar ⊓
                    (Formula.iInf fun i : Fin l ↦
                      graphAdjVar hVar (uVar i) ⊓
                        (graphHasExactNeighborsVar (2 * i.1 + 6) (uVar i) ⊓
                          graphAdjVar (uVar i) (xVar i))))))))) :=
  rfl

end FirstOrder.Language

end AtomicRecoveryFormulas

section AtomicRecoveryProofs

/- Explicit universe parameters `u u₁ u₂` allow the coding vertex carrier
`StructureCodingVertex L M : Type u` to inhabit the same universe `u` as `M : Type u` while keeping
the finite language `L : Language.{u₁, u₂}` polymorphic across `u₁, u₂`. -/
universe u u₁ u₂

open FirstOrder

namespace FirstOrder.Language

variable {L : Language.{u₁, u₂}} {M : Type u} [L.Structure M]
variable [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]

private lemma eq_symTag_of_adj_leaf {s leaf : StructureCodingVertex L M} {d : ℕ}
    (hs_dom : ¬ @Formula.Realize Language.graph _ (structureCodingGraph L M).structure _
      graphDomainFormula (fun _ ↦ s))
    (hs_deg : @Formula.Realize Language.graph _ (structureCodingGraph L M).structure _
      (graphHasExactNeighborsFormula d) (fun _ ↦ s))
    (hadj_leaf : (structureCodingGraph L M).Adj s leaf)
    (hleaf : ¬ @Formula.Realize Language.graph _ (structureCodingGraph L M).structure _
      (graphHasAtLeastNeighborsFormula 2) (fun _ ↦ leaf))
    (hd_odd : d % 2 = 1) (hd_ge : 5 ≤ d) :
    (∃ t : FunWitness L M, s = .nonElem (.core (.funSymTag t)) ∧ 4 * t.1.1 + 5 = d) ∨
      (∃ t : RelWitness L M, s = .nonElem (.core (.relSymTag t)) ∧ 4 * t.1.1 + 7 = d) := by
  obtain ⟨v, rfl⟩ := (not_realize_graphDomainFormula_iff s).mp hs_dom
  rw [realize_graphHasExactNeighborsFormula_nonElem_iff] at hs_deg
  obtain ⟨w_leaf, rfl, hw_leaf⟩ := exists_nonElem_of_not_hasAtLeastNeighborsFormula_two hleaf
  rcases v with ⟨_ | _ | t | t | t | ⟨t, i⟩ | t | t | t | ⟨t, i⟩⟩ | _ | ⟨_, _⟩ | _ <;>
    simp only [nonElemDeg_core_elemTri₁, nonElemDeg_core_elemTri₂, nonElemDeg_core_funHub,
      nonElemDeg_core_funSymTag, nonElemDeg_core_funOutConn, nonElemDeg_core_funInConn,
      nonElemDeg_core_relHub, nonElemDeg_core_relHubPad, nonElemDeg_core_relSymTag,
      nonElemDeg_core_relConn, nonElemDeg_elemLeaf, nonElemDeg_coreLeaf,
      nonElemDeg_pad] at hs_deg <;> try omega
  · exact absurd (two_le_nonElemDeg_of_adj_funHub hadj_leaf) (by omega)
  · exact Or.inl ⟨t, rfl, hs_deg⟩
  · exact absurd (two_le_nonElemDeg_of_adj_relHub hadj_leaf) (by omega)
  · exact Or.inr ⟨t, rfl, hs_deg⟩

private lemma eq_funHub_of_adj_funSymTag {t : FunWitness L M} {h : StructureCodingVertex L M}
    (hadj : (structureCodingGraph L M).Adj (.nonElem (.core (.funSymTag t))) h)
    (hdeg : @Formula.Realize Language.graph _ (structureCodingGraph L M).structure _
      (graphHasAtLeastNeighborsFormula 2) (fun _ ↦ h)) :
    h = .nonElem (.core (.funHub t)) := by
  simp only [structureCodingGraph_adj_nonElem_left, nonElemDeg_core_funSymTag,
    nonElemNeighbor_core_funSymTag, Fin.exists_cases_eq_iff] at hadj
  rcases hadj with rfl | ⟨_, rfl⟩
  · rfl
  · rw [realize_graphHasAtLeastNeighborsFormula_nonElem_iff, nonElemDeg_coreLeaf] at hdeg
    omega

private lemma eq_relHub_of_adj_relSymTag {t : RelWitness L M} {h : StructureCodingVertex L M}
    (hadj : (structureCodingGraph L M).Adj (.nonElem (.core (.relSymTag t))) h)
    (hdeg : @Formula.Realize Language.graph _ (structureCodingGraph L M).structure _
      (graphHasAtLeastNeighborsFormula 2) (fun _ ↦ h)) :
    h = .nonElem (.core (.relHub t)) := by
  simp only [structureCodingGraph_adj_nonElem_left, nonElemDeg_core_relSymTag,
    nonElemNeighbor_core_relSymTag, Fin.exists_cases_eq_iff] at hadj
  rcases hadj with rfl | ⟨_, rfl⟩
  · rfl
  · rw [realize_graphHasAtLeastNeighborsFormula_nonElem_iff, nonElemDeg_coreLeaf] at hdeg
    omega

private lemma eq_funOutConn_of_adj_funHub {t : FunWitness L M} {u : StructureCodingVertex L M}
    (hadj : (structureCodingGraph L M).Adj (.nonElem (.core (.funHub t))) u)
    (hdeg : @Formula.Realize Language.graph _ (structureCodingGraph L M).structure _
      (graphHasExactNeighborsFormula 4) (fun _ ↦ u)) :
    u = .nonElem (.core (.funOutConn t)) := by
  simp only [structureCodingGraph_adj_nonElem_left, nonElemDeg_core_funHub,
    nonElemNeighbor_core_funHub, Fin.exists_cases_eq_iff] at hadj
  rcases hadj with rfl | rfl | ⟨_, rfl⟩
  · rw [realize_graphHasExactNeighborsFormula_nonElem_iff, nonElemDeg_core_funSymTag] at hdeg
    omega
  · rfl
  · rw [realize_graphHasExactNeighborsFormula_nonElem_iff, nonElemDeg_core_funInConn] at hdeg
    omega

private lemma exists_funInConn_of_adj_funHub {t : FunWitness L M} {u : StructureCodingVertex L M}
    {k : ℕ} {x : M}
    (hadj : (structureCodingGraph L M).Adj (.nonElem (.core (.funHub t))) u)
    (hdeg : @Formula.Realize Language.graph _ (structureCodingGraph L M).structure _
      (graphHasExactNeighborsFormula (2 * k + 6)) (fun _ ↦ u))
    (hx : (structureCodingGraph L M).Adj u (.elem x)) :
    ∃ r : Fin t.1.2.1, r.1 = k ∧ x = t.1.2.2.1 r := by
  simp only [structureCodingGraph_adj_nonElem_left, nonElemDeg_core_funHub,
    nonElemNeighbor_core_funHub, Fin.exists_cases_eq_iff] at hadj
  rcases hadj with rfl | rfl | ⟨r, rfl⟩ <;>
    simp only [realize_graphHasExactNeighborsFormula_nonElem_iff, nonElemDeg_core_funSymTag,
      nonElemDeg_core_funOutConn, nonElemDeg_core_funInConn] at hdeg <;> try omega
  exact ⟨r, by omega, (adj_funInConn_elem_iff t r x).mp hx⟩

private lemma exists_relConn_of_adj_relHub {t : RelWitness L M} {u : StructureCodingVertex L M}
    {k : ℕ} {x : M}
    (hadj : (structureCodingGraph L M).Adj (.nonElem (.core (.relHub t))) u)
    (hdeg : @Formula.Realize Language.graph _ (structureCodingGraph L M).structure _
      (graphHasExactNeighborsFormula (2 * k + 6)) (fun _ ↦ u))
    (hx : (structureCodingGraph L M).Adj u (.elem x)) :
    ∃ r : Fin t.1.2.1, r.1 = k ∧ x = t.1.2.2 r := by
  simp only [structureCodingGraph_adj_nonElem_left, nonElemDeg_core_relHub,
    nonElemNeighbor_core_relHub, Fin.exists_cases_eq_iff] at hadj
  rcases hadj with rfl | rfl | ⟨r, rfl⟩ <;>
    simp only [realize_graphHasExactNeighborsFormula_nonElem_iff, nonElemDeg_core_relSymTag,
      nonElemDeg_core_relHubPad, nonElemDeg_core_relConn] at hdeg <;> try omega
  exact ⟨r, by omega, (adj_relConn_elem_iff t r x).mp hx⟩

private lemma fun_eq_of_forall_exists_fin_eq {l : ℕ} {a b : Fin l → M}
    (h : ∀ i : Fin l, ∃ r : Fin l, r.1 = i.1 ∧ a i = b r) : a = b := by
  ext i
  obtain ⟨r, hr, hai⟩ := h i
  exact hai.trans (congrArg b (Fin.ext hr))

/-- In `structureCodingGraph L M`, the function-graph formula
`graphFunFormula (funSymCode L ⟨l, f⟩) l` holds on `(.elem (a 0), ..., .elem (a (l - 1)); .elem b)`
if and only if `Structure.funMap f a = b`. -/
@[simp]
theorem realize_graphFunFormula_iff {l : ℕ} (f : L.Functions l) (a : Fin l → M) (b : M) :
    @Formula.Realize Language.graph _ (structureCodingGraph L M).structure _
      (graphFunFormula (funSymCode L ⟨l, f⟩) l)
      (Sum.elim (fun p : Fin l × Fin 1 ↦ .elem (a p.1)) (fun _ : Fin 1 ↦ .elem b)) ↔
      Structure.funMap f a = b := by
  let _ := (structureCodingGraph L M).structure
  rw [graphFunFormula_def, Formula.realize_iExs]
  simp only [Formula.realize_inf, Formula.realize_not, Formula.realize_iInf,
    realize_graphDomainVar, realize_graphHasExactNeighborsVar,
    realize_graphHasAtLeastNeighborsVar, realize_graphAdjVar, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨w, hs_dom, hs_deg, hadj_leaf, hleaf, hadj_sh, hh_deg, hadj_out, hout_deg, hadj_y, hin⟩
    have htag : ∃ t : FunWitness L M, w (Sum.inl 1) = .nonElem (.core (.funSymTag t)) ∧
        t.1.1 = funSymCode L ⟨l, f⟩ := by
      rcases eq_symTag_of_adj_leaf hs_dom hs_deg hadj_leaf hleaf (by omega) (by omega) with
        ⟨t, hs, hc⟩ | ⟨t, _, hc⟩
      · exact ⟨t, hs, by omega⟩
      · omega
    obtain ⟨t, hsv, hcode⟩ := htag
    rw [hsv] at hadj_sh
    have hh_eq := eq_funHub_of_adj_funSymTag hadj_sh hh_deg
    rw [hh_eq] at hadj_out
    rw [eq_funOutConn_of_adj_funHub hadj_out hout_deg, adj_funOutConn_elem_iff] at hadj_y
    have hargs : ∀ i : Fin l, ∃ r : Fin t.1.2.1, r.1 = i.1 ∧ a i = t.1.2.2.1 r := fun i ↦ by
      obtain ⟨hadj_in, hin_deg, hadj_x⟩ := hin i
      rw [hh_eq] at hadj_in
      exact exists_funInConn_of_adj_funHub hadj_in hin_deg hadj_x
    obtain ⟨f', hcode', hfun'⟩ := t.2
    have hsigma : (⟨t.1.2.1, f'⟩ : Σ k, L.Functions k) = ⟨l, f⟩ :=
      (funSymCode L).injective (hcode'.symm.trans hcode)
    revert hfun' hargs
    generalize t.1.2.2.1 = args'
    intro hargs hfun'
    cases hsigma
    rw [fun_eq_of_forall_exists_fin_eq hargs, hfun', hadj_y]
  · intro hfb
    let t : FunWitness L M := ⟨⟨funSymCode L ⟨l, f⟩, l, (a, b)⟩, ⟨f, rfl, hfb⟩⟩
    let j₀ : Fin (coreLeafCount (.funSymTag t)) := ⟨0, by rw [coreLeafCount_funSymTag]; omega⟩
    let w : Fin 4 ⊕ Fin l → StructureCodingVertex L M :=
      Sum.elim
        ![.nonElem (.core (.funHub t)),
          .nonElem (.core (.funSymTag t)),
          .nonElem (.coreLeaf (.funSymTag t) j₀),
          .nonElem (.core (.funOutConn t))]
        (fun i : Fin l ↦ .nonElem (.core (.funInConn t i)))
    exact ⟨w, by
      simp [w, t, realize_graphDomainFormula_iff, structureCodingGraph_adj_nonElem_left,
        Fin.exists_cases_eq_iff]⟩

/-- In `structureCodingGraph L M`, the relation formula `graphRelFormula (relSymCode L ⟨l, R⟩) l`
holds on `(.elem (a 0), ..., .elem (a (l - 1)))` if and only if `Structure.RelMap R a`. -/
@[simp]
theorem realize_graphRelFormula_iff {l : ℕ} (R : L.Relations l) (a : Fin l → M) :
    @Formula.Realize Language.graph _ (structureCodingGraph L M).structure _
      (graphRelFormula (relSymCode L ⟨l, R⟩) l)
      (fun p : Fin l × Fin 1 ↦ .elem (a p.1)) ↔
      Structure.RelMap R a := by
  let _ := (structureCodingGraph L M).structure
  rw [graphRelFormula_def, Formula.realize_iExs]
  simp only [Formula.realize_inf, Formula.realize_not, Formula.realize_iInf,
    realize_graphDomainVar, realize_graphHasExactNeighborsVar,
    realize_graphHasAtLeastNeighborsVar, realize_graphAdjVar, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨w, hs_dom, hs_deg, hadj_leaf, hleaf, hadj_sh, hh_deg, hin⟩
    have htag : ∃ t : RelWitness L M, w (Sum.inl 1) = .nonElem (.core (.relSymTag t)) ∧
        t.1.1 = relSymCode L ⟨l, R⟩ := by
      rcases eq_symTag_of_adj_leaf hs_dom hs_deg hadj_leaf hleaf (by omega) (by omega) with
        ⟨t, _, hc⟩ | ⟨t, hs, hc⟩
      · omega
      · exact ⟨t, hs, by omega⟩
    obtain ⟨t, hsv, hcode⟩ := htag
    rw [hsv] at hadj_sh
    have hh_eq := eq_relHub_of_adj_relSymTag hadj_sh hh_deg
    have hargs : ∀ i : Fin l, ∃ r : Fin t.1.2.1, r.1 = i.1 ∧ a i = t.1.2.2 r := fun i ↦ by
      obtain ⟨hadj_in, hin_deg, hadj_x⟩ := hin i
      rw [hh_eq] at hadj_in
      exact exists_relConn_of_adj_relHub hadj_in hin_deg hadj_x
    obtain ⟨R', hcode', hrel'⟩ := t.2
    have hsigma : (⟨t.1.2.1, R'⟩ : Σ k, L.Relations k) = ⟨l, R⟩ :=
      (relSymCode L).injective (hcode'.symm.trans hcode)
    revert hrel' hargs
    generalize t.1.2.2 = args'
    intro hargs hrel'
    cases hsigma
    exact fun_eq_of_forall_exists_fin_eq hargs ▸ hrel'
  · intro hR
    let t : RelWitness L M := ⟨⟨relSymCode L ⟨l, R⟩, l, a⟩, ⟨R, rfl, hR⟩⟩
    let j₀ : Fin (coreLeafCount (.relSymTag t)) := ⟨0, by rw [coreLeafCount_relSymTag]; omega⟩
    let w : Fin 3 ⊕ Fin l → StructureCodingVertex L M :=
      Sum.elim
        ![.nonElem (.core (.relHub t)),
          .nonElem (.core (.relSymTag t)),
          .nonElem (.coreLeaf (.relSymTag t) j₀)]
        (fun i : Fin l ↦ .nonElem (.core (.relConn t i)))
    exact ⟨w, by
      simp [w, t, realize_graphDomainFormula_iff, structureCodingGraph_adj_nonElem_left,
        Fin.exists_cases_eq_iff]⟩

/-- Positive and negative witnesses for `graphFunFormula` on any nontrivial `L`-structure `M`:
for every `l`-ary function symbol `f : L.Functions l` and input tuple `a : Fin l → M`, there exist
distinct elements `b₁ ≠ b₂` in `M` such that `graphFunFormula (funSymCode L ⟨l, f⟩) l` holds on
`(a; b₁)` and fails on `(a; b₂)` in `structureCodingGraph L M`. -/
theorem exists_graphFunFormula_pos_and_neg_of_nontrivial [Nontrivial M] {l : ℕ}
    (f : L.Functions l) (a : Fin l → M) :
    ∃ b₁ b₂ : M, b₁ ≠ b₂ ∧
      @Formula.Realize Language.graph _ (structureCodingGraph L M).structure _
        (graphFunFormula (funSymCode L ⟨l, f⟩) l)
        (Sum.elim (fun p : Fin l × Fin 1 ↦ .elem (a p.1)) (fun _ : Fin 1 ↦ .elem b₁)) ∧
      ¬ @Formula.Realize Language.graph _ (structureCodingGraph L M).structure _
        (graphFunFormula (funSymCode L ⟨l, f⟩) l)
        (Sum.elim (fun p : Fin l × Fin 1 ↦ .elem (a p.1)) (fun _ : Fin 1 ↦ .elem b₂)) := by
  obtain ⟨b₂, hb⟩ := exists_ne (Structure.funMap f a)
  refine ⟨Structure.funMap f a, b₂, hb.symm, ?_, ?_⟩
  · rw [realize_graphFunFormula_iff]
  · rw [realize_graphFunFormula_iff]
    exact hb.symm

end FirstOrder.Language

end AtomicRecoveryProofs

section ConcreteRecoveryWitness

open FirstOrder

namespace FirstOrder.Language

/-- Concrete positive and negative witnesses for `graphRelFormula` on the nontrivial carrier
`Fin 2`: over the finite language `Language.graph` equipped with
`(⊤ : SimpleGraph (Fin 2)).structure`, the pair `![0, 1]` realizes
`graphRelFormula (relSymCode Language.graph ⟨2, Language.adj⟩) 2` in
`structureCodingGraph Language.graph (Fin 2)` whereas `![0, 0]` does not. -/
theorem exists_graphRelFormula_pos_and_neg_fin_two :
    ∃ (L : Language.{0, 0}) (_ : L.Structure (Fin 2))
      (_ : Finite (Σ l, L.Functions l)) (_ : Finite (Σ l, L.Relations l))
      (R : L.Relations 2) (a₁ a₂ : Fin 2 → Fin 2),
      @Formula.Realize Language.graph _ (structureCodingGraph L (Fin 2)).structure _
        (graphRelFormula (relSymCode L ⟨2, R⟩) 2)
        (fun p : Fin 2 × Fin 1 ↦ .elem (a₁ p.1)) ∧
      ¬ @Formula.Realize Language.graph _ (structureCodingGraph L (Fin 2)).structure _
          (graphRelFormula (relSymCode L ⟨2, R⟩) 2)
          (fun p : Fin 2 × Fin 1 ↦ .elem (a₂ p.1)) := by
  let _ : Language.graph.Structure (Fin 2) := (⊤ : SimpleGraph (Fin 2)).structure
  have hF : Finite (Σ l, Language.graph.Functions l) :=
    @Finite.of_subsingleton _ ⟨fun ⟨_, f⟩ _ ↦ isEmptyElim f⟩
  have hR : Finite (Σ l, Language.graph.Relations l) :=
    @Finite.of_subsingleton _ ⟨by rintro ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩; rfl⟩
  refine ⟨Language.graph, inferInstance, hF, hR, Language.adj, ![0, 1], ![0, 0], ?_, ?_⟩
  · rw [realize_graphRelFormula_iff]
    exact (SimpleGraph.top_adj 0 1).mpr (by decide)
  · rw [realize_graphRelFormula_iff]
    exact fun h : (⊤ : SimpleGraph (Fin 2)).Adj 0 0 ↦ (SimpleGraph.top_adj 0 0).mp h rfl

end FirstOrder.Language

end ConcreteRecoveryWitness
