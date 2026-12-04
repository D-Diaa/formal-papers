module

public import PaperLib.ModelTheory.FiniteModelTheory.GraphDatabase
public import PaperLib.Combinatorics.StructuralDecomposition.FineTreeDecomp

/-!
# Conjunctive Two-Way Regular Path Queries, Homomorphisms, Expansions, and Semantic Width

This module formalizes conjunctive two-way regular path queries (`C2RPQ`), finite and infinitary
unions (`UC2RPQ`, `InfUC2RPQ`), effective finite-automaton-backed representations
(`EffectiveC2RPQ`, `EffectiveUC2RPQ`), query homomorphisms, subqueries, word expansions, and
syntactic and semantic treewidth and pathwidth over `ModelTheory.GraphDatabase`:

1. **Syntax, variables, fragments, and semantics (`PaperLib.ModelTheory.C2RPQ`)**: `n`-ary queries
   over a variable universe `Var : Type u` and label alphabet `A : Type v`, finite variable support
   `C2RPQ.vars`, fragments (`IsOneWay`, `IsConjunctiveQuery`, `IsOneWayCQ`, `AllAtomsIn`),
   valuation semantics `C2RPQ.Satisfies`, evaluation `C2RPQ.eval`, heterogeneous containment
   `C2RPQ.Contained`, and semantic equivalence `C2RPQ.SemEquiv`.
2. **Underlying multigraph and syntactic width (`C2RPQ.toMultigraph`)**: edge-indexed multigraph
   over the finite subtype `{x : Var // x ∈ γ.vars}`, treewidth `C2RPQ.HasTreewidthLe` and
   `C2RPQ.treewidth`, pathwidth `C2RPQ.HasPathwidthLe` and `C2RPQ.pathwidth`, pathwidth-to-treewidth
   domination, and isomorphism invariance under injective variable renamings.
3. **Homomorphisms, subqueries, and expansions (`C2RPQ.Hom`, `C2RPQ.IsSubquery`,
   `C2RPQ.IsExpansion`)**: query homomorphisms and strong-onto homomorphisms, containment
   reversal (`C2RPQ.HomTo.contained`), subquery containment (`C2RPQ.IsSubquery.contained`), and
   singleton two-way atom path expansions (`C2RPQ.WordChain`, `C2RPQ.IsExpansion`,
   `C2RPQ.expansions`) with expansion soundness.
4. **Finite and infinitary unions and semantic width (`UC2RPQ`, `InfUC2RPQ`)**: finite disjunctions
   `UC2RPQ` and arbitrary set disjunctions `InfUC2RPQ`, semantic treewidth
   `UC2RPQ.HasSemanticTreewidthLe` and `UC2RPQ.HasOneWaySemanticTreewidthLe`, and semantic
   pathwidth `UC2RPQ.HasSemanticPathwidthLe` and `UC2RPQ.HasOneWaySemanticPathwidthLe` over
   `Var ⊕ ℕ`.
5. **Effective NFA-backed queries (`EffectiveC2RPQ`, `EffectiveUC2RPQ`)**: queries whose regular
   path constraints are represented concretely by `FinNFA (TwoWayLetter A)`, with semantic
   denotation `toC2RPQ` / `toUC2RPQ`, description size measures, and one-way preservation.

## Main declarations

* `PaperLib.ModelTheory.C2RPQ`, `PaperLib.ModelTheory.C2RPQ.numAtoms`,
  `PaperLib.ModelTheory.C2RPQ.vars`, `PaperLib.ModelTheory.C2RPQ.IsOneWay`,
  `PaperLib.ModelTheory.C2RPQ.IsConjunctiveQuery`, `PaperLib.ModelTheory.C2RPQ.IsOneWayCQ`,
  `PaperLib.ModelTheory.C2RPQ.AllAtomsIn`, `PaperLib.ModelTheory.C2RPQ.Satisfies`,
  `PaperLib.ModelTheory.C2RPQ.eval`, `PaperLib.ModelTheory.C2RPQ.Contained`,
  `PaperLib.ModelTheory.C2RPQ.SemEquiv`: core C2RPQ syntax, fragments, and semantics.
* `PaperLib.ModelTheory.C2RPQ.toMultigraph`, `PaperLib.ModelTheory.C2RPQ.HasTreewidthLe`,
  `PaperLib.ModelTheory.C2RPQ.treewidth`, `PaperLib.ModelTheory.C2RPQ.HasPathwidthLe`,
  `PaperLib.ModelTheory.C2RPQ.pathwidth`,
  `PaperLib.ModelTheory.C2RPQ.HasPathwidthLe.hasTreewidthLe`: underlying multigraph and syntactic
  width.
* `PaperLib.ModelTheory.C2RPQ.Hom`, `PaperLib.ModelTheory.C2RPQ.Hom.IsStrongOnto`,
  `PaperLib.ModelTheory.C2RPQ.HomTo`, `PaperLib.ModelTheory.C2RPQ.SurjTo`,
  `PaperLib.ModelTheory.C2RPQ.HomTo.contained`, `PaperLib.ModelTheory.C2RPQ.IsSubquery`,
  `PaperLib.ModelTheory.C2RPQ.IsSubquery.contained`, `PaperLib.ModelTheory.C2RPQ.WordChain`,
  `PaperLib.ModelTheory.C2RPQ.IsExpansion`, `PaperLib.ModelTheory.C2RPQ.expansions`,
  `PaperLib.ModelTheory.C2RPQ.IsExpansion.satisfies`: homomorphisms, subqueries, and expansions.
* `PaperLib.ModelTheory.UC2RPQ`, `PaperLib.ModelTheory.UC2RPQ.Contained`,
  `PaperLib.ModelTheory.UC2RPQ.SemEquiv`, `PaperLib.ModelTheory.UC2RPQ.HasSemanticTreewidthLe`,
  `PaperLib.ModelTheory.UC2RPQ.HasOneWaySemanticTreewidthLe`,
  `PaperLib.ModelTheory.UC2RPQ.HasSemanticPathwidthLe`,
  `PaperLib.ModelTheory.UC2RPQ.HasOneWaySemanticPathwidthLe`, `PaperLib.ModelTheory.InfUC2RPQ`:
  unions, infinitary unions, and semantic width classes.
* `PaperLib.ModelTheory.EffectiveC2RPQ`, `PaperLib.ModelTheory.EffectiveUC2RPQ`: finite-NFA-backed
  effective queries.
-/

open ModelTheory

namespace PaperLib.ModelTheory

universe u u₁ u₂ u₃ v w

/-- An `n`-ary conjunctive two-way regular path query (`C2RPQ`) over variable type `Var : Type u`
and label alphabet `A : Type v`, consisting of an `n`-tuple of output variables `outVars` and a
finite list of two-way regular path atoms `(x, L, y)`. -/
@[ext]
public structure C2RPQ (Var : Type u) (A : Type v) (n : ℕ) : Type (max u v) where
  /-- Distinguished `n`-tuple of output (answer) variables. -/
  outVars : Fin n → Var
  /-- Conjunction of two-way regular path atoms `(x, L, y)`. -/
  atoms : List (Var × Language (TwoWayLetter A) × Var)

namespace C2RPQ

section SyntaxAndSemantics

variable {Var : Type u} {Var₁ : Type u₁} {Var₂ : Type u₂} {A : Type v} {V : Type w} {n : ℕ}

/-- Number of regular path atoms in `γ`. -/
public def numAtoms (γ : C2RPQ Var A n) : ℕ :=
  γ.atoms.length

/-- Set of variables occurring in `γ` either as an output variable or as an endpoint of an atom. -/
@[expose]
public def vars (γ : C2RPQ Var A n) : Set Var :=
  Set.range γ.outVars ∪ ⋃ atom ∈ γ.atoms, ({atom.1, atom.2.2} : Set Var)

/-- Characterization of variable membership in `C2RPQ.vars`. -/
@[grind =]
public theorem mem_vars_iff (γ : C2RPQ Var A n) (x : Var) :
    x ∈ γ.vars ↔
      (∃ i : Fin n, γ.outVars i = x) ∨ ∃ atom ∈ γ.atoms, x = atom.1 ∨ x = atom.2.2 := by
  simp [vars]

/-- Every output variable of `γ` belongs to `γ.vars`. -/
public theorem outVars_mem_vars (γ : C2RPQ Var A n) (i : Fin n) :
    γ.outVars i ∈ γ.vars :=
  (mem_vars_iff γ (γ.outVars i)).mpr (Or.inl ⟨i, rfl⟩)

/-- The source variable of every atom of `γ` belongs to `γ.vars`. -/
public theorem fst_mem_vars (γ : C2RPQ Var A n) {atom : Var × Language (TwoWayLetter A) × Var}
    (h : atom ∈ γ.atoms) : atom.1 ∈ γ.vars :=
  (mem_vars_iff γ atom.1).mpr (Or.inr ⟨atom, h, Or.inl rfl⟩)

/-- The target variable of every atom of `γ` belongs to `γ.vars`. -/
public theorem snd_mem_vars (γ : C2RPQ Var A n) {atom : Var × Language (TwoWayLetter A) × Var}
    (h : atom ∈ γ.atoms) : atom.2.2 ∈ γ.vars :=
  (mem_vars_iff γ atom.2.2).mpr (Or.inr ⟨atom, h, Or.inr rfl⟩)

/-- Every `C2RPQ` mentions only finitely many variables. -/
public theorem finite_vars (γ : C2RPQ Var A n) : γ.vars.Finite := by
  rw [vars]
  refine (Set.finite_range γ.outVars).union ?_
  refine (List.finite_toSet γ.atoms).biUnion fun atom _ ↦ ?_
  exact (Set.finite_singleton atom.2.2).insert atom.1

/-- Finiteness of the subtype of variables appearing in `γ`. -/
public instance instFiniteVarsSubtype (γ : C2RPQ Var A n) : Finite {x : Var // x ∈ γ.vars} :=
  γ.finite_vars.to_subtype

/-- Predicate asserting that `γ` is a one-way conjunctive regular path query (`CRPQ`), i.e., every
atom language is one-way (`Language.IsOneWay`). -/
public def IsOneWay (γ : C2RPQ Var A n) : Prop :=
  ∀ atom ∈ γ.atoms, atom.2.1.IsOneWay

/-- Characterization of `C2RPQ.IsOneWay`. -/
@[grind =]
public theorem isOneWay_iff (γ : C2RPQ Var A n) :
    γ.IsOneWay ↔ ∀ atom ∈ γ.atoms, atom.2.1.IsOneWay := by rfl

/-- Predicate asserting that `γ` is a two-way conjunctive query (`C2Q`), i.e., every atom language
is a singleton two-way letter `{[c]}`. -/
public def IsConjunctiveQuery (γ : C2RPQ Var A n) : Prop :=
  ∀ atom ∈ γ.atoms, ∃ c : TwoWayLetter A, atom.2.1 = {[c]}

/-- Characterization of `C2RPQ.IsConjunctiveQuery`. -/
@[grind =]
public theorem isConjunctiveQuery_iff (γ : C2RPQ Var A n) :
    γ.IsConjunctiveQuery ↔ ∀ atom ∈ γ.atoms, ∃ c : TwoWayLetter A, atom.2.1 = {[c]} := by rfl

/-- Predicate asserting that `γ` is a classical one-way conjunctive query (`CQ`). -/
public def IsOneWayCQ (γ : C2RPQ Var A n) : Prop :=
  γ.IsConjunctiveQuery ∧ γ.IsOneWay

/-- Characterization of `C2RPQ.IsOneWayCQ`. -/
@[grind =]
public theorem isOneWayCQ_iff (γ : C2RPQ Var A n) :
    γ.IsOneWayCQ ↔ γ.IsConjunctiveQuery ∧ γ.IsOneWay := by rfl

/-- Characterization of `IsOneWayCQ` by forward single-letter atoms `{[TwoWayLetter.fwd a]}`. -/
public theorem isOneWayCQ_iff_forall_fwd (γ : C2RPQ Var A n) :
    γ.IsOneWayCQ ↔ ∀ atom ∈ γ.atoms, ∃ a : A, atom.2.1 = {[TwoWayLetter.fwd a]} := by
  constructor
  · rintro ⟨hcq, h1w⟩ atom hatom
    obtain ⟨c, hc⟩ := hcq atom hatom
    have h1 := h1w atom hatom
    rw [hc, Language.isOneWay_iff] at h1
    obtain ⟨a, ha⟩ := h1 [c] rfl c List.mem_cons_self
    exact ⟨a, by rw [hc, ha]⟩
  · intro hall
    refine ⟨fun atom hatom ↦ ?_, fun atom hatom ↦ ?_⟩
    · obtain ⟨a, ha⟩ := hall atom hatom
      exact ⟨.fwd a, ha⟩
    · obtain ⟨a, ha⟩ := hall atom hatom
      rw [ha]
      exact Language.isOneWay_singleton_fwd a

/-- Predicate asserting that every atom language of `γ` belongs to a language class `ℒ`. -/
public def AllAtomsIn (γ : C2RPQ Var A n) (ℒ : Set (Language (TwoWayLetter A))) : Prop :=
  ∀ atom ∈ γ.atoms, atom.2.1 ∈ ℒ

/-- Characterization of `C2RPQ.AllAtomsIn`. -/
@[grind =]
public theorem allAtomsIn_iff (γ : C2RPQ Var A n) (ℒ : Set (Language (TwoWayLetter A))) :
    γ.AllAtomsIn ℒ ↔ ∀ atom ∈ γ.atoms, atom.2.1 ∈ ℒ := by rfl

/-- Monotonicity of `AllAtomsIn` in the language class `ℒ`. -/
public theorem AllAtomsIn.mono {γ : C2RPQ Var A n} {ℒ₁ ℒ₂ : Set (Language (TwoWayLetter A))}
    (hsub : ℒ₁ ⊆ ℒ₂) (h : γ.AllAtomsIn ℒ₁) : γ.AllAtomsIn ℒ₂ :=
  fun atom hatom ↦ hsub (h atom hatom)

/-- Semantics of `γ` on a graph database `G : GraphDatabase V A` at answer tuple `u : Fin n → V`:
there exists a variable assignment `μ : Var → V` matching `u` on `γ.outVars` and satisfying
`G.twoWay.PathInLang atom.2.1 (μ atom.1) (μ atom.2.2)` for every atom of `γ`. -/
public def Satisfies (γ : C2RPQ Var A n) (G : GraphDatabase V A) (u : Fin n → V) : Prop :=
  ∃ μ : Var → V, (∀ i : Fin n, μ (γ.outVars i) = u i) ∧
    ∀ atom ∈ γ.atoms, G.twoWay.PathInLang atom.2.1 (μ atom.1) (μ atom.2.2)

/-- Characterization of `C2RPQ.Satisfies`. -/
@[grind =]
public theorem satisfies_iff (γ : C2RPQ Var A n) (G : GraphDatabase V A) (u : Fin n → V) :
    γ.Satisfies G u ↔
      ∃ μ : Var → V, (∀ i : Fin n, μ (γ.outVars i) = u i) ∧
        ∀ atom ∈ γ.atoms, G.twoWay.PathInLang atom.2.1 (μ atom.1) (μ atom.2.2) := by rfl

/-- Evaluation relation `{u | γ.Satisfies G u}` of `γ` on `G`. -/
public def eval (γ : C2RPQ Var A n) (G : GraphDatabase V A) : Set (Fin n → V) :=
  {u | γ.Satisfies G u}

/-- Membership characterization for `C2RPQ.eval`. -/
@[simp, grind =]
public theorem mem_eval_iff (γ : C2RPQ Var A n) (G : GraphDatabase V A) (u : Fin n → V) :
    u ∈ γ.eval G ↔ γ.Satisfies G u := by rfl

/-- Query containment `γ₁.Contained γ₂` across arbitrary nonempty databases `G : GraphDatabase V A`
for `V : Type w`, allowing heterogeneous variable types `Var₁` and `Var₂`. -/
public def Contained.{u₁', u₂', v', w'} {Var₁ : Type u₁'} {Var₂ : Type u₂'} {A : Type v'} {n : ℕ}
    (γ₁ : C2RPQ Var₁ A n) (γ₂ : C2RPQ Var₂ A n) : Prop :=
  ∀ (V : Type w') [Nonempty V] (G : GraphDatabase V A) (u : Fin n → V),
    γ₁.Satisfies G u → γ₂.Satisfies G u

/-- Characterization of `C2RPQ.Contained`. -/
public theorem contained_iff (γ₁ : C2RPQ Var₁ A n) (γ₂ : C2RPQ Var₂ A n) :
    Contained.{u₁, u₂, v, w} γ₁ γ₂ ↔
      ∀ (V : Type w) [Nonempty V] (G : GraphDatabase V A) (u : Fin n → V),
        γ₁.Satisfies G u → γ₂.Satisfies G u := by rfl

/-- Reflexivity of `C2RPQ.Contained`. -/
public theorem Contained.refl (γ : C2RPQ Var A n) : Contained.{u, u, v, w} γ γ :=
  fun _ _ _ _ h ↦ h

/-- Transitivity of `C2RPQ.Contained`. -/
public theorem Contained.trans {Var₃ : Type u₃} {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n}
    {γ₃ : C2RPQ Var₃ A n} (h₁₂ : Contained.{u₁, u₂, v, w} γ₁ γ₂)
    (h₂₃ : Contained.{u₂, u₃, v, w} γ₂ γ₃) : Contained.{u₁, u₃, v, w} γ₁ γ₃ :=
  fun V _ G u h₁ ↦ h₂₃ V G u (h₁₂ V G u h₁)

/-- Semantic equivalence `γ₁.SemEquiv γ₂` (mutual containment across all nonempty databases). -/
public def SemEquiv.{u₁', u₂', v', w'} {Var₁ : Type u₁'} {Var₂ : Type u₂'} {A : Type v'} {n : ℕ}
    (γ₁ : C2RPQ Var₁ A n) (γ₂ : C2RPQ Var₂ A n) : Prop :=
  Contained.{u₁', u₂', v', w'} γ₁ γ₂ ∧ Contained.{u₂', u₁', v', w'} γ₂ γ₁

/-- Characterization of `C2RPQ.SemEquiv`. -/
public theorem semEquiv_iff (γ₁ : C2RPQ Var₁ A n) (γ₂ : C2RPQ Var₂ A n) :
    SemEquiv.{u₁, u₂, v, w} γ₁ γ₂ ↔
      Contained.{u₁, u₂, v, w} γ₁ γ₂ ∧ Contained.{u₂, u₁, v, w} γ₂ γ₁ := by rfl

/-- Reflexivity of `C2RPQ.SemEquiv`. -/
public theorem SemEquiv.refl (γ : C2RPQ Var A n) : SemEquiv.{u, u, v, w} γ γ :=
  ⟨Contained.refl γ, Contained.refl γ⟩

/-- Symmetry of `C2RPQ.SemEquiv`. -/
public theorem SemEquiv.symm {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n}
    (h : SemEquiv.{u₁, u₂, v, w} γ₁ γ₂) : SemEquiv.{u₂, u₁, v, w} γ₂ γ₁ :=
  ⟨h.2, h.1⟩

/-- Transitivity of `C2RPQ.SemEquiv`. -/
public theorem SemEquiv.trans {Var₃ : Type u₃} {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n}
    {γ₃ : C2RPQ Var₃ A n} (h₁₂ : SemEquiv.{u₁, u₂, v, w} γ₁ γ₂)
    (h₂₃ : SemEquiv.{u₂, u₃, v, w} γ₂ γ₃) : SemEquiv.{u₁, u₃, v, w} γ₁ γ₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- Renames variables of `γ : C2RPQ Var₁ A n` along `f : Var₁ → Var₂`. -/
@[expose]
public def mapVars (f : Var₁ → Var₂) (γ : C2RPQ Var₁ A n) : C2RPQ Var₂ A n where
  outVars := f ∘ γ.outVars
  atoms := γ.atoms.map fun atom ↦ (f atom.1, atom.2.1, f atom.2.2)

/-- Output variables of `γ.mapVars f`. -/
@[simp]
public theorem mapVars_outVars (f : Var₁ → Var₂) (γ : C2RPQ Var₁ A n) (i : Fin n) :
    (γ.mapVars f).outVars i = f (γ.outVars i) := by rfl

/-- Atom list of `γ.mapVars f`. -/
@[simp]
public theorem mapVars_atoms (f : Var₁ → Var₂) (γ : C2RPQ Var₁ A n) :
    (γ.mapVars f).atoms = γ.atoms.map fun atom ↦ (f atom.1, atom.2.1, f atom.2.2) := by rfl

/-- Variables of `γ.mapVars f` are the image `f '' γ.vars`. -/
public theorem mapVars_vars (f : Var₁ → Var₂) (γ : C2RPQ Var₁ A n) :
    (γ.mapVars f).vars = f '' γ.vars := by
  ext y
  simp only [mem_vars_iff, mapVars_outVars, mapVars_atoms, List.mem_map, Set.mem_image]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨_, ⟨atom, hatom, rfl⟩, rfl | rfl⟩)
    · exact ⟨γ.outVars i, Or.inl ⟨i, rfl⟩, rfl⟩
    · exact ⟨atom.1, Or.inr ⟨atom, hatom, Or.inl rfl⟩, rfl⟩
    · exact ⟨atom.2.2, Or.inr ⟨atom, hatom, Or.inr rfl⟩, rfl⟩
  · rintro ⟨x, (⟨i, rfl⟩ | ⟨atom, hatom, rfl | rfl⟩), rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨_, ⟨atom, hatom, rfl⟩, Or.inl rfl⟩
    · exact Or.inr ⟨_, ⟨atom, hatom, rfl⟩, Or.inr rfl⟩

/-- Lifting `γ : C2RPQ Var A n` along `Sum.inl : Var → Var ⊕ ℕ` preserves satisfaction on any
nonempty database. -/
public theorem mapVars_inl_satisfies_iff [Nonempty V] (γ : C2RPQ Var A n) (G : GraphDatabase V A)
    (u : Fin n → V) :
    (γ.mapVars (Sum.inl : Var → Var ⊕ ℕ)).Satisfies G u ↔ γ.Satisfies G u := by
  simp only [satisfies_iff, mapVars_outVars, mapVars_atoms, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨μ, hout, hatoms⟩
    exact ⟨fun x ↦ μ (.inl x), hout, hatoms⟩
  · rintro ⟨μ, hout, hatoms⟩
    exact ⟨Sum.elim μ (fun _ ↦ Classical.arbitrary V), hout, hatoms⟩

/-- Lifting `γ : C2RPQ Var A n` along `Sum.inl : Var → Var ⊕ ℕ` yields a semantically equivalent
query. -/
public theorem mapVars_inl_semEquiv (γ : C2RPQ Var A n) :
    SemEquiv.{u, u, v, w} γ (γ.mapVars (Sum.inl : Var → Var ⊕ ℕ)) :=
  ⟨fun _ _ G u h ↦ (mapVars_inl_satisfies_iff γ G u).mpr h,
   fun _ _ G u h ↦ (mapVars_inl_satisfies_iff γ G u).mp h⟩

end SyntaxAndSemantics

section WidthParameters

variable {Var : Type u} {Var₁ : Type u₁} {Var₂ : Type u₂} {A : Type v} {n : ℕ}

/-- Underlying undirected multigraph of `γ`, with vertex set `{x : Var // x ∈ γ.vars}` and edge
index set `Fin γ.atoms.length` linking the endpoints of each atom. -/
@[expose]
public def toMultigraph (γ : C2RPQ Var A n) :
    Combinatorics.Multigraph {x : Var // x ∈ γ.vars} (Fin γ.atoms.length) where
  ends i :=
    s(⟨(γ.atoms[i]).1, γ.fst_mem_vars (List.getElem_mem i.isLt)⟩,
      ⟨(γ.atoms[i]).2.2, γ.snd_mem_vars (List.getElem_mem i.isLt)⟩)

/-- Endpoints of edge `i` in `γ.toMultigraph`. -/
@[simp]
public theorem toMultigraph_ends (γ : C2RPQ Var A n) (i : Fin γ.atoms.length) :
    γ.toMultigraph.ends i =
      s(⟨(γ.atoms[i]).1, γ.fst_mem_vars (List.getElem_mem i.isLt)⟩,
        ⟨(γ.atoms[i]).2.2, γ.snd_mem_vars (List.getElem_mem i.isLt)⟩) := by rfl

/-- `γ` has syntactic treewidth at most `k` if `γ.toMultigraph` does. -/
public def HasTreewidthLe (γ : C2RPQ Var A n) (k : ℕ) : Prop := γ.toMultigraph.HasTreewidthLe k

/-- Characterization of `C2RPQ.HasTreewidthLe`. -/
@[grind =]
public theorem hasTreewidthLe_iff (γ : C2RPQ Var A n) (k : ℕ) :
    γ.HasTreewidthLe k ↔ γ.toMultigraph.HasTreewidthLe k := by rfl

/-- Monotonicity of `C2RPQ.HasTreewidthLe`. -/
public theorem HasTreewidthLe.mono {γ : C2RPQ Var A n} {k m : ℕ} (h : γ.HasTreewidthLe k)
    (hkm : k ≤ m) : γ.HasTreewidthLe m := Combinatorics.Multigraph.HasTreewidthLe.mono h hkm

/-- Syntactic treewidth of `γ`. -/
public noncomputable def treewidth (γ : C2RPQ Var A n) : ℕ := γ.toMultigraph.treewidth

/-- Characterization of `γ.treewidth ≤ k`. -/
@[simp, grind =]
public theorem treewidth_le_iff {γ : C2RPQ Var A n} {k : ℕ} :
    γ.treewidth ≤ k ↔ γ.HasTreewidthLe k :=
  Combinatorics.Multigraph.treewidth_le_iff

/-- `γ` has syntactic pathwidth at most `k` if `γ.toMultigraph` does. -/
public def HasPathwidthLe (γ : C2RPQ Var A n) (k : ℕ) : Prop := γ.toMultigraph.HasPathwidthLe k

/-- Characterization of `C2RPQ.HasPathwidthLe`. -/
@[grind =]
public theorem hasPathwidthLe_iff (γ : C2RPQ Var A n) (k : ℕ) :
    γ.HasPathwidthLe k ↔ γ.toMultigraph.HasPathwidthLe k := by rfl

/-- Monotonicity of `C2RPQ.HasPathwidthLe`. -/
public theorem HasPathwidthLe.mono {γ : C2RPQ Var A n} {k m : ℕ} (h : γ.HasPathwidthLe k)
    (hkm : k ≤ m) : γ.HasPathwidthLe m := Combinatorics.Multigraph.HasPathwidthLe.mono h hkm

/-- Every `C2RPQ` of syntactic pathwidth at most `k` has syntactic treewidth at most `k`. -/
public theorem HasPathwidthLe.hasTreewidthLe {γ : C2RPQ Var A n} {k : ℕ}
    (h : γ.HasPathwidthLe k) :
    γ.HasTreewidthLe k := Combinatorics.Multigraph.HasPathwidthLe.hasTreewidthLe h

/-- Syntactic pathwidth of `γ`. -/
public noncomputable def pathwidth (γ : C2RPQ Var A n) : ℕ := γ.toMultigraph.pathwidth

/-- Characterization of `γ.pathwidth ≤ k`. -/
@[simp, grind =]
public theorem pathwidth_le_iff {γ : C2RPQ Var A n} {k : ℕ} :
    γ.pathwidth ≤ k ↔ γ.HasPathwidthLe k :=
  Combinatorics.Multigraph.pathwidth_le_iff

/-- Syntactic treewidth is bounded above by syntactic pathwidth. -/
public theorem treewidth_le_pathwidth (γ : C2RPQ Var A n) : γ.treewidth ≤ γ.pathwidth :=
  Combinatorics.Multigraph.treewidth_le_pathwidth γ.toMultigraph

/-- An injective variable renaming `f : Var₁ → Var₂` induces a multigraph isomorphism
`γ.toMultigraph ≃ (γ.mapVars f).toMultigraph`. -/
public noncomputable def toMultigraphIsoOfInjective {f : Var₁ → Var₂} (hf : Function.Injective f)
    (γ : C2RPQ Var₁ A n) :
    γ.toMultigraph.Iso (γ.mapVars f).toMultigraph where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨f x.1, (mapVars_vars f γ).symm ▸ ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦
        ⟨Classical.choose ((mapVars_vars f γ ▸ y.2 : y.1 ∈ f '' γ.vars)),
         (Classical.choose_spec ((mapVars_vars f γ ▸ y.2 : y.1 ∈ f '' γ.vars))).1⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        exact hf (Classical.choose_spec
          (show f x.1 ∈ f '' γ.vars from ⟨x.1, x.2, rfl⟩)).2
      right_inv := fun y ↦ by
        apply Subtype.ext
        exact (Classical.choose_spec ((mapVars_vars f γ ▸ y.2 : y.1 ∈ f '' γ.vars))).2 }
  edgeEquiv := finCongr (List.length_map _).symm
  map_ends i := by
    simp only [toMultigraph_ends, mapVars_atoms, Equiv.coe_fn_mk, Sym2.map_mk]
    congr 1 <;> apply Subtype.ext <;> simp only [Fin.getElem_fin, List.getElem_map] <;> rfl

/-- Underlying variable action of `(toMultigraphIsoOfInjective hf γ).vertexEquiv`. -/
@[simp, grind =]
public theorem toMultigraphIsoOfInjective_vertexEquiv_apply {f : Var₁ → Var₂}
    (hf : Function.Injective f) (γ : C2RPQ Var₁ A n) (x : {x : Var₁ // x ∈ γ.vars}) :
    ((toMultigraphIsoOfInjective hf γ).vertexEquiv x).1 = f x.1 := by rfl

/-- Underlying edge index of `(toMultigraphIsoOfInjective hf γ).edgeEquiv`. -/
@[simp, grind =]
public theorem toMultigraphIsoOfInjective_edgeEquiv_apply {f : Var₁ → Var₂}
    (hf : Function.Injective f) (γ : C2RPQ Var₁ A n) (e : Fin γ.atoms.length) :
    ((toMultigraphIsoOfInjective hf γ).edgeEquiv e).1 = e.1 := by rfl

/-- Injective variable renaming preserves `HasTreewidthLe k`. -/
public theorem mapVars_hasTreewidthLe_iff {f : Var₁ → Var₂} (hf : Function.Injective f)
    (γ : C2RPQ Var₁ A n) (k : ℕ) : (γ.mapVars f).HasTreewidthLe k ↔ γ.HasTreewidthLe k :=
  (toMultigraphIsoOfInjective hf γ).hasTreewidthLe_iff.symm

/-- Injective variable renaming preserves `HasPathwidthLe k`. -/
public theorem mapVars_hasPathwidthLe_iff {f : Var₁ → Var₂} (hf : Function.Injective f)
    (γ : C2RPQ Var₁ A n) (k : ℕ) : (γ.mapVars f).HasPathwidthLe k ↔ γ.HasPathwidthLe k :=
  (toMultigraphIsoOfInjective hf γ).hasPathwidthLe_iff.symm

end WidthParameters

section HomomorphismsSubqueriesExpansions

variable {Var : Type u} {Var₁ : Type u₁} {Var₂ : Type u₂} {Var₃ : Type u₃}
  {A : Type v} {V : Type w} {n : ℕ}

/-- Homomorphism `h : γ₁.Hom γ₂` between `n`-ary queries, mapping output variables to matching
output variables and mapping each atom `(x, L, y)` of `γ₁` to `(h x, L, h y) ∈ γ₂.atoms`. -/
@[ext]
public structure Hom (γ₁ : C2RPQ Var₁ A n) (γ₂ : C2RPQ Var₂ A n) : Type (max u₁ u₂) where
  /-- Underlying variable map `Var₁ → Var₂`. -/
  toFun : Var₁ → Var₂
  /-- Preservation of output variables. -/
  map_outVars : ∀ i : Fin n, toFun (γ₁.outVars i) = γ₂.outVars i
  /-- Preservation of regular path atoms. -/
  map_atoms : ∀ atom ∈ γ₁.atoms, (toFun atom.1, atom.2.1, toFun atom.2.2) ∈ γ₂.atoms

namespace Hom

public instance (γ₁ : C2RPQ Var₁ A n) (γ₂ : C2RPQ Var₂ A n) :
    DFunLike (γ₁.Hom γ₂) Var₁ (fun _ ↦ Var₂) where
  coe h := h.toFun
  coe_injective h₁ h₂ heq := by cases h₁; cases h₂; cases heq; rfl

/-- Identity query homomorphism. -/
@[expose]
public def id (γ : C2RPQ Var A n) : γ.Hom γ where
  toFun x := x
  map_outVars _ := rfl
  map_atoms _ h := h

/-- Evaluation of the identity query homomorphism. -/
@[simp]
public theorem id_apply (γ : C2RPQ Var A n) (x : Var) : Hom.id γ x = x := by rfl

/-- Composition `g.comp f` of query homomorphisms. -/
@[expose]
public def comp {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n} {γ₃ : C2RPQ Var₃ A n}
    (g : γ₂.Hom γ₃) (f : γ₁.Hom γ₂) : γ₁.Hom γ₃ where
  toFun x := g (f x)
  map_outVars i := (congrArg g (f.map_outVars i)).trans (g.map_outVars i)
  map_atoms atom hatom := g.map_atoms _ (f.map_atoms atom hatom)

/-- Evaluation of composed query homomorphisms. -/
@[simp]
public theorem comp_apply {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n} {γ₃ : C2RPQ Var₃ A n}
    (g : γ₂.Hom γ₃) (f : γ₁.Hom γ₂) (x : Var₁) : (g.comp f) x = g (f x) := by rfl

/-- Strong-onto property for a query homomorphism: variable surjectivity from `γ₁.vars` onto
`γ₂.vars` together with atom surjectivity onto `γ₂.atoms`. -/
public def IsStrongOnto {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n} (h : γ₁.Hom γ₂) : Prop :=
  (∀ y ∈ γ₂.vars, ∃ x ∈ γ₁.vars, h x = y) ∧
    ∀ atom₂ ∈ γ₂.atoms, ∃ atom₁ ∈ γ₁.atoms, (h atom₁.1, atom₁.2.1, h atom₁.2.2) = atom₂

/-- Characterization of `C2RPQ.Hom.IsStrongOnto`. -/
@[grind =]
public theorem isStrongOnto_iff {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n} (h : γ₁.Hom γ₂) :
    h.IsStrongOnto ↔
      (∀ y ∈ γ₂.vars, ∃ x ∈ γ₁.vars, h x = y) ∧
        ∀ atom₂ ∈ γ₂.atoms, ∃ atom₁ ∈ γ₁.atoms, (h atom₁.1, atom₁.2.1, h atom₁.2.2) = atom₂ :=
  by rfl

/-- Contravariant transport of query satisfaction along a homomorphism `h : γ₁.Hom γ₂`:
if `γ₂.Satisfies G u` then `γ₁.Satisfies G u`. -/
public theorem satisfies {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n} (h : γ₁.Hom γ₂)
    {G : GraphDatabase V A} {u : Fin n → V} (h₂ : γ₂.Satisfies G u) : γ₁.Satisfies G u := by
  obtain ⟨μ₂, hout₂, hatoms₂⟩ := (satisfies_iff γ₂ G u).mp h₂
  refine (satisfies_iff γ₁ G u).mpr ⟨μ₂ ∘ h, fun i ↦ ?_, fun atom hatom ↦ ?_⟩
  · exact (congrArg μ₂ (h.map_outVars i)).trans (hout₂ i)
  · exact hatoms₂ _ (h.map_atoms atom hatom)

end Hom

/-- Existence of a query homomorphism from `γ₁` to `γ₂`. -/
public def HomTo (γ₁ : C2RPQ Var₁ A n) (γ₂ : C2RPQ Var₂ A n) : Prop := Nonempty (γ₁.Hom γ₂)

/-- Characterization of `C2RPQ.HomTo`. -/
@[grind =]
public theorem homTo_iff (γ₁ : C2RPQ Var₁ A n) (γ₂ : C2RPQ Var₂ A n) :
    γ₁.HomTo γ₂ ↔ Nonempty (γ₁.Hom γ₂) := by rfl

/-- Existence of a query homomorphism from `γ₁` to `γ₂` surjective from `γ₁.vars` onto
`γ₂.vars`. -/
public def SurjTo (γ₁ : C2RPQ Var₁ A n) (γ₂ : C2RPQ Var₂ A n) : Prop :=
  ∃ h : γ₁.Hom γ₂, ∀ y ∈ γ₂.vars, ∃ x ∈ γ₁.vars, h x = y

/-- Characterization of `C2RPQ.SurjTo`. -/
@[grind =]
public theorem surjTo_iff (γ₁ : C2RPQ Var₁ A n) (γ₂ : C2RPQ Var₂ A n) :
    γ₁.SurjTo γ₂ ↔ ∃ h : γ₁.Hom γ₂, ∀ y ∈ γ₂.vars, ∃ x ∈ γ₁.vars, h x = y := by rfl

/-- Every strong-onto homomorphism witnesses `SurjTo`. -/
public theorem Hom.IsStrongOnto.surjTo {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n}
    {h : γ₁.Hom γ₂} (hs : h.IsStrongOnto) : γ₁.SurjTo γ₂ := ⟨h, hs.1⟩

/-- Every `SurjTo` witness implies `HomTo`. -/
public theorem SurjTo.homTo {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n} (h : γ₁.SurjTo γ₂) :
    γ₁.HomTo γ₂ := let ⟨f, _⟩ := h; ⟨f⟩

/-- Homomorphism theorem for C2RPQs: `γ₁ → γ₂` implies `γ₂` is contained in `γ₁`. -/
public theorem HomTo.contained {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n} (h : γ₁.HomTo γ₂) :
    Contained.{u₂, u₁, v, w} γ₂ γ₁ := let ⟨f⟩ := h; fun _ _ _ _ h₂ ↦ f.satisfies h₂

/-- `γ'` is a subquery of `γ` if `γ'` has the same output variables and every atom of `γ'` belongs
to `γ.atoms`. -/
public def IsSubquery (γ' γ : C2RPQ Var A n) : Prop :=
  γ'.outVars = γ.outVars ∧ ∀ atom ∈ γ'.atoms, atom ∈ γ.atoms

/-- Characterization of `C2RPQ.IsSubquery`. -/
@[grind =]
public theorem isSubquery_iff (γ' γ : C2RPQ Var A n) :
    γ'.IsSubquery γ ↔ γ'.outVars = γ.outVars ∧ ∀ atom ∈ γ'.atoms, atom ∈ γ.atoms := by rfl

/-- Reflexivity of `C2RPQ.IsSubquery`. -/
public theorem IsSubquery.refl (γ : C2RPQ Var A n) : γ.IsSubquery γ := ⟨rfl, fun _ h ↦ h⟩

/-- Transitivity of `C2RPQ.IsSubquery`. -/
public theorem IsSubquery.trans {γ₁ γ₂ γ₃ : C2RPQ Var A n} (h₁₂ : γ₁.IsSubquery γ₂)
    (h₂₃ : γ₂.IsSubquery γ₃) : γ₁.IsSubquery γ₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun atom h ↦ h₂₃.2 atom (h₁₂.2 atom h)⟩

/-- Canonical inclusion homomorphism `γ'.Hom γ` induced by `γ'.IsSubquery γ`. -/
@[expose]
public def IsSubquery.toHom {γ' γ : C2RPQ Var A n} (h : γ'.IsSubquery γ) : γ'.Hom γ where
  toFun x := x
  map_outVars i := congrFun ((isSubquery_iff γ' γ).mp h).1 i
  map_atoms atom hatom := ((isSubquery_iff γ' γ).mp h).2 atom hatom

/-- Evaluation of `IsSubquery.toHom`. -/
@[simp, grind =]
public theorem IsSubquery.toHom_apply {γ' γ : C2RPQ Var A n} (h : γ'.IsSubquery γ) (x : Var) :
    h.toHom x = x := by rfl

/-- Subquery containment: `γ` is contained in any subquery `γ'` of `γ`. -/
public theorem IsSubquery.contained {γ' γ : C2RPQ Var A n} (h : γ'.IsSubquery γ) :
    Contained.{u, u, v, w} γ γ' := HomTo.contained ⟨h.toHom⟩

/-- Inductive relation `WordChain x w y chain` expressing that `chain` is the sequence of singleton
two-way letter atoms `(x, {[c₁]}, z₁), ..., (z_{r-1}, {[c_r]}, y)` tracing a word `w` from `x` to
`y`. -/
public inductive WordChain :
    Var → List (TwoWayLetter A) → Var → List (Var × Language (TwoWayLetter A) × Var) → Prop
  | nil (x : Var) : WordChain x [] x []
  | cons {x y z : Var} {c : TwoWayLetter A} {w : List (TwoWayLetter A)}
      {chain : List (Var × Language (TwoWayLetter A) × Var)} :
      WordChain y w z chain → WordChain x (c :: w) z ((x, {[c]}, y) :: chain)

/-- Internal (intermediate) variables of an atom chain
`[(x, L₁, t₁), ..., (t_{r-1}, L_r, y)]`: returns `[]` for length `0` or `1`, and
`[t₁, ..., t_{r-1}]` for length `r ≥ 2`. -/
@[expose]
public def chainInternalVars (chain : List (Var × Language (TwoWayLetter A) × Var)) : List Var :=
  chain.tail.map Prod.fst

/-- Internal variables of an empty atom chain. -/
@[simp, grind =]
public theorem chainInternalVars_nil :
    chainInternalVars ([] : List (Var × Language (TwoWayLetter A) × Var)) = [] := by rfl

/-- Internal variables of a single-atom chain. -/
@[simp, grind =]
public theorem chainInternalVars_singleton (a : Var × Language (TwoWayLetter A) × Var) :
    chainInternalVars [a] = [] := by rfl

/-- Recursive unfolding of internal variables of an atom chain of length at least `2`. -/
@[simp, grind =]
public theorem chainInternalVars_cons_cons (a b : Var × Language (TwoWayLetter A) × Var)
    (l : List (Var × Language (TwoWayLetter A) × Var)) :
    chainInternalVars (a :: b :: l) = b.1 :: chainInternalVars (b :: l) := by rfl

/-- Variable renaming commutes with `C2RPQ.chainInternalVars`. -/
public theorem chainInternalVars_map (f : Var₁ → Var₂)
    (chain : List (Var₁ × Language (TwoWayLetter A) × Var₁)) :
    chainInternalVars (chain.map fun a ↦ (f a.1, a.2.1, f a.2.2)) =
      (chainInternalVars chain).map f := by
  cases chain <;> simp [chainInternalVars, List.map_map, Function.comp_def]

/-- Every atom appearing in a `WordChain` is a singleton two-way letter atom. -/
public theorem WordChain.mem_singleton {x y : Var} {w : List (TwoWayLetter A)}
    {chain : List (Var × Language (TwoWayLetter A) × Var)} (h : WordChain x w y chain) :
    ∀ atom ∈ chain, ∃ c : TwoWayLetter A, atom.2.1 = {[c]} := by
  induction h with
  | nil _ => intro _ hmem; cases hmem
  | cons _ ih =>
    intro atom hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨_, rfl⟩
    · exact ih atom hmem

/-- If `w` consists solely of forward symbols, every atom in `WordChain x w y chain` is one-way. -/
public theorem WordChain.isOneWay {x y : Var} {w : List (TwoWayLetter A)}
    {chain : List (Var × Language (TwoWayLetter A) × Var)} (h : WordChain x w y chain)
    (hw : ∀ c ∈ w, ∃ a : A, c = TwoWayLetter.fwd a) :
    ∀ atom ∈ chain, atom.2.1.IsOneWay := by
  induction h with
  | nil _ => intro _ hmem; cases hmem
  | @cons _ _ _ c _ _ _ ih =>
    intro atom hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · obtain ⟨a, rfl⟩ := hw c List.mem_cons_self
      exact Language.isOneWay_singleton_fwd a
    · exact ih (fun d hd ↦ hw d (List.mem_cons_of_mem c hd)) atom hmem

/-- Soundness of `WordChain` under a valuation `μ : Var → V`: if every atom in `chain` is
satisfied in `G.twoWay`, then `G.twoWay.PathWord (μ x) w (μ y)`. -/
public theorem WordChain.pathWord {x y : Var} {w : List (TwoWayLetter A)}
    {chain : List (Var × Language (TwoWayLetter A) × Var)} (h : WordChain x w y chain)
    {G : GraphDatabase V A} {μ : Var → V}
    (hchain : ∀ atom ∈ chain, G.twoWay.PathInLang atom.2.1 (μ atom.1) (μ atom.2.2)) :
    G.twoWay.PathWord (μ x) w (μ y) := by
  induction h with
  | nil x => exact GraphDatabase.PathWord.nil (μ x)
  | @cons x r z c _ _ _ ih =>
    have hxr : G.twoWay.PathInLang {[c]} (μ x) (μ r) :=
      hchain (x, {[c]}, r) List.mem_cons_self
    obtain ⟨u, hu, hpath⟩ := (GraphDatabase.pathInLang_iff G.twoWay {[c]} (μ x) (μ r)).mp hxr
    change u = [c] at hu
    subst hu
    rw [GraphDatabase.pathWord_singleton_iff] at hpath
    exact GraphDatabase.PathWord.cons hpath
      (ih fun atom hatom ↦ hchain atom (List.mem_cons_of_mem _ hatom))

/-- `ξ` is a two-way conjunctive query expansion of `γ` (`ξ.IsExpansion γ`) if `ξ.outVars =
γ.outVars` and `ξ.atoms` is the concatenation of singleton two-way letter atom paths
`WordChain atom.1 w atom.2.2` for words `w ∈ atom.2.1` matching `atom ∈ γ.atoms`, with all
intermediate variables fresh (disjoint from `γ.vars`) and pairwise distinct across chains. -/
public def IsExpansion (ξ γ : C2RPQ Var A n) : Prop :=
  ξ.outVars = γ.outVars ∧
    ∃ chains : List (List (Var × Language (TwoWayLetter A) × Var)),
      ξ.atoms = chains.flatten ∧
      (∀ v ∈ (chains.map chainInternalVars).flatten, v ∉ γ.vars) ∧
      (chains.map chainInternalVars).flatten.Nodup ∧
      List.Forall₂
        (fun atom chain ↦ ∃ w ∈ atom.2.1, WordChain atom.1 w atom.2.2 chain)
        γ.atoms chains

/-- Characterization of `C2RPQ.IsExpansion`. -/
@[grind =]
public theorem isExpansion_iff (ξ γ : C2RPQ Var A n) :
    ξ.IsExpansion γ ↔
      ξ.outVars = γ.outVars ∧
        ∃ chains : List (List (Var × Language (TwoWayLetter A) × Var)),
          ξ.atoms = chains.flatten ∧
          (∀ v ∈ (chains.map chainInternalVars).flatten, v ∉ γ.vars) ∧
          (chains.map chainInternalVars).flatten.Nodup ∧
          List.Forall₂
            (fun atom chain ↦ ∃ w ∈ atom.2.1, WordChain atom.1 w atom.2.2 chain)
            γ.atoms chains := by rfl

/-- Every expansion `ξ` of `γ` is a two-way conjunctive query (`IsConjunctiveQuery`). -/
public theorem IsExpansion.isConjunctiveQuery {ξ γ : C2RPQ Var A n} (h : ξ.IsExpansion γ) :
    ξ.IsConjunctiveQuery := by
  obtain ⟨_, chains, hatoms, _, _, hforall⟩ := h
  intro atom hatom
  rw [hatoms, List.mem_flatten] at hatom
  obtain ⟨chain, hchain_mem, hatom_chain⟩ := hatom
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hchain_mem
  have hlen := (List.forall₂_iff_get.mp hforall).1
  obtain ⟨w, _, hwc⟩ := (List.forall₂_iff_get.mp hforall).2 i (hlen ▸ hi) hi
  exact hwc.mem_singleton atom hatom_chain

/-- Every expansion `ξ` of a one-way query `γ` is one-way (`IsOneWay`). -/
public theorem IsExpansion.isOneWay {ξ γ : C2RPQ Var A n} (h : ξ.IsExpansion γ)
    (h1w : γ.IsOneWay) : ξ.IsOneWay := by
  obtain ⟨_, chains, hatoms, _, _, hforall⟩ := h
  intro atom hatom
  rw [hatoms, List.mem_flatten] at hatom
  obtain ⟨chain, hchain_mem, hatom_chain⟩ := hatom
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hchain_mem
  have hlen := (List.forall₂_iff_get.mp hforall).1
  obtain ⟨w, hw, hwc⟩ := (List.forall₂_iff_get.mp hforall).2 i (hlen ▸ hi) hi
  have h1 := h1w γ.atoms[i] (List.getElem_mem _)
  rw [Language.isOneWay_iff] at h1
  exact hwc.isOneWay (h1 w hw) atom hatom_chain

/-- Any two-way conjunctive query `γ` is an expansion of itself. -/
public theorem IsExpansion.self_of_isConjunctiveQuery {γ : C2RPQ Var A n}
    (hcq : γ.IsConjunctiveQuery) : γ.IsExpansion γ := by
  have hflat : ∀ l : List (Var × Language (TwoWayLetter A) × Var),
      l = (l.map fun a ↦ [a]).flatten := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.flatten_cons, List.singleton_append]
      exact congrArg (a :: ·) ih
  have hnil : ((γ.atoms.map fun a ↦ [a]).map chainInternalVars).flatten = [] := by
    rw [List.flatten_eq_nil_iff]
    rintro l hl
    rcases List.mem_map.mp hl with ⟨_, hl', rfl⟩
    rcases List.mem_map.mp hl' with ⟨a, _, rfl⟩
    rfl
  refine ⟨rfl, γ.atoms.map fun a ↦ [a], hflat γ.atoms, by simp, hnil ▸ List.nodup_nil, ?_⟩
  rw [List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun atom hatom ↦ ?_
  obtain ⟨c, hc⟩ := hcq atom hatom
  refine ⟨[c], by rw [hc]; rfl, ?_⟩
  rcases atom with ⟨x, L, y⟩
  dsimp only at hc ⊢
  rw [hc]
  exact WordChain.cons (WordChain.nil y)

/-- Soundness of query expansion: if `ξ` is an expansion of `γ` and `ξ.Satisfies G u`, then
`γ.Satisfies G u`. -/
public theorem IsExpansion.satisfies {ξ γ : C2RPQ Var A n} (h : ξ.IsExpansion γ)
    {G : GraphDatabase V A} {u : Fin n → V} (hξ : ξ.Satisfies G u) : γ.Satisfies G u := by
  obtain ⟨hout_eq, chains, hatoms, _, _, hforall⟩ := h
  obtain ⟨μ, hout, hsat⟩ := (satisfies_iff ξ G u).mp hξ
  refine (satisfies_iff γ G u).mpr ⟨μ, fun i ↦ by rw [← hout_eq]; exact hout i, ?_⟩
  intro atom hatom
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hatom
  have hlen := (List.forall₂_iff_get.mp hforall).1
  obtain ⟨w, hw, hwc⟩ := (List.forall₂_iff_get.mp hforall).2 i hi (hlen ▸ hi)
  have hchain : ∀ a ∈ chains[i], G.twoWay.PathInLang a.2.1 (μ a.1) (μ a.2.2) := fun a ha ↦
    hsat a (hatoms ▸ List.mem_flatten.mpr ⟨chains[i], List.getElem_mem _, ha⟩)
  exact (GraphDatabase.pathInLang_iff G.twoWay _ _ _).mpr ⟨w, hw, hwc.pathWord hchain⟩

/-- Containment form of expansion soundness: `γ` is contained in any expansion `ξ` of `γ`. -/
public theorem IsExpansion.contained {ξ γ : C2RPQ Var A n} (h : ξ.IsExpansion γ) :
    Contained.{u, u, v, w} ξ γ := fun _ _ _ _ hξ ↦ h.satisfies hξ

/-- The set of all two-way conjunctive query expansions of `γ`. -/
public def expansions (γ : C2RPQ Var A n) : Set (C2RPQ Var A n) := {ξ | ξ.IsExpansion γ}

/-- Membership characterization for `C2RPQ.expansions`. -/
@[simp, grind =]
public theorem mem_expansions_iff (γ ξ : C2RPQ Var A n) : ξ ∈ γ.expansions ↔ ξ.IsExpansion γ :=
  by rfl

end HomomorphismsSubqueriesExpansions

end C2RPQ

section UnionsAndSemanticWidth

universe u' u₁' u₂' u₃' v' w'

/-- A finite union of `n`-ary conjunctive two-way regular path queries (`UC2RPQ`). -/
public abbrev UC2RPQ (Var : Type u) (A : Type v) (n : ℕ) := List (C2RPQ Var A n)

namespace UC2RPQ

variable {Var : Type u} {Var₁ : Type u₁} {Var₂ : Type u₂} {Var₃ : Type u₃}
  {A : Type v} {V : Type w} {n : ℕ}

/-- Semantics of a finite union `Γ : UC2RPQ Var A n`: satisfied iff at least one disjunct `γ ∈ Γ`
is satisfied. -/
public def Satisfies (Γ : UC2RPQ Var A n) (G : GraphDatabase V A) (u : Fin n → V) : Prop :=
  ∃ γ ∈ Γ, γ.Satisfies G u

/-- Characterization of `UC2RPQ.Satisfies`. -/
@[grind =]
public theorem satisfies_iff (Γ : UC2RPQ Var A n) (G : GraphDatabase V A) (u : Fin n → V) :
    Γ.Satisfies G u ↔ ∃ γ ∈ Γ, γ.Satisfies G u := by rfl

/-- Evaluation relation `{u | Γ.Satisfies G u}` of `Γ` on `G`. -/
public def eval (Γ : UC2RPQ Var A n) (G : GraphDatabase V A) : Set (Fin n → V) :=
  {u | Γ.Satisfies G u}

/-- Membership characterization for `UC2RPQ.eval`. -/
@[simp, grind =]
public theorem mem_eval_iff (Γ : UC2RPQ Var A n) (G : GraphDatabase V A) (u : Fin n → V) :
    u ∈ Γ.eval G ↔ Γ.Satisfies G u := by rfl

/-- Predicate asserting that `Γ` is a union of one-way CRPQs (`UCRPQ`). -/
public def IsOneWay (Γ : UC2RPQ Var A n) : Prop := ∀ γ ∈ Γ, γ.IsOneWay

/-- Characterization of `UC2RPQ.IsOneWay`. -/
@[grind =]
public theorem isOneWay_iff (Γ : UC2RPQ Var A n) : Γ.IsOneWay ↔ ∀ γ ∈ Γ, γ.IsOneWay := by rfl

/-- Predicate asserting that `Γ` is a union of two-way conjunctive queries (`UC2Q`). -/
public def IsConjunctiveQuery (Γ : UC2RPQ Var A n) : Prop := ∀ γ ∈ Γ, γ.IsConjunctiveQuery

/-- Characterization of `UC2RPQ.IsConjunctiveQuery`. -/
@[grind =]
public theorem isConjunctiveQuery_iff (Γ : UC2RPQ Var A n) :
    Γ.IsConjunctiveQuery ↔ ∀ γ ∈ Γ, γ.IsConjunctiveQuery := by rfl

/-- Predicate asserting that `Γ` is a union of classical one-way conjunctive queries (`UCQ`). -/
public def IsOneWayCQ (Γ : UC2RPQ Var A n) : Prop := ∀ γ ∈ Γ, γ.IsOneWayCQ

/-- Characterization of `UC2RPQ.IsOneWayCQ`. -/
@[grind =]
public theorem isOneWayCQ_iff (Γ : UC2RPQ Var A n) :
    Γ.IsOneWayCQ ↔ ∀ γ ∈ Γ, γ.IsOneWayCQ := by rfl

/-- Predicate asserting that every disjunct of `Γ` has all atom languages in `ℒ`. -/
public def AllAtomsIn (Γ : UC2RPQ Var A n) (ℒ : Set (Language (TwoWayLetter A))) : Prop :=
  ∀ γ ∈ Γ, γ.AllAtomsIn ℒ

/-- Characterization of `UC2RPQ.AllAtomsIn`. -/
@[grind =]
public theorem allAtomsIn_iff (Γ : UC2RPQ Var A n) (ℒ : Set (Language (TwoWayLetter A))) :
    Γ.AllAtomsIn ℒ ↔ ∀ γ ∈ Γ, γ.AllAtomsIn ℒ := by rfl

/-- Syntactic treewidth bound `Γ.HasTreewidthLe k`: every disjunct `γ ∈ Γ` has treewidth `≤ k`. -/
public def HasTreewidthLe (Γ : UC2RPQ Var A n) (k : ℕ) : Prop := ∀ γ ∈ Γ, γ.HasTreewidthLe k

/-- Characterization of `UC2RPQ.HasTreewidthLe`. -/
@[grind =]
public theorem hasTreewidthLe_iff (Γ : UC2RPQ Var A n) (k : ℕ) :
    Γ.HasTreewidthLe k ↔ ∀ γ ∈ Γ, γ.HasTreewidthLe k := by rfl

/-- Syntactic pathwidth bound `Γ.HasPathwidthLe k`: every disjunct `γ ∈ Γ` has pathwidth `≤ k`. -/
public def HasPathwidthLe (Γ : UC2RPQ Var A n) (k : ℕ) : Prop := ∀ γ ∈ Γ, γ.HasPathwidthLe k

/-- Characterization of `UC2RPQ.HasPathwidthLe`. -/
@[grind =]
public theorem hasPathwidthLe_iff (Γ : UC2RPQ Var A n) (k : ℕ) :
    Γ.HasPathwidthLe k ↔ ∀ γ ∈ Γ, γ.HasPathwidthLe k := by rfl

/-- Every `UC2RPQ` of syntactic pathwidth at most `k` has syntactic treewidth at most `k`. -/
public theorem HasPathwidthLe.hasTreewidthLe {Γ : UC2RPQ Var A n} {k : ℕ}
    (h : Γ.HasPathwidthLe k) :
    Γ.HasTreewidthLe k := fun γ hγ ↦ (h γ hγ).hasTreewidthLe

/-- Containment `Γ₁.Contained Γ₂` across all nonempty databases `G : GraphDatabase V A` with
`V : Type w`, allowing heterogeneous variable universes `Var₁ : Type u₁` and `Var₂ : Type u₂`. -/
public def Contained.{u₁'', u₂'', v'', w''} {Var₁ : Type u₁''} {Var₂ : Type u₂''}
    {A : Type v''} {n : ℕ} (Γ₁ : UC2RPQ Var₁ A n) (Γ₂ : UC2RPQ Var₂ A n) : Prop :=
  ∀ (V : Type w'') [Nonempty V] (G : GraphDatabase V A) (u : Fin n → V),
    Γ₁.Satisfies G u → Γ₂.Satisfies G u

/-- Characterization of `UC2RPQ.Contained`. -/
public theorem contained_iff (Γ₁ : UC2RPQ Var₁ A n) (Γ₂ : UC2RPQ Var₂ A n) :
    Contained.{u₁, u₂, v, w} Γ₁ Γ₂ ↔
      ∀ (V : Type w) [Nonempty V] (G : GraphDatabase V A) (u : Fin n → V),
        Γ₁.Satisfies G u → Γ₂.Satisfies G u := by rfl

/-- Reflexivity of `UC2RPQ.Contained`. -/
public theorem Contained.refl (Γ : UC2RPQ Var A n) : Contained.{u, u, v, w} Γ Γ :=
  fun _ _ _ _ h ↦ h

/-- Transitivity of `UC2RPQ.Contained`. -/
public theorem Contained.trans {Γ₁ : UC2RPQ Var₁ A n} {Γ₂ : UC2RPQ Var₂ A n}
    {Γ₃ : UC2RPQ Var₃ A n} (h₁₂ : Contained.{u₁, u₂, v, w} Γ₁ Γ₂)
    (h₂₃ : Contained.{u₂, u₃, v, w} Γ₂ Γ₃) :
    Contained.{u₁, u₃, v, w} Γ₁ Γ₃ := fun V _ G u h₁ ↦ h₂₃ V G u (h₁₂ V G u h₁)

/-- Semantic equivalence `Γ₁.SemEquiv Γ₂` (mutual containment across all nonempty databases). -/
public def SemEquiv.{u₁'', u₂'', v'', w''} {Var₁ : Type u₁''} {Var₂ : Type u₂''}
    {A : Type v''} {n : ℕ} (Γ₁ : UC2RPQ Var₁ A n) (Γ₂ : UC2RPQ Var₂ A n) : Prop :=
  Contained.{u₁'', u₂'', v'', w''} Γ₁ Γ₂ ∧ Contained.{u₂'', u₁'', v'', w''} Γ₂ Γ₁

/-- Characterization of `UC2RPQ.SemEquiv`. -/
public theorem semEquiv_iff (Γ₁ : UC2RPQ Var₁ A n) (Γ₂ : UC2RPQ Var₂ A n) :
    SemEquiv.{u₁, u₂, v, w} Γ₁ Γ₂ ↔
      Contained.{u₁, u₂, v, w} Γ₁ Γ₂ ∧ Contained.{u₂, u₁, v, w} Γ₂ Γ₁ := by rfl

/-- Reflexivity of `UC2RPQ.SemEquiv`. -/
public theorem SemEquiv.refl (Γ : UC2RPQ Var A n) : SemEquiv.{u, u, v, w} Γ Γ :=
  ⟨Contained.refl Γ, Contained.refl Γ⟩

/-- Symmetry of `UC2RPQ.SemEquiv`. -/
public theorem SemEquiv.symm {Γ₁ : UC2RPQ Var₁ A n} {Γ₂ : UC2RPQ Var₂ A n}
    (h : SemEquiv.{u₁, u₂, v, w} Γ₁ Γ₂) : SemEquiv.{u₂, u₁, v, w} Γ₂ Γ₁ := ⟨h.2, h.1⟩

/-- Transitivity of `UC2RPQ.SemEquiv`. -/
public theorem SemEquiv.trans {Γ₁ : UC2RPQ Var₁ A n} {Γ₂ : UC2RPQ Var₂ A n}
    {Γ₃ : UC2RPQ Var₃ A n} (h₁₂ : SemEquiv.{u₁, u₂, v, w} Γ₁ Γ₂)
    (h₂₃ : SemEquiv.{u₂, u₃, v, w} Γ₂ Γ₃) :
    SemEquiv.{u₁, u₃, v, w} Γ₁ Γ₃ := ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- `Γ` has semantic treewidth at most `k` (over `V : Type w`) if `Γ` is semantically equivalent to
some `Γ' : UC2RPQ (Var ⊕ ℕ) A n` of syntactic treewidth at most `k`. -/
public def HasSemanticTreewidthLe.{u'', v'', w''} {Var : Type u''} {A : Type v''} {n : ℕ}
    (Γ : UC2RPQ Var A n) (k : ℕ) : Prop :=
  ∃ Γ' : UC2RPQ (Var ⊕ ℕ) A n, Γ'.HasTreewidthLe k ∧ SemEquiv.{u'', u'', v'', w''} Γ Γ'

/-- Characterization of `UC2RPQ.HasSemanticTreewidthLe`. -/
public theorem hasSemanticTreewidthLe_iff (Γ : UC2RPQ Var A n) (k : ℕ) :
    HasSemanticTreewidthLe.{u, v, w} Γ k ↔
      ∃ Γ' : UC2RPQ (Var ⊕ ℕ) A n, Γ'.HasTreewidthLe k ∧ SemEquiv.{u, u, v, w} Γ Γ' := by rfl

/-- `Γ` has one-way semantic treewidth at most `k` if `Γ` is semantically equivalent to some
one-way `Γ' : UC2RPQ (Var ⊕ ℕ) A n` of syntactic treewidth at most `k`. -/
public def HasOneWaySemanticTreewidthLe.{u'', v'', w''} {Var : Type u''} {A : Type v''} {n : ℕ}
    (Γ : UC2RPQ Var A n) (k : ℕ) : Prop :=
  ∃ Γ' : UC2RPQ (Var ⊕ ℕ) A n,
    Γ'.IsOneWay ∧ Γ'.HasTreewidthLe k ∧ SemEquiv.{u'', u'', v'', w''} Γ Γ'

/-- Characterization of `UC2RPQ.HasOneWaySemanticTreewidthLe`. -/
public theorem hasOneWaySemanticTreewidthLe_iff (Γ : UC2RPQ Var A n) (k : ℕ) :
    HasOneWaySemanticTreewidthLe.{u, v, w} Γ k ↔
      ∃ Γ' : UC2RPQ (Var ⊕ ℕ) A n,
        Γ'.IsOneWay ∧ Γ'.HasTreewidthLe k ∧ SemEquiv.{u, u, v, w} Γ Γ' := by rfl

/-- `Γ` has semantic pathwidth at most `k` if `Γ` is semantically equivalent to some
`Γ' : UC2RPQ (Var ⊕ ℕ) A n` of syntactic pathwidth at most `k`. -/
public def HasSemanticPathwidthLe.{u'', v'', w''} {Var : Type u''} {A : Type v''} {n : ℕ}
    (Γ : UC2RPQ Var A n) (k : ℕ) : Prop :=
  ∃ Γ' : UC2RPQ (Var ⊕ ℕ) A n, Γ'.HasPathwidthLe k ∧ SemEquiv.{u'', u'', v'', w''} Γ Γ'

/-- Characterization of `UC2RPQ.HasSemanticPathwidthLe`. -/
public theorem hasSemanticPathwidthLe_iff (Γ : UC2RPQ Var A n) (k : ℕ) :
    HasSemanticPathwidthLe.{u, v, w} Γ k ↔
      ∃ Γ' : UC2RPQ (Var ⊕ ℕ) A n, Γ'.HasPathwidthLe k ∧ SemEquiv.{u, u, v, w} Γ Γ' := by rfl

/-- `Γ` has one-way semantic pathwidth at most `k` if `Γ` is semantically equivalent to some
one-way `Γ' : UC2RPQ (Var ⊕ ℕ) A n` of syntactic pathwidth at most `k`. -/
public def HasOneWaySemanticPathwidthLe.{u'', v'', w''} {Var : Type u''} {A : Type v''} {n : ℕ}
    (Γ : UC2RPQ Var A n) (k : ℕ) : Prop :=
  ∃ Γ' : UC2RPQ (Var ⊕ ℕ) A n,
    Γ'.IsOneWay ∧ Γ'.HasPathwidthLe k ∧ SemEquiv.{u'', u'', v'', w''} Γ Γ'

/-- Characterization of `UC2RPQ.HasOneWaySemanticPathwidthLe`. -/
public theorem hasOneWaySemanticPathwidthLe_iff (Γ : UC2RPQ Var A n) (k : ℕ) :
    HasOneWaySemanticPathwidthLe.{u, v, w} Γ k ↔
      ∃ Γ' : UC2RPQ (Var ⊕ ℕ) A n,
        Γ'.IsOneWay ∧ Γ'.HasPathwidthLe k ∧ SemEquiv.{u, u, v, w} Γ Γ' := by rfl

private theorem map_inl_semEquiv (Γ : UC2RPQ Var A n) :
    SemEquiv.{u, u, v, w} Γ (Γ.map (C2RPQ.mapVars (Sum.inl : Var → Var ⊕ ℕ))) := by
  constructor
  · intro V _ G u ⟨γ, hγ, hsat⟩
    exact ⟨γ.mapVars Sum.inl, List.mem_map_of_mem hγ,
      (C2RPQ.mapVars_inl_satisfies_iff γ G u).mpr hsat⟩
  · intro V _ G u ⟨γ', hγ', hsat⟩
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hγ'
    exact ⟨γ, hγ, (C2RPQ.mapVars_inl_satisfies_iff γ G u).mp hsat⟩

/-- Syntactic treewidth at most `k` implies semantic treewidth at most `k`. -/
public theorem HasTreewidthLe.hasSemanticTreewidthLe {Γ : UC2RPQ Var A n} {k : ℕ}
    (h : Γ.HasTreewidthLe k) : HasSemanticTreewidthLe.{u, v, w} Γ k := by
  refine ⟨Γ.map (C2RPQ.mapVars Sum.inl), ?_, map_inl_semEquiv Γ⟩
  intro γ' hγ'
  obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hγ'
  exact (C2RPQ.mapVars_hasTreewidthLe_iff Sum.inl_injective γ k).mpr (h γ hγ)

/-- Syntactic pathwidth at most `k` implies semantic pathwidth at most `k`. -/
public theorem HasPathwidthLe.hasSemanticPathwidthLe {Γ : UC2RPQ Var A n} {k : ℕ}
    (h : Γ.HasPathwidthLe k) : HasSemanticPathwidthLe.{u, v, w} Γ k := by
  refine ⟨Γ.map (C2RPQ.mapVars Sum.inl), ?_, map_inl_semEquiv Γ⟩
  intro γ' hγ'
  obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hγ'
  exact (C2RPQ.mapVars_hasPathwidthLe_iff Sum.inl_injective γ k).mpr (h γ hγ)

/-- One-way semantic treewidth at most `k` implies semantic treewidth at most `k`. -/
public theorem HasOneWaySemanticTreewidthLe.hasSemanticTreewidthLe {Γ : UC2RPQ Var A n} {k : ℕ}
    (h : HasOneWaySemanticTreewidthLe.{u, v, w} Γ k) : HasSemanticTreewidthLe.{u, v, w} Γ k :=
  let ⟨Γ', _, htw, heq⟩ := h; ⟨Γ', htw, heq⟩

/-- One-way semantic pathwidth at most `k` implies semantic pathwidth at most `k`. -/
public theorem HasOneWaySemanticPathwidthLe.hasSemanticPathwidthLe {Γ : UC2RPQ Var A n} {k : ℕ}
    (h : HasOneWaySemanticPathwidthLe.{u, v, w} Γ k) : HasSemanticPathwidthLe.{u, v, w} Γ k :=
  let ⟨Γ', _, hpw, heq⟩ := h; ⟨Γ', hpw, heq⟩

/-- Semantic pathwidth at most `k` implies semantic treewidth at most `k`. -/
public theorem HasSemanticPathwidthLe.hasSemanticTreewidthLe {Γ : UC2RPQ Var A n} {k : ℕ}
    (h : HasSemanticPathwidthLe.{u, v, w} Γ k) : HasSemanticTreewidthLe.{u, v, w} Γ k :=
  let ⟨Γ', hpw, heq⟩ := h; ⟨Γ', hpw.hasTreewidthLe, heq⟩

/-- One-way semantic pathwidth at most `k` implies one-way semantic treewidth at most `k`. -/
public theorem HasOneWaySemanticPathwidthLe.hasOneWaySemanticTreewidthLe {Γ : UC2RPQ Var A n}
    {k : ℕ} (h : HasOneWaySemanticPathwidthLe.{u, v, w} Γ k) :
    HasOneWaySemanticTreewidthLe.{u, v, w} Γ k :=
  let ⟨Γ', h1w, hpw, heq⟩ := h; ⟨Γ', h1w, hpw.hasTreewidthLe, heq⟩

end UC2RPQ

/-- An infinitary union of `n`-ary conjunctive two-way regular path queries (`InfUC2RPQ`),
represented as a set `Set (C2RPQ Var A n)`. -/
public abbrev InfUC2RPQ (Var : Type u) (A : Type v) (n : ℕ) := Set (C2RPQ Var A n)

namespace InfUC2RPQ

variable {Var : Type u} {Var₁ : Type u₁} {Var₂ : Type u₂} {Var₃ : Type u₃}
  {A : Type v} {V : Type w} {n : ℕ}

/-- Semantics of an infinitary union `Φ : InfUC2RPQ Var A n`. -/
public def Satisfies (Φ : InfUC2RPQ Var A n) (G : GraphDatabase V A) (u : Fin n → V) : Prop :=
  ∃ γ ∈ Φ, γ.Satisfies G u

/-- Characterization of `InfUC2RPQ.Satisfies`. -/
@[grind =]
public theorem satisfies_iff (Φ : InfUC2RPQ Var A n) (G : GraphDatabase V A) (u : Fin n → V) :
    Φ.Satisfies G u ↔ ∃ γ ∈ Φ, γ.Satisfies G u := by rfl

/-- Evaluation relation `{u | Φ.Satisfies G u}` of `Φ` on `G`. -/
public def eval (Φ : InfUC2RPQ Var A n) (G : GraphDatabase V A) : Set (Fin n → V) :=
  {u | Φ.Satisfies G u}

/-- Membership characterization for `InfUC2RPQ.eval`. -/
@[simp, grind =]
public theorem mem_eval_iff (Φ : InfUC2RPQ Var A n) (G : GraphDatabase V A) (u : Fin n → V) :
    u ∈ Φ.eval G ↔ Φ.Satisfies G u := by rfl

/-- Containment `Φ₁.Contained Φ₂` across all nonempty databases `G : GraphDatabase V A`. -/
public def Contained.{u₁'', u₂'', v'', w''} {Var₁ : Type u₁''} {Var₂ : Type u₂''}
    {A : Type v''} {n : ℕ} (Φ₁ : InfUC2RPQ Var₁ A n) (Φ₂ : InfUC2RPQ Var₂ A n) : Prop :=
  ∀ (V : Type w'') [Nonempty V] (G : GraphDatabase V A) (u : Fin n → V),
    Φ₁.Satisfies G u → Φ₂.Satisfies G u

/-- Characterization of `InfUC2RPQ.Contained`. -/
public theorem contained_iff (Φ₁ : InfUC2RPQ Var₁ A n) (Φ₂ : InfUC2RPQ Var₂ A n) :
    Contained.{u₁, u₂, v, w} Φ₁ Φ₂ ↔
      ∀ (V : Type w) [Nonempty V] (G : GraphDatabase V A) (u : Fin n → V),
        Φ₁.Satisfies G u → Φ₂.Satisfies G u := by rfl

/-- Reflexivity of `InfUC2RPQ.Contained`. -/
public theorem Contained.refl (Φ : InfUC2RPQ Var A n) : Contained.{u, u, v, w} Φ Φ :=
  fun _ _ _ _ h ↦ h

/-- Transitivity of `InfUC2RPQ.Contained`. -/
public theorem Contained.trans {Φ₁ : InfUC2RPQ Var₁ A n} {Φ₂ : InfUC2RPQ Var₂ A n}
    {Φ₃ : InfUC2RPQ Var₃ A n} (h₁₂ : Contained.{u₁, u₂, v, w} Φ₁ Φ₂)
    (h₂₃ : Contained.{u₂, u₃, v, w} Φ₂ Φ₃) : Contained.{u₁, u₃, v, w} Φ₁ Φ₃ :=
  fun V _ G u h₁ ↦ h₂₃ V G u (h₁₂ V G u h₁)

/-- Semantic equivalence `Φ₁.SemEquiv Φ₂` for infinitary unions. -/
public def SemEquiv.{u₁'', u₂'', v'', w''} {Var₁ : Type u₁''} {Var₂ : Type u₂''}
    {A : Type v''} {n : ℕ} (Φ₁ : InfUC2RPQ Var₁ A n) (Φ₂ : InfUC2RPQ Var₂ A n) : Prop :=
  Contained.{u₁'', u₂'', v'', w''} Φ₁ Φ₂ ∧ Contained.{u₂'', u₁'', v'', w''} Φ₂ Φ₁

/-- Characterization of `InfUC2RPQ.SemEquiv`. -/
public theorem semEquiv_iff (Φ₁ : InfUC2RPQ Var₁ A n) (Φ₂ : InfUC2RPQ Var₂ A n) :
    SemEquiv.{u₁, u₂, v, w} Φ₁ Φ₂ ↔
      Contained.{u₁, u₂, v, w} Φ₁ Φ₂ ∧ Contained.{u₂, u₁, v, w} Φ₂ Φ₁ := by rfl

/-- Reflexivity of `InfUC2RPQ.SemEquiv`. -/
public theorem SemEquiv.refl (Φ : InfUC2RPQ Var A n) : SemEquiv.{u, u, v, w} Φ Φ :=
  ⟨Contained.refl Φ, Contained.refl Φ⟩

/-- Symmetry of `InfUC2RPQ.SemEquiv`. -/
public theorem SemEquiv.symm {Φ₁ : InfUC2RPQ Var₁ A n} {Φ₂ : InfUC2RPQ Var₂ A n}
    (h : SemEquiv.{u₁, u₂, v, w} Φ₁ Φ₂) : SemEquiv.{u₂, u₁, v, w} Φ₂ Φ₁ := ⟨h.2, h.1⟩

/-- Transitivity of `InfUC2RPQ.SemEquiv`. -/
public theorem SemEquiv.trans {Φ₁ : InfUC2RPQ Var₁ A n} {Φ₂ : InfUC2RPQ Var₂ A n}
    {Φ₃ : InfUC2RPQ Var₃ A n} (h₁₂ : SemEquiv.{u₁, u₂, v, w} Φ₁ Φ₂)
    (h₂₃ : SemEquiv.{u₂, u₃, v, w} Φ₂ Φ₃) : SemEquiv.{u₁, u₃, v, w} Φ₁ Φ₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

end InfUC2RPQ

/-- Embeds a finite union `Γ : UC2RPQ Var A n` into `InfUC2RPQ Var A n`. -/
public def UC2RPQ.toInfUC2RPQ {Var : Type u} {A : Type v} {n : ℕ} (Γ : UC2RPQ Var A n) :
    InfUC2RPQ Var A n := {γ | γ ∈ Γ}

/-- Membership characterization for `UC2RPQ.toInfUC2RPQ`. -/
@[simp]
public theorem UC2RPQ.mem_toInfUC2RPQ_iff {Var : Type u} {A : Type v} {n : ℕ} (Γ : UC2RPQ Var A n)
    (γ : C2RPQ Var A n) : γ ∈ Γ.toInfUC2RPQ ↔ γ ∈ Γ := by rfl

/-- Satisfaction of `Γ.toInfUC2RPQ` agrees with satisfaction of `Γ`. -/
public theorem UC2RPQ.toInfUC2RPQ_satisfies_iff {Var : Type u} {A : Type v} {V : Type w} {n : ℕ}
    (Γ : UC2RPQ Var A n) (G : GraphDatabase V A) (u : Fin n → V) :
    Γ.toInfUC2RPQ.Satisfies G u ↔ Γ.Satisfies G u := by rfl

/-- Containment of finite unions agrees with containment of their `InfUC2RPQ` embeddings. -/
public theorem UC2RPQ.toInfUC2RPQ_contained_iff {Var₁ : Type u₁} {Var₂ : Type u₂} {A : Type v}
    {n : ℕ} (Γ₁ : UC2RPQ Var₁ A n) (Γ₂ : UC2RPQ Var₂ A n) :
    InfUC2RPQ.Contained.{u₁, u₂, v, w} Γ₁.toInfUC2RPQ Γ₂.toInfUC2RPQ ↔
      UC2RPQ.Contained.{u₁, u₂, v, w} Γ₁ Γ₂ := by rfl

/-- Every expansion in `γ.expansions` is contained in `{γ}`. -/
public theorem C2RPQ.expansions_contained {Var : Type u} {A : Type v} {n : ℕ}
    (γ : C2RPQ Var A n) :
    InfUC2RPQ.Contained.{u, u, v, w} γ.expansions ({γ} : InfUC2RPQ Var A n) := by
  intro V _ G u ⟨ξ, hξ, hsat⟩
  exact ⟨γ, rfl, hξ.satisfies hsat⟩

end UnionsAndSemanticWidth

section EffectiveQueries

variable {Var : Type u} {A : Type v} {n : ℕ}

/-- Concrete NFA-backed representation of a `C2RPQ`, replacing each regular language atom by an
explicit `FinNFA (TwoWayLetter A)`. -/
@[ext]
public structure EffectiveC2RPQ (Var : Type u) (A : Type v) (n : ℕ) : Type (max u v) where
  /-- Distinguished `n`-tuple of output variables. -/
  outVars : Fin n → Var
  /-- Conjunction of finite-NFA-labelled two-way path atoms. -/
  atoms : List (Var × FinNFA (TwoWayLetter A) × Var)

namespace EffectiveC2RPQ

/-- Semantic denotation of an `EffectiveC2RPQ` as a `C2RPQ`, replacing each `FinNFA` by its
accepted language `M.accepts`. -/
@[expose]
public def toC2RPQ (E : EffectiveC2RPQ Var A n) : C2RPQ Var A n where
  outVars := E.outVars
  atoms := E.atoms.map fun atom ↦ (atom.1, atom.2.1.accepts, atom.2.2)

/-- Output variables of `E.toC2RPQ`. -/
@[simp]
public theorem toC2RPQ_outVars (E : EffectiveC2RPQ Var A n) :
    E.toC2RPQ.outVars = E.outVars := by rfl

/-- Atom list of `E.toC2RPQ`. -/
@[simp]
public theorem toC2RPQ_atoms (E : EffectiveC2RPQ Var A n) :
    E.toC2RPQ.atoms = E.atoms.map fun atom ↦ (atom.1, atom.2.1.accepts, atom.2.2) := by rfl

/-- Total description size of `E : EffectiveC2RPQ Var A n` over a finite alphabet `A`. -/
public def size [Fintype A] (E : EffectiveC2RPQ Var A n) : ℕ :=
  n + E.atoms.length + (E.atoms.map fun atom ↦ atom.2.1.size).sum

/-- Predicate asserting that every automaton in `E` is one-way (`FinNFA.IsOneWay`). -/
public def IsOneWay (E : EffectiveC2RPQ Var A n) : Prop := ∀ atom ∈ E.atoms, atom.2.1.IsOneWay

/-- Characterization of `EffectiveC2RPQ.IsOneWay`. -/
@[grind =]
public theorem isOneWay_iff (E : EffectiveC2RPQ Var A n) :
    E.IsOneWay ↔ ∀ atom ∈ E.atoms, atom.2.1.IsOneWay := by rfl

/-- If every `FinNFA` in `E` is one-way, then `E.toC2RPQ` is one-way (`C2RPQ.IsOneWay`). -/
public theorem IsOneWay.toC2RPQ {E : EffectiveC2RPQ Var A n} (h : E.IsOneWay) :
    E.toC2RPQ.IsOneWay := by
  intro atom hatom
  rw [toC2RPQ_atoms, List.mem_map] at hatom
  obtain ⟨eatom, heatom, rfl⟩ := hatom
  exact FinNFA.accepts_isOneWay (h eatom heatom)

end EffectiveC2RPQ

/-- Finite union of NFA-backed conjunctive two-way regular path queries (`EffectiveUC2RPQ`). -/
public abbrev EffectiveUC2RPQ (Var : Type u) (A : Type v) (n : ℕ) := List (EffectiveC2RPQ Var A n)

namespace EffectiveUC2RPQ

/-- Semantic denotation of `ℰ : EffectiveUC2RPQ Var A n` as a `UC2RPQ`. -/
@[expose]
public def toUC2RPQ (ℰ : EffectiveUC2RPQ Var A n) : UC2RPQ Var A n :=
  ℰ.map EffectiveC2RPQ.toC2RPQ

/-- Denotation of the empty effective union. -/
@[simp]
public theorem toUC2RPQ_nil :
    EffectiveUC2RPQ.toUC2RPQ ([] : EffectiveUC2RPQ Var A n) = [] := by rfl

/-- Denotation of a cons effective union. -/
@[simp]
public theorem toUC2RPQ_cons (E : EffectiveC2RPQ Var A n) (ℰ : EffectiveUC2RPQ Var A n) :
    EffectiveUC2RPQ.toUC2RPQ (E :: ℰ) = E.toC2RPQ :: EffectiveUC2RPQ.toUC2RPQ ℰ := by rfl

/-- Total description size of `ℰ : EffectiveUC2RPQ Var A n` over a finite alphabet `A`. -/
public def size [Fintype A] (ℰ : EffectiveUC2RPQ Var A n) : ℕ :=
  (ℰ.map EffectiveC2RPQ.size).sum

/-- Total number of regular path atoms across all disjuncts in `ℰ`. -/
public def numAtoms (ℰ : EffectiveUC2RPQ Var A n) : ℕ :=
  (ℰ.map fun E ↦ E.atoms.length).sum

/-- Maximum number of atoms in any single disjunct of `ℰ` (`0` if `ℰ = []`). -/
public def maxAtoms (ℰ : EffectiveUC2RPQ Var A n) : ℕ :=
  ℰ.foldr (fun E m ↦ max E.atoms.length m) 0

/-- Every disjunct `E ∈ ℰ` has at most `ℰ.maxAtoms` atoms. -/
public theorem length_atoms_le_maxAtoms {ℰ : EffectiveUC2RPQ Var A n} {E : EffectiveC2RPQ Var A n}
    (hE : E ∈ ℰ) : E.atoms.length ≤ ℰ.maxAtoms := by
  induction ℰ with
  | nil => cases hE
  | cons E₀ ℰ ih =>
    rw [maxAtoms, List.foldr_cons]
    rcases List.mem_cons.mp hE with rfl | hE
    · exact le_max_left _ _
    · exact (ih hE).trans (le_max_right _ _)

/-- Predicate asserting that every disjunct in `ℰ` is one-way (`EffectiveC2RPQ.IsOneWay`). -/
public def IsOneWay (ℰ : EffectiveUC2RPQ Var A n) : Prop := ∀ E ∈ ℰ, E.IsOneWay

/-- Characterization of `EffectiveUC2RPQ.IsOneWay`. -/
@[grind =]
public theorem isOneWay_iff (ℰ : EffectiveUC2RPQ Var A n) :
    ℰ.IsOneWay ↔ ∀ E ∈ ℰ, E.IsOneWay := by rfl

/-- If `ℰ : EffectiveUC2RPQ` is one-way, then `ℰ.toUC2RPQ` is one-way (`UC2RPQ.IsOneWay`). -/
public theorem IsOneWay.toUC2RPQ {ℰ : EffectiveUC2RPQ Var A n} (h : ℰ.IsOneWay) :
    ℰ.toUC2RPQ.IsOneWay := by
  intro γ hγ
  rw [EffectiveUC2RPQ.toUC2RPQ, List.mem_map] at hγ
  obtain ⟨E, hE, rfl⟩ := hγ
  exact (h E hE).toC2RPQ

end EffectiveUC2RPQ

end EffectiveQueries

end PaperLib.ModelTheory
