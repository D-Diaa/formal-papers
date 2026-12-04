module

public import PaperLib.ModelTheory.FiniteModelTheory.RegularPathQuery
public import PaperLib.ModelTheory.FiniteModelTheory.RegularPathQuery.Examples

/-!
# Query Connectivity, Directed Acyclicity, Cores, Maximal Expansions, and Finite Redundancy

This module develops structural and semantic redundancy notions for conjunctive two-way regular
path queries (`C2RPQ`) and finite unions (`UC2RPQ`) over edge-labelled graph databases, all
proved under standard Lean axioms:

1. **Connectivity (`IsPreconnected`, `IsConnected`)**: underlying simple-graph connectivity and
   nonempty variable support.
2. **Syntactic directed acyclicity and epsilon-freeness (`DirectedAdj`, `IsDirectedAcyclic`,
   `IsEpsilonFree`)**: syntactic source-to-target atom orientation, monotonicity under
   subqueries, and strict-order certificates.
3. **Query cores (`IsCore`)**: bijectivity and atom surjectivity of endomorphisms.
4. **Maximal expansions and finite redundancy (`IsMaximalExpansion`, `C2RPQ.IsFinitelyRedundant`,
   `UC2RPQ.IsFinitelyRedundant`)**: maximal lifted self-expansions over `Var ⊕ ℕ` and finite
   redundancy characterizations of conjunctive queries and finite unions thereof.
5. **Counterexample queries (`nonCoreTwoBranchQuery`, `selfLoopPlusQuery`)**: non-core tree
   queries, cyclic connected cores (`triangleQuery`), and non-finitely-redundant cyclic cores
   lacking maximal expansions.

## Main definitions

* `PaperLib.ModelTheory.C2RPQ.IsPreconnected`, `PaperLib.ModelTheory.C2RPQ.IsConnected`:
  connectivity of the underlying simple graph of a `C2RPQ`.
* `PaperLib.ModelTheory.C2RPQ.DirectedAdj`, `PaperLib.ModelTheory.C2RPQ.IsDirectedAcyclic`,
  `PaperLib.ModelTheory.C2RPQ.IsEpsilonFree`: syntactic directed atom adjacency, directed
  acyclicity, and epsilon-freeness.
* `PaperLib.ModelTheory.C2RPQ.IsCore`: endomorphism-injective query cores.
* `PaperLib.ModelTheory.C2RPQ.IsMaximalExpansion`: maximal lifted expansions over `Var ⊕ ℕ`
  under containment.
* `PaperLib.ModelTheory.C2RPQ.IsFinitelyRedundant`,
  `PaperLib.ModelTheory.UC2RPQ.IsFinitelyRedundant`: finite redundancy for `C2RPQ` and `UC2RPQ`.
* `PaperLib.ModelTheory.C2RPQ.nonCoreTwoBranchQuery`,
  `PaperLib.ModelTheory.C2RPQ.selfLoopPlusQuery`: concrete counterexample queries.

## Main results

* `PaperLib.ModelTheory.C2RPQ.isConnected_iff_isPreconnected_and_nonempty`: characterization of
  connected queries by preconnectivity and nonempty variable support.
* `PaperLib.ModelTheory.C2RPQ.IsDirectedAcyclic.of_isSubquery`,
  `PaperLib.ModelTheory.C2RPQ.IsDirectedAcyclic.of_strictOrder`,
  `PaperLib.ModelTheory.C2RPQ.IsEpsilonFree.of_isSubquery`,
  `PaperLib.ModelTheory.C2RPQ.IsConjunctiveQuery.isEpsilonFree`: subquery monotonicity,
  strict-order criterion for directed acyclicity, and epsilon-freeness results.
* `PaperLib.ModelTheory.C2RPQ.isCore_iff_bijOn`, `PaperLib.ModelTheory.C2RPQ.isCore_iff_surjOn`,
  `PaperLib.ModelTheory.C2RPQ.IsCore.atom_surjective`: finite-core characterizations.
* `PaperLib.ModelTheory.C2RPQ.IsConjunctiveQuery.isMaximalExpansion_self`,
  `PaperLib.ModelTheory.C2RPQ.IsConjunctiveQuery.isFinitelyRedundant`,
  `PaperLib.ModelTheory.UC2RPQ.isFinitelyRedundant_iff_forall_mem`: maximal expansions and finite
  redundancy of conjunctive queries and finite unions.
* `PaperLib.ModelTheory.C2RPQ.triangleQuery_isConnected`,
  `PaperLib.ModelTheory.C2RPQ.triangleQuery_isCore`,
  `PaperLib.ModelTheory.C2RPQ.triangleQuery_not_isDirectedAcyclic`,
  `PaperLib.ModelTheory.C2RPQ.nonCoreTwoBranchQuery_not_isCore`,
  `PaperLib.ModelTheory.C2RPQ.selfLoopPlusQuery_not_isFinitelyRedundant`,
  `PaperLib.ModelTheory.C2RPQ.selfLoopPlusQuery_no_maximalExpansion`: separation results.

## References

* P. Hell and J. Nešetřil, *The core of a graph*, Discrete Math. **109** (1992), 117–126,
  doi:10.1016/0012-365x(92)90282-k.
* S. Abiteboul, R. Hull, and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  ISBN 0-201-53771-0.
* L. Libkin, *Elements of Finite Model Theory*, Texts in Theoretical Computer Science, Springer,
  2004, doi:10.1007/978-3-662-07003-1.
* P. Barceló, M. Romero, and M. Y. Vardi, *Semantic acyclicity on graph databases*, SIAM J.
  Comput. **45** (2016), no. 4, 1339–1376, doi:10.1137/15M1034714.
* P. Barceló, D. Figueira, and M. Romero, *Boundedness of conjunctive regular path queries*,
  ICALP 2019, LIPIcs **132**, Art. 104, doi:10.4230/lipics.icalp.2019.104.
* R. Diestel, *Graph Theory*, 6th ed., Graduate Texts in Mathematics **173**, Springer, 2025,
  doi:10.1007/978-3-662-70107-2.
-/

public section

open ModelTheory

namespace PaperLib.ModelTheory

universe u u₁ u₂ v w

namespace C2RPQ

section ConnectivityAndRedundancy

variable {Var : Type u} {A : Type v} {n : ℕ}

/-- A query `γ : C2RPQ Var A n` is *preconnected* if its underlying simple graph
`γ.toMultigraph.toSimpleGraph` is preconnected. -/
def IsPreconnected (γ : C2RPQ Var A n) : Prop := γ.toMultigraph.toSimpleGraph.Preconnected

/-- Definitional unfolding of `PaperLib.ModelTheory.C2RPQ.IsPreconnected`. -/
theorem isPreconnected_def (γ : C2RPQ Var A n) :
    IsPreconnected γ = γ.toMultigraph.toSimpleGraph.Preconnected := by rfl

@[simp, grind =]
theorem isPreconnected_iff (γ : C2RPQ Var A n) :
    IsPreconnected γ ↔ γ.toMultigraph.toSimpleGraph.Preconnected := by rfl

/-- A query `γ : C2RPQ Var A n` is *connected* if its underlying simple graph
`γ.toMultigraph.toSimpleGraph` is connected. -/
def IsConnected (γ : C2RPQ Var A n) : Prop := γ.toMultigraph.toSimpleGraph.Connected

/-- Definitional unfolding of `PaperLib.ModelTheory.C2RPQ.IsConnected`. -/
theorem isConnected_def (γ : C2RPQ Var A n) :
    IsConnected γ = γ.toMultigraph.toSimpleGraph.Connected := by rfl

@[simp, grind =]
theorem isConnected_iff (γ : C2RPQ Var A n) :
    IsConnected γ ↔ γ.toMultigraph.toSimpleGraph.Connected := by rfl

/-- Every connected query is preconnected. -/
theorem IsConnected.isPreconnected {γ : C2RPQ Var A n} (h : IsConnected γ) :
    IsPreconnected γ := h.preconnected

/-- Every connected query has nonempty variable support `γ.vars`. -/
theorem IsConnected.nonempty_vars {γ : C2RPQ Var A n} (h : IsConnected γ) :
    γ.vars.Nonempty := let ⟨x⟩ := h.nonempty; ⟨x.1, x.2⟩

/-- A query `γ` is connected iff it is preconnected and has at least one variable in `γ.vars`. -/
theorem isConnected_iff_isPreconnected_and_nonempty (γ : C2RPQ Var A n) :
    IsConnected γ ↔ IsPreconnected γ ∧ γ.vars.Nonempty := by
  rw [isConnected_iff, isPreconnected_iff, SimpleGraph.connected_iff]
  exact ⟨fun ⟨hp, ⟨x⟩⟩ ↦ ⟨hp, x.1, x.2⟩, fun ⟨hp, x, hx⟩ ↦ ⟨hp, ⟨⟨x, hx⟩⟩⟩⟩

/-- Syntactic directed atom adjacency on `Var` induced by `γ.atoms`: `DirectedAdj γ x y` holds
iff some atom `(x, L, y)` appears in `γ.atoms`. This refers strictly to the syntactic atom
orientation from source `atom.1` to target `atom.2.2`, rather than the two-way letter traversal
direction (`fwd`/`bwd`) inside `L`. -/
def DirectedAdj (γ : C2RPQ Var A n) (x y : Var) : Prop :=
  ∃ atom ∈ γ.atoms, atom.1 = x ∧ atom.2.2 = y

/-- Definitional unfolding of `PaperLib.ModelTheory.C2RPQ.DirectedAdj`. -/
theorem directedAdj_def (γ : C2RPQ Var A n) (x y : Var) :
    DirectedAdj γ x y = ∃ atom ∈ γ.atoms, atom.1 = x ∧ atom.2.2 = y := by rfl

/-- Characterization of `DirectedAdj`. -/
theorem directedAdj_iff (γ : C2RPQ Var A n) (x y : Var) :
    DirectedAdj γ x y ↔ ∃ atom ∈ γ.atoms, atom.1 = x ∧ atom.2.2 = y := by rfl

/-- `γ` is *syntactically directed-acyclic* if the transitive closure of the syntactic atom
adjacency relation `DirectedAdj γ` is irreflexive. This property depends only on the syntactic
source-to-target orientation `(atom.1, atom.2.2)` of atoms in `γ.atoms` (rather than two-way
letter direction inside atom languages) and does not require `IsEpsilonFree`. -/
def IsDirectedAcyclic (γ : C2RPQ Var A n) : Prop :=
  ∀ x : Var, ¬ Relation.TransGen (DirectedAdj γ) x x

/-- Definitional unfolding of `PaperLib.ModelTheory.C2RPQ.IsDirectedAcyclic`. -/
theorem isDirectedAcyclic_def (γ : C2RPQ Var A n) :
    IsDirectedAcyclic γ = ∀ x : Var, ¬ Relation.TransGen (DirectedAdj γ) x x := by rfl

/-- Characterization of `IsDirectedAcyclic`. -/
theorem isDirectedAcyclic_iff (γ : C2RPQ Var A n) :
    IsDirectedAcyclic γ ↔ ∀ x : Var, ¬ Relation.TransGen (DirectedAdj γ) x x := by rfl

/-- Any directed-acyclic query has no self-loop atoms `(x, L, x)`. -/
theorem IsDirectedAcyclic.not_directedAdj_self {γ : C2RPQ Var A n}
    (h : IsDirectedAcyclic γ) (x : Var) : ¬ DirectedAdj γ x x :=
  fun hself ↦ h x (Relation.TransGen.single hself)

/-- Any subquery of a directed-acyclic query is also directed-acyclic. -/
theorem IsDirectedAcyclic.of_isSubquery {γ' γ : C2RPQ Var A n} (hsub : γ'.IsSubquery γ)
    (h : IsDirectedAcyclic γ) : IsDirectedAcyclic γ' := by
  intro x hx; have hsub' := (isSubquery_iff γ' γ).mp hsub
  have hmono : ∀ {a b : Var}, Relation.TransGen (DirectedAdj γ') a b →
      Relation.TransGen (DirectedAdj γ) a b := by
    intro a b hab; induction hab with
    | single h1 => obtain ⟨atom, ha, h₁, h₂⟩ := h1; exact .single ⟨atom, hsub'.2 atom ha, h₁, h₂⟩
    | tail _ hbc ih =>
      obtain ⟨atom, ha, h₁, h₂⟩ := hbc; exact ih.tail ⟨atom, hsub'.2 atom ha, h₁, h₂⟩
  exact h x (hmono hx)

/-- A strictly increasing valuation `φ : Var → ℕ` along every atom certifies `IsDirectedAcyclic`. -/
theorem IsDirectedAcyclic.of_strictOrder {γ : C2RPQ Var A n} (φ : Var → ℕ)
    (hφ : ∀ atom ∈ γ.atoms, φ atom.1 < φ atom.2.2) : IsDirectedAcyclic γ := by
  intro x hx
  have hlt : ∀ {a b : Var}, Relation.TransGen (DirectedAdj γ) a b → φ a < φ b := by
    intro a b hab; induction hab with
    | single hadj => obtain ⟨atom, hatom, rfl, rfl⟩ := hadj; exact hφ atom hatom
    | tail _ hbc ih => obtain ⟨atom, hatom, rfl, rfl⟩ := hbc; exact ih.trans (hφ atom hatom)
  exact Nat.lt_irrefl (φ x) (hlt hx)

/-- `γ` is *epsilon-free* if no atom language of `γ` contains the empty word `[]`. -/
def IsEpsilonFree (γ : C2RPQ Var A n) : Prop :=
  ∀ atom ∈ γ.atoms, ([] : List (TwoWayLetter A)) ∉ atom.2.1

/-- Definitional unfolding of `PaperLib.ModelTheory.C2RPQ.IsEpsilonFree`. -/
theorem isEpsilonFree_def (γ : C2RPQ Var A n) :
    IsEpsilonFree γ = ∀ atom ∈ γ.atoms, ([] : List (TwoWayLetter A)) ∉ atom.2.1 := by rfl

/-- Characterization of `IsEpsilonFree`. -/
theorem isEpsilonFree_iff (γ : C2RPQ Var A n) :
    IsEpsilonFree γ ↔ ∀ atom ∈ γ.atoms, ([] : List (TwoWayLetter A)) ∉ atom.2.1 := by rfl

/-- Any subquery of an epsilon-free query is epsilon-free. -/
theorem IsEpsilonFree.of_isSubquery {γ' γ : C2RPQ Var A n} (hsub : γ'.IsSubquery γ)
    (h : IsEpsilonFree γ) : IsEpsilonFree γ' :=
  fun atom ha ↦ h atom (((isSubquery_iff γ' γ).mp hsub).2 atom ha)

/-- Every two-way conjunctive query is epsilon-free. -/
theorem IsConjunctiveQuery.isEpsilonFree {γ : C2RPQ Var A n} (hcq : γ.IsConjunctiveQuery) :
    IsEpsilonFree γ := fun atom ha hnil ↦ by
  obtain ⟨c, hc⟩ := (isConjunctiveQuery_iff γ).mp hcq atom ha
  rw [hc] at hnil; exact List.cons_ne_nil c [] hnil.symm

/-- `γ` is a *core* if every endomorphism `h : γ.Hom γ` is injective on `γ.vars`. -/
def IsCore (γ : C2RPQ Var A n) : Prop := ∀ h : γ.Hom γ, Set.InjOn h γ.vars

/-- Definitional unfolding of `PaperLib.ModelTheory.C2RPQ.IsCore`. -/
theorem isCore_def (γ : C2RPQ Var A n) :
    IsCore γ = ∀ h : γ.Hom γ, Set.InjOn h γ.vars := by rfl

/-- Characterization of `IsCore`. -/
theorem isCore_iff (γ : C2RPQ Var A n) :
    IsCore γ ↔ ∀ h : γ.Hom γ, Set.InjOn h γ.vars := by rfl

private lemma hom_mem_vars {Var₁ : Type u₁} {Var₂ : Type u₂}
    {γ₁ : C2RPQ Var₁ A n} {γ₂ : C2RPQ Var₂ A n} (f : γ₁.Hom γ₂)
    {x : Var₁} (hx : x ∈ γ₁.vars) : f x ∈ γ₂.vars := by
  rw [mem_vars_iff] at hx
  rcases hx with ⟨i, rfl⟩ | ⟨atom, hatom, rfl | rfl⟩
  · have hout := f.map_outVars i; change f (γ₁.outVars i) = γ₂.outVars i at hout
    rw [hout]; exact γ₂.outVars_mem_vars i
  · exact γ₂.fst_mem_vars (f.map_atoms atom hatom)
  · exact γ₂.snd_mem_vars (f.map_atoms atom hatom)

/-- Characterization of `PaperLib.ModelTheory.C2RPQ.IsCore` by bijectivity on occurring
variables. -/
theorem isCore_iff_bijOn (γ : C2RPQ Var A n) :
    IsCore γ ↔ ∀ h : γ.Hom γ, Set.BijOn h γ.vars γ.vars := by
  refine ⟨fun hcore h ↦ ?_, fun hbij h ↦ (hbij h).injOn⟩
  let g : {x : Var // x ∈ γ.vars} → {x : Var // x ∈ γ.vars} :=
    fun v ↦ ⟨h v.1, hom_mem_vars h v.2⟩
  have hinj : Function.Injective g := fun x y hxy ↦
    Subtype.ext (hcore h x.2 y.2 (congrArg Subtype.val hxy))
  have : Finite {x : Var // x ∈ γ.vars} := γ.finite_vars.to_subtype
  have hsurj : Function.Surjective g := Finite.injective_iff_surjective.mp hinj
  exact ⟨fun x hx ↦ hom_mem_vars h hx, hcore h,
    fun y hy ↦ let ⟨⟨x, hx⟩, hxy⟩ := hsurj ⟨y, hy⟩; ⟨x, hx, congrArg Subtype.val hxy⟩⟩

/-- Characterization of `PaperLib.ModelTheory.C2RPQ.IsCore` by surjectivity onto `γ.vars`. -/
theorem isCore_iff_surjOn (γ : C2RPQ Var A n) :
    IsCore γ ↔ ∀ h : γ.Hom γ, Set.SurjOn h γ.vars γ.vars := by
  rw [isCore_iff_bijOn]
  refine ⟨fun hbij h ↦ (hbij h).surjOn, fun hsurj h ↦ ?_⟩
  let g : {x : Var // x ∈ γ.vars} → {x : Var // x ∈ γ.vars} :=
    fun v ↦ ⟨h v.1, hom_mem_vars h v.2⟩
  have : Finite {x : Var // x ∈ γ.vars} := γ.finite_vars.to_subtype
  have hsur : Function.Surjective g := fun ⟨y, hy⟩ ↦
    let ⟨x, hx, hxy⟩ := hsurj h hy; ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hinj : Function.Injective g := Finite.injective_iff_surjective.mpr hsur
  exact ⟨fun x hx ↦ hom_mem_vars h hx, fun x hx y hy hxy ↦
    congrArg Subtype.val (hinj (Subtype.ext hxy : g ⟨x, hx⟩ = g ⟨y, hy⟩)), hsurj h⟩

/-- Every endomorphism of a core maps `γ.atoms` surjectively onto itself. -/
theorem IsCore.atom_surjective {γ : C2RPQ Var A n} (hcore : IsCore γ) (h : γ.Hom γ) :
    ∀ atom₂ ∈ γ.atoms, ∃ atom₁ ∈ γ.atoms, (h atom₁.1, atom₁.2.1, h atom₁.2.2) = atom₂ := by
  let S := {atom | atom ∈ γ.atoms}
  let g : S → S := fun ⟨a, ha⟩ ↦ ⟨(h a.1, a.2.1, h a.2.2), h.map_atoms a ha⟩
  have hinj : Function.Injective g := by
    rintro ⟨⟨x₁, L₁, y₁⟩, h₁⟩ ⟨⟨x₂, L₂, y₂⟩, h₂⟩ heq
    exact Subtype.ext (Prod.ext (hcore h (γ.fst_mem_vars h₁) (γ.fst_mem_vars h₂)
      (congrArg (fun p ↦ p.1.1) heq)) (Prod.ext (congrArg (fun p ↦ p.1.2.1) heq)
        (hcore h (γ.snd_mem_vars h₁) (γ.snd_mem_vars h₂) (congrArg (fun p ↦ p.1.2.2) heq))))
  have : Finite S := (List.finite_toSet γ.atoms).to_subtype
  intro atom₂ hatom₂
  obtain ⟨⟨atom₁, hatom₁⟩, heq⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨atom₂, hatom₂⟩
  exact ⟨atom₁, hatom₁, congrArg Subtype.val heq⟩

/-- `ξ : C2RPQ (Var ⊕ ℕ) A n` is a *maximal expansion* of `γ : C2RPQ Var A n` (over `V : Type w`)
if `ξ ∈ (γ.mapVars (Sum.inl : Var → Var ⊕ ℕ)).expansions` and every expansion
`ξ' ∈ (γ.mapVars (Sum.inl : Var → Var ⊕ ℕ)).expansions` containing `ξ` (`Contained ξ ξ'`) is
contained in `ξ` (and hence semantically equivalent to `ξ`). Lifting along `Sum.inl` into
`Var ⊕ ℕ` supplies infinitely many fresh intermediate variables even when `Var` is finite. -/
def IsMaximalExpansion.{u', v', w'} {Var : Type u'} {A : Type v'} {n : ℕ}
    (ξ : C2RPQ (Var ⊕ ℕ) A n) (γ : C2RPQ Var A n) : Prop :=
  ξ ∈ (γ.mapVars (Sum.inl : Var → Var ⊕ ℕ)).expansions ∧
    ∀ ξ' ∈ (γ.mapVars (Sum.inl : Var → Var ⊕ ℕ)).expansions,
      Contained.{u', u', v', w'} ξ ξ' → Contained.{u', u', v', w'} ξ' ξ

/-- Definitional unfolding of `PaperLib.ModelTheory.C2RPQ.IsMaximalExpansion`. -/
theorem isMaximalExpansion_def (ξ : C2RPQ (Var ⊕ ℕ) A n) (γ : C2RPQ Var A n) :
    IsMaximalExpansion.{u, v, w} ξ γ =
      (ξ ∈ (γ.mapVars (Sum.inl : Var → Var ⊕ ℕ)).expansions ∧
        ∀ ξ' ∈ (γ.mapVars (Sum.inl : Var → Var ⊕ ℕ)).expansions,
          Contained.{u, u, v, w} ξ ξ' → Contained.{u, u, v, w} ξ' ξ) := by rfl

/-- Characterization of `IsMaximalExpansion`. -/
theorem isMaximalExpansion_iff (ξ : C2RPQ (Var ⊕ ℕ) A n) (γ : C2RPQ Var A n) :
    IsMaximalExpansion.{u, v, w} ξ γ ↔
      ξ ∈ (γ.mapVars (Sum.inl : Var → Var ⊕ ℕ)).expansions ∧
        ∀ ξ' ∈ (γ.mapVars (Sum.inl : Var → Var ⊕ ℕ)).expansions,
          Contained.{u, u, v, w} ξ ξ' → Contained.{u, u, v, w} ξ' ξ := by rfl

/-- Extract `ξ.IsExpansion (γ.mapVars Sum.inl)` from `IsMaximalExpansion`. -/
theorem IsMaximalExpansion.isExpansion {ξ : C2RPQ (Var ⊕ ℕ) A n} {γ : C2RPQ Var A n}
    (h : IsMaximalExpansion.{u, v, w} ξ γ) :
    ξ.IsExpansion (γ.mapVars (Sum.inl : Var → Var ⊕ ℕ)) :=
  (mem_expansions_iff _ ξ).mp h.1

/-- Any maximal expansion `ξ` of `γ` is semantically contained in `γ`. -/
theorem IsMaximalExpansion.contained {ξ : C2RPQ (Var ⊕ ℕ) A n} {γ : C2RPQ Var A n}
    (h : IsMaximalExpansion.{u, v, w} ξ γ) : Contained.{u, u, v, w} ξ γ :=
  h.isExpansion.contained.trans ((semEquiv_iff _ _).mp (mapVars_inl_semEquiv γ)).2

/-- Any expansion `ξ'` containing a maximal expansion `ξ` is semantically equivalent to `ξ`. -/
theorem IsMaximalExpansion.semEquiv_of_contained {ξ ξ' : C2RPQ (Var ⊕ ℕ) A n}
    {γ : C2RPQ Var A n} (hmax : IsMaximalExpansion.{u, v, w} ξ γ)
    (hξ' : ξ' ∈ (γ.mapVars (Sum.inl : Var → Var ⊕ ℕ)).expansions)
    (hsub : Contained.{u, u, v, w} ξ ξ') : SemEquiv.{u, u, v, w} ξ ξ' :=
  (semEquiv_iff ξ ξ').mpr ⟨hsub, hmax.2 ξ' hξ' hsub⟩

private lemma wordChain_singleton_eq {x y : Var} {c : TwoWayLetter A}
    {chain : List (Var × Language (TwoWayLetter A) × Var)}
    (hw : WordChain x [c] y chain) : chain = [(x, {[c]}, y)] := by
  cases hw with | cons rest => cases rest with | nil => rfl

private lemma eq_of_isConjunctiveQuery_of_isExpansion {γ ξ' : C2RPQ Var A n}
    (hcq : γ.IsConjunctiveQuery) (hξ' : ξ'.IsExpansion γ) : ξ' = γ := by
  obtain ⟨hout, chains, hatoms, _, _, hforall⟩ := (isExpansion_iff ξ' γ).mp hξ'
  have hmap_eq : ∀ (l₁ : List (Var × Language (TwoWayLetter A) × Var))
      (l₂ : List (List (Var × Language (TwoWayLetter A) × Var))),
      (∀ atom ∈ l₁, ∃ c : TwoWayLetter A, atom.2.1 = {[c]}) →
      List.Forall₂ (fun atom chain ↦ ∃ w ∈ atom.2.1, WordChain atom.1 w atom.2.2 chain) l₁ l₂ →
      l₂ = l₁.map fun a ↦ [a] := by
    intro l₁ l₂ hl₁ hfa; induction hfa with
    | nil => rfl
    | @cons atom chain _ _ hrel _ ih =>
      rcases atom with ⟨x, L, y⟩; obtain ⟨c, hc⟩ := hl₁ (x, L, y) List.mem_cons_self
      obtain ⟨w, hw, hwc⟩ := hrel; dsimp only at hc hw; rw [hc] at hw
      change w = [c] at hw; subst hw; rw [wordChain_singleton_eq hwc]
      rw [show (x, {[c]}, y) = (x, L, y) by rw [← hc]]
      exact congrArg ([(x, L, y)] :: ·) (ih fun a ha ↦ hl₁ a (List.mem_cons_of_mem _ ha))
  have hflat : ∀ l : List (Var × Language (TwoWayLetter A) × Var),
      (l.map fun a ↦ [a]).flatten = l := fun l ↦ by
    induction l with | nil => rfl | cons _ _ ih => simp [ih]
  exact C2RPQ.ext (funext fun i ↦ congrFun hout i)
    (by rw [hatoms, hmap_eq γ.atoms chains ((isConjunctiveQuery_iff γ).mp hcq) hforall, hflat])

private lemma isConjunctiveQuery_mapVars_inl {γ : C2RPQ Var A n}
    (hcq : γ.IsConjunctiveQuery) : (γ.mapVars (Sum.inl : Var → Var ⊕ ℕ)).IsConjunctiveQuery := by
  rw [isConjunctiveQuery_iff]; intro atom ha; rw [mapVars_atoms, List.mem_map] at ha
  obtain ⟨a, ha, rfl⟩ := ha; exact (isConjunctiveQuery_iff γ).mp hcq a ha

/-- Every two-way conjunctive query `γ` lifted via `Sum.inl` is its own unique expansion in
`Var ⊕ ℕ`, and hence a maximal expansion of `γ`. -/
theorem IsConjunctiveQuery.isMaximalExpansion_self {γ : C2RPQ Var A n}
    (hcq : γ.IsConjunctiveQuery) :
    IsMaximalExpansion.{u, v, w} (γ.mapVars (Sum.inl : Var → Var ⊕ ℕ)) γ := by
  have hcq' := isConjunctiveQuery_mapVars_inl hcq
  refine ⟨(mem_expansions_iff _ _).mpr (IsExpansion.self_of_isConjunctiveQuery hcq'),
    fun ξ' hξ' _ ↦ ?_⟩
  rw [eq_of_isConjunctiveQuery_of_isExpansion hcq' ((mem_expansions_iff _ ξ').mp hξ')]
  exact Contained.refl _

/-- `γ : C2RPQ Var A n` is *finitely redundant* (over `V : Type w`) if there is no infinite
strictly ascending containment chain among expansions of `γ.mapVars Sum.inl`. -/
def IsFinitelyRedundant.{u', v', w'} {Var : Type u'} {A : Type v'} {n : ℕ}
    (γ : C2RPQ Var A n) : Prop :=
  ¬ ∃ f : ℕ → C2RPQ (Var ⊕ ℕ) A n,
      (∀ i, f i ∈ (γ.mapVars (Sum.inl : Var → Var ⊕ ℕ)).expansions) ∧
      ∀ i, Contained.{u', u', v', w'} (f i) (f (i + 1)) ∧
        ¬ Contained.{u', u', v', w'} (f (i + 1)) (f i)

/-- Definitional unfolding of `PaperLib.ModelTheory.C2RPQ.IsFinitelyRedundant`. -/
theorem isFinitelyRedundant_def (γ : C2RPQ Var A n) :
    IsFinitelyRedundant.{u, v, w} γ =
      ¬ ∃ f : ℕ → C2RPQ (Var ⊕ ℕ) A n,
          (∀ i, f i ∈ (γ.mapVars (Sum.inl : Var → Var ⊕ ℕ)).expansions) ∧
          ∀ i, Contained.{u, u, v, w} (f i) (f (i + 1)) ∧
            ¬ Contained.{u, u, v, w} (f (i + 1)) (f i) := by rfl

/-- Characterization of `PaperLib.ModelTheory.C2RPQ.IsFinitelyRedundant`. -/
theorem isFinitelyRedundant_iff (γ : C2RPQ Var A n) :
    IsFinitelyRedundant.{u, v, w} γ ↔
      ¬ ∃ f : ℕ → C2RPQ (Var ⊕ ℕ) A n,
          (∀ i, f i ∈ (γ.mapVars (Sum.inl : Var → Var ⊕ ℕ)).expansions) ∧
          ∀ i, Contained.{u, u, v, w} (f i) (f (i + 1)) ∧
            ¬ Contained.{u, u, v, w} (f (i + 1)) (f i) := by rfl

/-- Every two-way conjunctive query `γ` is finitely redundant. -/
theorem IsConjunctiveQuery.isFinitelyRedundant {γ : C2RPQ Var A n}
    (hcq : γ.IsConjunctiveQuery) : IsFinitelyRedundant.{u, v, w} γ := by
  rintro ⟨f, hf_exp, hf_chain⟩
  have hcq' := isConjunctiveQuery_mapVars_inl hcq
  have h0 := eq_of_isConjunctiveQuery_of_isExpansion hcq' ((mem_expansions_iff _ _).mp (hf_exp 0))
  have h1 := eq_of_isConjunctiveQuery_of_isExpansion hcq' ((mem_expansions_iff _ _).mp (hf_exp 1))
  exact (hf_chain 0).2 (h0 ▸ h1 ▸ Contained.refl _)

end ConnectivityAndRedundancy

end C2RPQ

namespace UC2RPQ

variable {Var : Type u} {A : Type v} {n : ℕ}

/-- A finite union `Γ : UC2RPQ Var A n` is *finitely redundant* (over `V : Type w`) if there is no
infinite strictly ascending containment chain among expansions of disjuncts `γ.mapVars Sum.inl`
(`γ ∈ Γ`). -/
def IsFinitelyRedundant.{u', v', w'} {Var : Type u'} {A : Type v'} {n : ℕ}
    (Γ : UC2RPQ Var A n) : Prop :=
  ¬ ∃ f : ℕ → C2RPQ (Var ⊕ ℕ) A n,
      (∀ i, ∃ γ ∈ Γ, f i ∈ (γ.mapVars (Sum.inl : Var → Var ⊕ ℕ)).expansions) ∧
      ∀ i, C2RPQ.Contained.{u', u', v', w'} (f i) (f (i + 1)) ∧
        ¬ C2RPQ.Contained.{u', u', v', w'} (f (i + 1)) (f i)

/-- Definitional unfolding of `PaperLib.ModelTheory.UC2RPQ.IsFinitelyRedundant`. -/
theorem isFinitelyRedundant_def (Γ : UC2RPQ Var A n) :
    IsFinitelyRedundant.{u, v, w} Γ =
      ¬ ∃ f : ℕ → C2RPQ (Var ⊕ ℕ) A n,
          (∀ i, ∃ γ ∈ Γ, f i ∈ (γ.mapVars (Sum.inl : Var → Var ⊕ ℕ)).expansions) ∧
          ∀ i, C2RPQ.Contained.{u, u, v, w} (f i) (f (i + 1)) ∧
            ¬ C2RPQ.Contained.{u, u, v, w} (f (i + 1)) (f i) := by rfl

/-- Characterization of `PaperLib.ModelTheory.UC2RPQ.IsFinitelyRedundant`. -/
theorem isFinitelyRedundant_iff (Γ : UC2RPQ Var A n) :
    IsFinitelyRedundant.{u, v, w} Γ ↔
      ¬ ∃ f : ℕ → C2RPQ (Var ⊕ ℕ) A n,
          (∀ i, ∃ γ ∈ Γ, f i ∈ (γ.mapVars (Sum.inl : Var → Var ⊕ ℕ)).expansions) ∧
          ∀ i, C2RPQ.Contained.{u, u, v, w} (f i) (f (i + 1)) ∧
            ¬ C2RPQ.Contained.{u, u, v, w} (f (i + 1)) (f i) := by rfl

/-- A singleton union `[γ]` is finitely redundant iff `γ` is finitely redundant. -/
theorem isFinitelyRedundant_singleton_iff (γ : C2RPQ Var A n) :
    IsFinitelyRedundant.{u, v, w} [γ] ↔ C2RPQ.IsFinitelyRedundant.{u, v, w} γ := by
  simp only [isFinitelyRedundant_iff, C2RPQ.isFinitelyRedundant_iff, List.mem_singleton,
    exists_eq_left]

/-- If every disjunct `γ ∈ Γ` is finitely redundant, then `Γ` is finitely redundant. -/
theorem IsFinitelyRedundant.of_forall_mem {Γ : UC2RPQ Var A n}
    (h : ∀ γ ∈ Γ, C2RPQ.IsFinitelyRedundant.{u, v, w} γ) :
    IsFinitelyRedundant.{u, v, w} Γ := by
  classical
  rintro ⟨f, hf_exp, hf_chain⟩
  have hmono : ∀ ⦃a b : ℕ⦄, a ≤ b → C2RPQ.Contained.{u, u, v, w} (f a) (f b) := by
    intro a b hab; induction hab with
    | refl => exact C2RPQ.Contained.refl _
    | step _ ih => exact ih.trans (hf_chain _).1
  have hstrict : ∀ ⦃a b : ℕ⦄, a < b → ¬ C2RPQ.Contained.{u, u, v, w} (f b) (f a) :=
    fun {_ _} hab hba ↦ (hf_chain _).2 ((hmono hab).trans hba)
  let c : ℕ → {γ // γ ∈ Γ} := fun i ↦
    ⟨Classical.choose (hf_exp i), (Classical.choose_spec (hf_exp i)).1⟩
  have : Finite {γ // γ ∈ Γ} := (List.finite_toSet Γ).to_subtype
  obtain ⟨⟨γ, hγ⟩, hinf⟩ := Finite.exists_infinite_fiber c
  have hex : ∀ N : ℕ, ∃ i, N < i ∧ c i = ⟨γ, hγ⟩ := fun N ↦ by
    obtain ⟨i, hi, hlt⟩ := (Set.infinite_coe_iff.mp hinf).exists_gt N; exact ⟨i, hlt, hi⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0)) fun _ prev ↦ Classical.choose (hex prev)
  have hφ_mem : ∀ k, c (φ k) = ⟨γ, hγ⟩ := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hex 0)).2
    | succ k => exact (Classical.choose_spec (hex (φ k))).2
  have hφ_lt : ∀ k, φ k < φ (k + 1) := fun k ↦ (Classical.choose_spec (hex (φ k))).1
  refine h γ hγ ⟨fun k ↦ f (φ k), fun k ↦ ?_, fun k ↦
    ⟨hmono (Nat.le_of_lt (hφ_lt k)), hstrict (hφ_lt k)⟩⟩
  have hspec := (Classical.choose_spec (hf_exp (φ k))).2
  rwa [show Classical.choose (hf_exp (φ k)) = γ from congrArg Subtype.val (hφ_mem k)] at hspec

/-- A finite union `Γ : UC2RPQ Var A n` is finitely redundant iff every disjunct `γ ∈ Γ` is
finitely redundant. -/
theorem isFinitelyRedundant_iff_forall_mem (Γ : UC2RPQ Var A n) :
    IsFinitelyRedundant.{u, v, w} Γ ↔ ∀ γ ∈ Γ, C2RPQ.IsFinitelyRedundant.{u, v, w} γ := by
  refine ⟨fun hΓ γ hγ ⟨f, hf_exp, hf_chain⟩ ↦ ?_, IsFinitelyRedundant.of_forall_mem⟩
  exact hΓ ⟨f, fun i ↦ ⟨γ, hγ, hf_exp i⟩, hf_chain⟩

end UC2RPQ

section Counterexamples

namespace C2RPQ

private lemma coauth_atoms :
    coauthorChainQuery.atoms =
      [(0, {[TwoWayLetter.fwd .adv]}, 1), (1, {[TwoWayLetter.fwd .coauth]}, 2)] := rfl

private lemma coauth_vars_0 : (0 : Fin 3) ∈ coauthorChainQuery.vars :=
  (by rfl : coauthorChainQuery.outVars 0 = 0) ▸ coauthorChainQuery.outVars_mem_vars 0

private lemma coauth_vars_1 : (1 : Fin 3) ∈ coauthorChainQuery.vars :=
  coauthorChainQuery.snd_mem_vars (atom := (0, {[TwoWayLetter.fwd .adv]}, 1))
    (by rw [coauth_atoms]; simp)

private lemma coauth_vars_2 : (2 : Fin 3) ∈ coauthorChainQuery.vars :=
  (by rfl : coauthorChainQuery.outVars 1 = 2) ▸ coauthorChainQuery.outVars_mem_vars 1

private lemma coauth_atoms_len : coauthorChainQuery.atoms.length = 2 := by
  rw [coauth_atoms]; rfl

/-- Sanity check: `coauthorChainQuery` is syntactically directed-acyclic, epsilon-free,
connected, and finitely redundant. -/
example :
    IsDirectedAcyclic coauthorChainQuery ∧ IsEpsilonFree coauthorChainQuery ∧
      IsConnected coauthorChainQuery ∧ IsFinitelyRedundant coauthorChainQuery := by
  have hcq : coauthorChainQuery.IsConjunctiveQuery := (isConjunctiveQuery_iff _).mpr fun a ha ↦ by
    rw [coauth_atoms] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact ⟨_, rfl⟩
  have hdag : IsDirectedAcyclic coauthorChainQuery :=
    IsDirectedAcyclic.of_strictOrder (fun x ↦ x.val) (fun a ha ↦ by
      rw [coauth_atoms] at ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> decide)
  let e0 : Fin coauthorChainQuery.atoms.length := ⟨0, by rw [coauth_atoms_len]; decide⟩
  let e1 : Fin coauthorChainQuery.atoms.length := ⟨1, by rw [coauth_atoms_len]; decide⟩
  have ha0 : coauthorChainQuery.atoms[e0] = (0, {[TwoWayLetter.fwd .adv]}, 1) := by
    simp [e0, coauth_atoms]
  have ha1 : coauthorChainQuery.atoms[e1] = (1, {[TwoWayLetter.fwd .coauth]}, 2) := by
    simp [e1, coauth_atoms]
  have hl0 : coauthorChainQuery.toMultigraph.IsLink e0 ⟨0, coauth_vars_0⟩ ⟨1, coauth_vars_1⟩ := by
    rw [Combinatorics.Multigraph.isLink_iff, toMultigraph_ends]
    exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext (by simp only [ha0]),
      Subtype.ext (by simp only [ha0])⟩)
  have hl1 : coauthorChainQuery.toMultigraph.IsLink e1 ⟨1, coauth_vars_1⟩ ⟨2, coauth_vars_2⟩ := by
    rw [Combinatorics.Multigraph.isLink_iff, toMultigraph_ends]
    exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext (by simp only [ha1]),
      Subtype.ext (by simp only [ha1])⟩)
  have hconn : IsConnected coauthorChainQuery := by
    rw [isConnected_iff_isPreconnected_and_nonempty]; refine ⟨?_, 0, coauth_vars_0⟩
    have hadj01 : coauthorChainQuery.toMultigraph.toSimpleGraph.Adj ⟨0, coauth_vars_0⟩
        ⟨1, coauth_vars_1⟩ :=
      (Combinatorics.Multigraph.toSimpleGraph_adj _).mpr
        ((Combinatorics.Multigraph.adj_iff _).mpr ⟨by decide, e0, hl0.ends_eq⟩)
    have hadj12 : coauthorChainQuery.toMultigraph.toSimpleGraph.Adj ⟨1, coauth_vars_1⟩
        ⟨2, coauth_vars_2⟩ :=
      (Combinatorics.Multigraph.toSimpleGraph_adj _).mpr
        ((Combinatorics.Multigraph.adj_iff _).mpr ⟨by decide, e1, hl1.ends_eq⟩)
    intro ⟨u, hu⟩ ⟨v, hv⟩
    have hreach : ∀ x : {a : Fin 3 // a ∈ coauthorChainQuery.vars},
        coauthorChainQuery.toMultigraph.toSimpleGraph.Reachable ⟨0, coauth_vars_0⟩ x := by
      rintro ⟨x, _⟩; fin_cases x <;>
        [exact .refl _; exact hadj01.reachable; exact hadj01.reachable.trans hadj12.reachable]
    exact (hreach ⟨u, hu⟩).symm.trans (hreach ⟨v, hv⟩)
  exact ⟨hdag, IsConjunctiveQuery.isEpsilonFree hcq, hconn,
    IsConjunctiveQuery.isFinitelyRedundant hcq⟩

private lemma triangle_atoms :
    triangleQuery.atoms =
      [(0, {[TwoWayLetter.fwd ()]}, 1), (1, {[TwoWayLetter.fwd ()]}, 2),
       (2, {[TwoWayLetter.fwd ()]}, 0)] := rfl

/-- `triangleQuery` is connected. -/
theorem triangleQuery_isConnected : IsConnected triangleQuery := by
  have h0 : (0 : Fin 3) ∈ triangleQuery.vars :=
    (by rfl : triangleQuery.outVars 0 = 0) ▸ triangleQuery.outVars_mem_vars 0
  have hlen : triangleQuery.atoms.length = 3 := by rw [triangle_atoms]; rfl
  let e0 : Fin triangleQuery.atoms.length := ⟨0, by rw [hlen]; decide⟩
  let e1 : Fin triangleQuery.atoms.length := ⟨1, by rw [hlen]; decide⟩
  let e2 : Fin triangleQuery.atoms.length := ⟨2, by rw [hlen]; decide⟩
  have ha0 : triangleQuery.atoms[e0] = (0, {[TwoWayLetter.fwd ()]}, 1) := by
    simp [e0, triangle_atoms]
  have ha1 : triangleQuery.atoms[e1] = (1, {[TwoWayLetter.fwd ()]}, 2) := by
    simp [e1, triangle_atoms]
  have ha2 : triangleQuery.atoms[e2] = (2, {[TwoWayLetter.fwd ()]}, 0) := by
    simp [e2, triangle_atoms]
  rw [isConnected_iff_isPreconnected_and_nonempty]; refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, 0, h0⟩
  by_cases huv : u = v
  · subst huv; exact .refl _
  · refine SimpleGraph.Adj.reachable ?_
    rw [Combinatorics.Multigraph.toSimpleGraph_adj, Combinatorics.Multigraph.adj_iff]
    refine ⟨fun heq ↦ huv (congrArg Subtype.val heq), ?_⟩
    fin_cases u <;> fin_cases v <;>
      first
      | exact (huv rfl).elim
      | exact ⟨e0, by rw [toMultigraph_ends]; simp only [ha0]; rfl⟩
      | exact ⟨e0, by rw [toMultigraph_ends]; simp only [ha0]; exact Sym2.eq_swap⟩
      | exact ⟨e1, by rw [toMultigraph_ends]; simp only [ha1]; rfl⟩
      | exact ⟨e1, by rw [toMultigraph_ends]; simp only [ha1]; exact Sym2.eq_swap⟩
      | exact ⟨e2, by rw [toMultigraph_ends]; simp only [ha2]; rfl⟩
      | exact ⟨e2, by rw [toMultigraph_ends]; simp only [ha2]; exact Sym2.eq_swap⟩

/-- `triangleQuery` is a query core. -/
theorem triangleQuery_isCore : IsCore triangleQuery := fun h x _ y _ hxy ↦ by
  have hout : ∀ z : Fin 3, triangleQuery.outVars z = z := fun _ ↦ rfl
  have hx : h x = x := (congrArg h (hout x)).symm.trans ((h.map_outVars x).trans (hout x))
  have hy : h y = y := (congrArg h (hout y)).symm.trans ((h.map_outVars y).trans (hout y))
  rw [hx, hy] at hxy; exact hxy

/-- `triangleQuery` is not syntactically directed-acyclic, witnessing a cyclic connected core. -/
theorem triangleQuery_not_isDirectedAcyclic : ¬ IsDirectedAcyclic triangleQuery := fun hdag ↦
  hdag 0 ((Relation.TransGen.single
    ⟨(0, {[TwoWayLetter.fwd ()]}, 1), by rw [triangle_atoms]; simp, rfl, rfl⟩).tail
    ⟨(1, {[TwoWayLetter.fwd ()]}, 2), by rw [triangle_atoms]; simp, rfl, rfl⟩ |>.tail
    ⟨(2, {[TwoWayLetter.fwd ()]}, 0), by rw [triangle_atoms]; simp, rfl, rfl⟩)

/-- Negative example for `IsCore`: unary query `q(x₀) ← x₀ → x₁ ∧ x₀ → x₂` admits a
non-injective endomorphism collapsing `x₂ ↦ x₁`. -/
@[expose]
def nonCoreTwoBranchQuery : C2RPQ (Fin 3) Unit 1 where
  outVars := ![0]
  atoms := [(0, {[TwoWayLetter.fwd ()]}, 1), (0, {[TwoWayLetter.fwd ()]}, 2)]

/-- Definitional unfolding of `PaperLib.ModelTheory.C2RPQ.nonCoreTwoBranchQuery`. -/
theorem nonCoreTwoBranchQuery_def : nonCoreTwoBranchQuery =
    { outVars := ![0], atoms := [(0, {[TwoWayLetter.fwd ()]}, 1),
        (0, {[TwoWayLetter.fwd ()]}, 2)] } := by rfl

/-- `nonCoreTwoBranchQuery` is not a core. -/
theorem nonCoreTwoBranchQuery_not_isCore : ¬ IsCore nonCoreTwoBranchQuery := by
  intro hcore
  let h : nonCoreTwoBranchQuery.Hom nonCoreTwoBranchQuery :=
    { toFun := ![0, 1, 1], map_outVars := fun i ↦ by fin_cases i; rfl
      map_atoms := fun atom hatom ↦ by
        simp only [nonCoreTwoBranchQuery_def, List.mem_cons, List.not_mem_nil, or_false] at hatom
        rcases hatom with rfl | rfl <;> simp [nonCoreTwoBranchQuery_def] }
  have h1 := nonCoreTwoBranchQuery.snd_mem_vars (atom := (0, {[TwoWayLetter.fwd ()]}, 1))
    (by simp [nonCoreTwoBranchQuery_def])
  have h2 := nonCoreTwoBranchQuery.snd_mem_vars (atom := (0, {[TwoWayLetter.fwd ()]}, 2))
    (by simp [nonCoreTwoBranchQuery_def])
  exact absurd (hcore h h1 h2 rfl) (by decide)

/-- Non-finitely-redundant self-loop query `q(x₀) ← x₀ —a⁺→ x₀` accepting nonempty forward
`()`-chains of arbitrary positive length. -/
@[expose]
def selfLoopPlusQuery : C2RPQ (Fin 1) Unit 1 where
  outVars := ![0]
  atoms := [(0, {w : List (TwoWayLetter Unit) | ∃ k : ℕ, w = List.replicate (k + 1) (.fwd ())}, 0)]

/-- Definitional unfolding of `PaperLib.ModelTheory.C2RPQ.selfLoopPlusQuery`. -/
theorem selfLoopPlusQuery_def : selfLoopPlusQuery =
    { outVars := ![0]
      atoms :=
        [(0, {w : List (TwoWayLetter Unit) | ∃ k : ℕ, w = List.replicate (k + 1) (.fwd ())},
          0)] } := by rfl

private def cycleDB (p : ℕ) : GraphDatabase (Fin p) Unit where
  adj x _ y := (x.val + 1) % p = y.val

private lemma cycleDB_pathWord_replicate_fwd {p : ℕ} :
    ∀ (t : ℕ) (a b : Fin p),
      (cycleDB p).twoWay.PathWord a (List.replicate t (.fwd ())) b →
        (a.val + t) % p = b.val := by
  intro t; induction t with
  | zero =>
    intro a b h; rw [List.replicate_zero, GraphDatabase.pathWord_nil_iff] at h
    subst h; exact Nat.mod_eq_of_lt a.isLt
  | succ t ih =>
    intro a b h; rw [List.replicate_succ, GraphDatabase.pathWord_cons_iff] at h
    obtain ⟨y, hadj, hrest⟩ := h; rw [GraphDatabase.twoWay_adj_fwd] at hadj
    change (a.val + 1) % p = y.val at hadj
    rw [← ih y b hrest, ← hadj, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 t]

private def cycVar (m k : ℕ) : Fin 1 ⊕ ℕ :=
  if k % m = 0 then Sum.inl 0 else Sum.inr (k % m - 1)

private def cycChain (m s t : ℕ) :
    List ((Fin 1 ⊕ ℕ) × Language (TwoWayLetter Unit) × (Fin 1 ⊕ ℕ)) :=
  (List.range' s t).map fun j ↦ (cycVar m j, {[TwoWayLetter.fwd ()]}, cycVar m (j + 1))

private def cycQuery (m : ℕ) : C2RPQ (Fin 1 ⊕ ℕ) Unit 1 where
  outVars := ![Sum.inl 0]
  atoms := cycChain m 0 m

private lemma cycChain_wordChain (m s t : ℕ) :
    WordChain (cycVar m s) (List.replicate t (.fwd ())) (cycVar m (s + t)) (cycChain m s t) := by
  induction t generalizing s with
  | zero => simp only [cycChain, List.range'_zero, List.map_nil, Nat.add_zero]; exact .nil _
  | succ t ih =>
    rw [List.replicate_succ]; simp only [cycChain, List.range'_succ, List.map_cons]
    have hstep := ih (s + 1); rw [show s + 1 + t = s + (t + 1) by omega] at hstep
    exact .cons hstep

private lemma chainInternalVars_cons_eq
    (a : (Fin 1 ⊕ ℕ) × Language (TwoWayLetter Unit) × (Fin 1 ⊕ ℕ))
    (l : List ((Fin 1 ⊕ ℕ) × Language (TwoWayLetter Unit) × (Fin 1 ⊕ ℕ))) :
    chainInternalVars (a :: l) = l.map Prod.fst := by
  cases l with
  | nil => rw [chainInternalVars_singleton, List.map_nil]
  | cons b t => rw [chainInternalVars_cons_cons, List.map_cons, chainInternalVars_cons_eq b t]

private lemma cycQuery_mem_expansions {m : ℕ} (hm : 0 < m) :
    cycQuery m ∈ (selfLoopPlusQuery.mapVars (Sum.inl : Fin 1 → Fin 1 ⊕ ℕ)).expansions := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [mem_expansions_iff, isExpansion_iff]
  refine ⟨funext fun i ↦ by fin_cases i; simp [cycQuery, selfLoopPlusQuery_def],
    [cycChain (d + 1) 0 (d + 1)], by simp [cycQuery], ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      cycChain, List.range'_succ, List.map_cons, chainInternalVars_cons_eq,
      List.map_map, Function.comp_def, List.mem_map, List.mem_range'] at hv
    obtain ⟨j, ⟨hj1, hjd, _⟩, rfl⟩ := hv
    have hmod : j % (d + 1) = j := Nat.mod_eq_of_lt (by omega)
    have hne : j % (d + 1) ≠ 0 := by omega
    rw [cycVar, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mapVars_vars]
    rintro ⟨x, _, h⟩; cases h
  · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      cycChain, List.range'_succ, List.map_cons, chainInternalVars_cons_eq,
      List.map_map, Function.comp_def]
    refine List.Nodup.map_on (fun a ha b hb hab ↦ ?_) List.nodup_range'
    simp only [List.mem_range'] at ha hb
    have hma : a % (d + 1) = a := Nat.mod_eq_of_lt (by omega)
    have hmb : b % (d + 1) = b := Nat.mod_eq_of_lt (by omega)
    simp only [cycVar, hma, hmb, show a ≠ 0 by omega, show b ≠ 0 by omega, ↓reduceIte,
      Sum.inr.injEq] at hab; omega
  · rw [mapVars_atoms, selfLoopPlusQuery_def]; simp only [List.map_cons, List.map_nil]
    refine List.Forall₂.cons ⟨List.replicate (d + 1) (.fwd ()), ⟨d, rfl⟩, ?_⟩ List.Forall₂.nil
    have hwc := cycChain_wordChain (d + 1) 0 (d + 1)
    rwa [show cycVar (d + 1) 0 = Sum.inl 0 by simp [cycVar],
      show cycVar (d + 1) (0 + (d + 1)) = Sum.inl 0 by simp [cycVar]] at hwc

private lemma cycQuery_contained_double {m : ℕ} (hm : 0 < m) :
    Contained.{0, 0, 0, 0} (cycQuery m) (cycQuery (2 * m)) := by
  let g : Fin 1 ⊕ ℕ → Fin 1 ⊕ ℕ := Sum.elim (fun _ ↦ Sum.inl 0) (fun r ↦ cycVar m (r + 1))
  have hg : ∀ j, g (cycVar (2 * m) j) = cycVar m j := fun j ↦ by
    have hdvd : (j % (2 * m)) % m = j % m := Nat.mod_mod_of_dvd j ⟨2, mul_comm 2 m⟩
    by_cases h0 : j % (2 * m) = 0
    · have h0' : j % m = 0 := by rw [← hdvd, h0]; simp
      simp [g, cycVar, h0, h0']
    · have hpos : j % (2 * m) - 1 + 1 = j % (2 * m) := by omega
      simp [g, cycVar, h0, hpos, hdvd]
  refine HomTo.contained ((homTo_iff _ _).mpr ⟨⟨g, fun i ↦ by fin_cases i; rfl, fun atom ha ↦ ?_⟩⟩)
  simp only [cycQuery, cycChain, List.mem_map, List.mem_range'] at ha ⊢
  obtain ⟨j, _, rfl⟩ := ha
  refine ⟨j % m, ⟨j % m, Nat.mod_lt j hm, by simp⟩, ?_⟩
  have h1 : cycVar m (j % m) = cycVar m j := by simp [cycVar]
  have h2 : cycVar m (j % m + 1) = cycVar m (j + 1) := by simp [cycVar, Nat.add_mod]
  simp [hg, h1, h2]

private lemma cycQuery_not_contained_half {m : ℕ} (hm : 0 < m) :
    ¬ Contained.{0, 0, 0, 0} (cycQuery (2 * m)) (cycQuery m) := by
  intro hcon; rw [contained_iff] at hcon; have h2m : 0 < 2 * m := by omega
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, h2m⟩⟩
  have hsat : (cycQuery (2 * m)).Satisfies (cycleDB (2 * m)) ![⟨0, h2m⟩] := by
    let μ : Fin 1 ⊕ ℕ → Fin (2 * m) :=
      Sum.elim (fun _ ↦ ⟨0, h2m⟩) (fun r ↦ ⟨(r + 1) % (2 * m), Nat.mod_lt _ h2m⟩)
    have hμ : ∀ j, μ (cycVar (2 * m) j) = ⟨j % (2 * m), Nat.mod_lt _ h2m⟩ := fun j ↦ by
      by_cases h0 : j % (2 * m) = 0
      · simp [μ, cycVar, h0]
      · have hpos : j % (2 * m) - 1 + 1 = j % (2 * m) := by omega
        simp [μ, cycVar, h0, hpos]
    refine (satisfies_iff _ _ _).mpr ⟨μ, fun i ↦ by fin_cases i; rfl, fun atom ha ↦ ?_⟩
    simp only [cycQuery, cycChain, List.mem_map] at ha; obtain ⟨j, _, rfl⟩ := ha
    rw [GraphDatabase.pathInLang_iff]
    refine ⟨[.fwd ()], rfl, GraphDatabase.PathWord.cons ?_ (.nil _)⟩
    rw [GraphDatabase.twoWay_adj_fwd, hμ, hμ]
    change (j % (2 * m) + 1) % (2 * m) = (j + 1) % (2 * m); simp [Nat.add_mod]
  obtain ⟨μ, hμout, hμatoms⟩ :=
    (satisfies_iff _ _ _).mp (hcon (Fin (2 * m)) (cycleDB (2 * m)) ![⟨0, h2m⟩] hsat)
  have hwc := cycChain_wordChain m 0 m
  rw [show cycVar m 0 = Sum.inl 0 by simp [cycVar],
    show cycVar m (0 + m) = Sum.inl 0 by simp [cycVar]] at hwc
  have hpw := hwc.pathWord fun a ha ↦ hμatoms a ha
  rw [show μ (Sum.inl 0) = ⟨0, h2m⟩ by simpa [cycQuery] using hμout 0] at hpw
  have hmod := cycleDB_pathWord_replicate_fwd m ⟨0, h2m⟩ ⟨0, h2m⟩ hpw
  simp only [Nat.zero_add] at hmod; rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega

/-- Separation result: `selfLoopPlusQuery` is not finitely redundant, yet is connected, a core,
and is not syntactically directed-acyclic. -/
theorem selfLoopPlusQuery_not_isFinitelyRedundant :
    ¬ IsFinitelyRedundant.{0, 0, 0} selfLoopPlusQuery ∧ IsConnected selfLoopPlusQuery ∧
      IsCore selfLoopPlusQuery ∧ ¬ IsDirectedAcyclic selfLoopPlusQuery := by
  have hnot_fr : ¬ IsFinitelyRedundant.{0, 0, 0} selfLoopPlusQuery := by
    rw [isFinitelyRedundant_iff, not_not]
    refine ⟨fun i ↦ cycQuery (2 ^ (i + 1)),
      fun i ↦ cycQuery_mem_expansions (Nat.pow_pos (by decide)), fun i ↦ ?_⟩
    dsimp only; rw [show 2 ^ (i + 1 + 1) = 2 * 2 ^ (i + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
    exact ⟨cycQuery_contained_double (Nat.pow_pos (by decide)),
      cycQuery_not_contained_half (Nat.pow_pos (by decide))⟩
  have h0v : (0 : Fin 1) ∈ selfLoopPlusQuery.vars :=
    (by rw [selfLoopPlusQuery_def]; rfl : selfLoopPlusQuery.outVars 0 = 0) ▸
      selfLoopPlusQuery.outVars_mem_vars 0
  have hconn : IsConnected selfLoopPlusQuery := (isConnected_iff_isPreconnected_and_nonempty _).mpr
    ⟨fun x y ↦ (Subtype.ext (Subsingleton.elim x.1 y.1) : x = y) ▸ .refl x, 0, h0v⟩
  have hcore : IsCore selfLoopPlusQuery := fun _ x _ y _ _ ↦ Subsingleton.elim x y
  have hcyc : ¬ IsDirectedAcyclic selfLoopPlusQuery := fun hdag ↦
    hdag.not_directedAdj_self 0
      ⟨(0, {w : List (TwoWayLetter Unit) | ∃ k : ℕ, w = List.replicate (k + 1) (.fwd ())}, 0),
        by simp [selfLoopPlusQuery_def], rfl, rfl⟩
  exact ⟨hnot_fr, hconn, hcore, hcyc⟩

private lemma wordChain_replicate_fwd_verts {Var' : Type*} {A' : Type*} {a' : A'} :
    ∀ (m : ℕ) {x y : Var'} {chain : List (Var' × Language (TwoWayLetter A') × Var')},
      WordChain x (List.replicate m (.fwd a')) y chain →
      ∃ v : ℕ → Var', v 0 = x ∧ v m = y ∧
        ∀ j < m, (v j, {[TwoWayLetter.fwd a']}, v (j + 1)) ∈ chain
  | 0, x, y, chain, hwc => by
    rw [List.replicate_zero] at hwc
    cases hwc with
    | nil => exact ⟨fun _ ↦ x, rfl, rfl, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
  | m + 1, x, y, chain, hwc => by
    rw [List.replicate_succ] at hwc
    cases hwc with
    | @cons _ z _ _ _ rest hrest =>
      obtain ⟨v', hv0, hvm, hmem⟩ := wordChain_replicate_fwd_verts m hrest
      refine ⟨fun | 0 => x | j + 1 => v' j, rfl, hvm, fun j hj ↦ ?_⟩
      cases j with
      | zero => simp [hv0]
      | succ j => exact List.mem_cons_of_mem _ (hmem j (Nat.succ_lt_succ_iff.mp hj))

/-- Over `Fin 1 ⊕ ℕ`, `selfLoopPlusQuery` has no maximal expansion: any expansion `ξ` of length
`k + 1` is strictly contained in `cycQuery (2 * (k + 1))`. -/
theorem selfLoopPlusQuery_no_maximalExpansion :
    ∀ ξ : C2RPQ (Fin 1 ⊕ ℕ) Unit 1, ¬ IsMaximalExpansion.{0, 0, 0} ξ selfLoopPlusQuery := by
  rintro ξ ⟨hξ, hmax⟩
  obtain ⟨hout, chains, hatoms, _, _, hforall⟩ :=
    (isExpansion_iff ξ (selfLoopPlusQuery.mapVars (Sum.inl : Fin 1 → Fin 1 ⊕ ℕ))).mp
      ((mem_expansions_iff _ _).mp hξ)
  rw [mapVars_atoms, selfLoopPlusQuery_def] at hforall
  simp only [List.map_cons, List.map_nil] at hforall
  cases hforall with
  | cons hrel hrest =>
    cases hrest with
    | nil =>
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hatoms
      obtain ⟨w, hw, hwc⟩ := hrel
      dsimp only at hw
      obtain ⟨k, rfl⟩ := hw
      have hm : 0 < k + 1 := Nat.succ_pos k
      obtain ⟨v, hv0, hvm, hvmem⟩ := wordChain_replicate_fwd_verts (k + 1) hwc
      let g : Fin 1 ⊕ ℕ → Fin 1 ⊕ ℕ := Sum.elim (fun _ ↦ Sum.inl 0) (fun r ↦ v (r + 1))
      have hg : ∀ j, g (cycVar (k + 1) j) = v (j % (k + 1)) := fun j ↦ by
        by_cases h0 : j % (k + 1) = 0
        · simp [g, cycVar, h0, hv0]
        · have hpos : j % (k + 1) - 1 + 1 = j % (k + 1) := by omega
          simp [g, cycVar, h0, hpos]
      have hhom : (cycQuery (k + 1)).Hom ξ :=
        { toFun := g
          map_outVars := fun i ↦ by
            fin_cases i
            have hout0 := congrFun hout 0
            simp only [mapVars_outVars, selfLoopPlusQuery_def, Matrix.cons_val_zero] at hout0
            simpa [g, cycQuery] using hout0.symm
          map_atoms := fun atom ha ↦ by
            simp only [cycQuery, cycChain, List.mem_map, List.mem_range'] at ha
            obtain ⟨j, ⟨j', hj_lt, hj_eq⟩, rfl⟩ := ha
            have hj : j < k + 1 := by omega
            dsimp only at hv0 hvm ⊢
            rw [hatoms, hg, hg, Nat.mod_eq_of_lt hj]
            by_cases hlast : j + 1 = k + 1
            · rw [hlast, Nat.mod_self, hv0, ← hvm]
              exact hlast ▸ hvmem j hj
            · rw [Nat.mod_eq_of_lt (by omega)]
              exact hvmem j hj }
      have hcon1 : Contained.{0, 0, 0, 0} ξ (cycQuery (k + 1)) :=
        HomTo.contained ((homTo_iff _ _).mpr ⟨hhom⟩)
      have hcon2 : Contained.{0, 0, 0, 0} ξ (cycQuery (2 * (k + 1))) :=
        hcon1.trans (cycQuery_contained_double hm)
      have hrev : Contained.{0, 0, 0, 0} (cycQuery (2 * (k + 1))) ξ :=
        hmax (cycQuery (2 * (k + 1))) (cycQuery_mem_expansions (by omega)) hcon2
      exact cycQuery_not_contained_half hm (hrev.trans hcon1)

end C2RPQ

end Counterexamples

end PaperLib.ModelTheory
