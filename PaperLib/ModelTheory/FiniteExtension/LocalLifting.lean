module

public import PaperLib.ModelTheory.FiniteExtension.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.ModelTheory.Graph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Finite Local Lifting, General Relational-Weight Bounds, and Quotient Extensions

This module develops foundational results for free and finite-quotient group extensions of
relational structures along partial automorphisms (`PaperLib.ModelTheory.FiniteExtension.Defs`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Simple-graph extensions and local lifting criteria**:
   - `PaperLib.ModelTheory.FiniteExtension.freeExtension_models_simpleGraph`: for any simple graph
     `G` on `V` and any family `P` of partial automorphisms, `FreeExtension V P` unconditionally
     models `Theory.simpleGraph` (is irreflexive and symmetric).
   - `PaperLib.ModelTheory.FiniteExtension.quotientExtension_graph_symm`: every quotient
     extension `QuotientExtension V P N` of a simple graph is unconditionally symmetric.
   - `PaperLib.ModelTheory.FiniteExtension.quotientExtension_models_simpleGraph_of_singleton_lift`:
     if every singleton subset `{x}` of `QuotientExtension V P N` lifts via a homomorphism into
     `FreeExtension V P`, then `QuotientExtension V P N` models `Theory.simpleGraph`.
2. **Empty-index quotient isomorphism and unconditional local lifting**:
   - `PaperLib.ModelTheory.FiniteExtension.quotientProjIsEmptyEquiv`: when the generator index
     type `ι` is empty, `quotientProj A P ⊥` is an `L`-isomorphism
     `FreeExtension A P ≃[L] QuotientExtension A P ⊥`.
   - `PaperLib.ModelTheory.FiniteExtension.finiteExtension_local_lifting_isEmpty_index`: for empty
     `ι`, `N = ⊥` embeds `A` inducedly via `quotientSeedHom A P ⊥` and lifts every weak
     substructure `U` of `QuotientExtension A P ⊥` to `FreeExtension A P` without weight or
     finiteness hypotheses.
   - `PaperLib.ModelTheory.FiniteExtension.quotientExtension_models_simpleGraph_isEmpty_index`: for
     empty `ι`, `QuotientExtension V P ⊥` models `Theory.simpleGraph`.
3. **General relational-weight upper bounds for arbitrary finite signatures**:
   - `PaperLib.ModelTheory.FiniteExtension.exists_relArity_bound`: every finite relational
     signature admits a uniform arity bound `d`.
   - `PaperLib.ModelTheory.FiniteExtension.relWeight_le_isolated_add_sum_pow`,
     `PaperLib.ModelTheory.FiniteExtension.relWeight_le_card_add_sum_pow`,
     `PaperLib.ModelTheory.FiniteExtension.relWeight_le_card_add_card_mul_pow`: upper bounds on
     `relWeight L U` in terms of `Nat.card U` and the relation symbols of `L` for arbitrary finite
     relational signatures (and polynomial bounds `|U| + |Rel(L)| * |U|^d` when `L.Relations 0`
     is empty).
   - `PaperLib.ModelTheory.FiniteExtension.relWeight_ofSubset_le_of_card_le`,
     `PaperLib.ModelTheory.FiniteExtension.relWeight_ofSubset_le_card_mul_pow_of_card_le`,
     `PaperLib.ModelTheory.FiniteExtension.relWeight_ofSubset_graph_le`: induced-substructure
     weight bounds in terms of `Nat.card S ≤ h`.
4. **Induced lifting from weak-substructure sections**:
   - `PaperLib.ModelTheory.FiniteExtension.inducedEmbedding_of_weakSubstructure_lift`: any
     section homomorphism `WeakSubstructure.ofSubset L S →[L] FreeExtension A P` over
     `quotientProj A P N` upgrades to an induced `L`-embedding.
   - `PaperLib.ModelTheory.FiniteExtension.inducedEmbedding_of_relWeight_lift`: if every weak
     substructure of `QuotientExtension A P N` of weight at most `n` lifts over `quotientProj`,
     then every finite subset `S` whose signature weight bound `|S| + ∑_R |S|^{ar(R)}` is at most
     `n` lifts to an induced `L`-embedding.
5. **Sharpness counterexamples**:
   - `PaperLib.ModelTheory.FiniteExtension.not_quotientSeedHom_injective_top_finThree`: sharpness
     witness on `SimpleGraph.pathGraph 3` (`Fin 3`) showing `N = ⊤` can fail seed injectivity.
   - `PaperLib.ModelTheory.FiniteExtension.not_embedding_of_weakSubstructure_lift`: sharpness
     witness on `⊤ : SimpleGraph (Fin 2)` distinguishing weak-substructure homomorphism lifting
     from induced `L`-embedding lifting.
-/

public section

universe u v w w'

namespace PaperLib.ModelTheory.FiniteExtension

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

/-! ### 1. Simple-graph extensions and local singleton lifting -/

section SimpleGraphExtensions

/-- For any simple graph `G` on `V` and any family `P` of partial automorphisms, the free
extension `FreeExtension V P` models `Theory.simpleGraph` (is irreflexive and symmetric). -/
theorem freeExtension_models_simpleGraph {V : Type w} (G : SimpleGraph V)
    {ι : Type w'} (P : ι → (@PartialEquiv Language.graph V V G.structure G.structure)) :
    @Theory.Model _ (@FreeExtension Language.graph V G.structure ι P)
      (@instStructureGroupExtension Language.graph _ V G.structure ι P _ _ _)
      Theory.simpleGraph := by
  let _ := G.structure
  rw [Theory.simpleGraph_model_iff]
  refine ⟨⟨fun x hxx ↦ ?_⟩, ⟨fun x y hxy ↦ ?_⟩⟩
  · obtain ⟨g, a, ha, ht⟩ := (relMap_groupExtension_iff V P (MonoidHom.id _) adj ![x, x]).1 hxx
    have h0 : x = groupExtension.mk V P (MonoidHom.id _) (a 0, g) := ht 0
    have h1 : x = groupExtension.mk V P (MonoidHom.id _) (a 1, g) := ht 1
    have ha01 : a 0 = a 1 := freeExtension_mk_inj_on_copy V P g (h0.symm.trans h1)
    have hadj : G.Adj (a 0) (a 1) := ha
    rw [ha01] at hadj
    exact G.loopless.irrefl (a 1) hadj
  · obtain ⟨g, a, ha, ht⟩ := (relMap_groupExtension_iff V P (MonoidHom.id _) adj ![x, y]).1 hxy
    have hadj : G.Adj (a 1) (a 0) := SimpleGraph.adj_symm G ha
    refine (relMap_groupExtension_iff V P (MonoidHom.id _) adj ![y, x]).2
      ⟨g, ![a 1, a 0], hadj, fun j ↦ ?_⟩
    fin_cases j
    · exact ht 1
    · exact ht 0

/-- Every finite-quotient extension `QuotientExtension V P N` of a simple graph `G` has a
symmetric adjacency relation. -/
theorem quotientExtension_graph_symm {V : Type w} (G : SimpleGraph V)
    {ι : Type w'} (P : ι → (@PartialEquiv Language.graph V V G.structure G.structure))
    (N : Subgroup (FreeGroup ι)) [N.Normal] :
    ∀ x y : @QuotientExtension Language.graph V G.structure ι P N _,
      @Structure.RelMap Language.graph _
        (@instStructureGroupExtension Language.graph _ V G.structure ι P _ _ _)
        2 Language.adj ![x, y] →
      @Structure.RelMap Language.graph _
        (@instStructureGroupExtension Language.graph _ V G.structure ι P _ _ _)
        2 Language.adj ![y, x] := by
  let _ := G.structure
  intro x y hxy
  obtain ⟨q, a, ha, ht⟩ :=
    (relMap_groupExtension_iff V P (QuotientGroup.mk' N) adj ![x, y]).1 hxy
  have hadj : G.Adj (a 1) (a 0) := SimpleGraph.adj_symm G ha
  refine (relMap_groupExtension_iff V P (QuotientGroup.mk' N) adj ![y, x]).2
    ⟨q, ![a 1, a 0], hadj, fun j ↦ ?_⟩
  fin_cases j
  · exact ht 1
  · exact ht 0

/-- If every singleton induced substructure `{x}` of `QuotientExtension V P N` admits a
`Language.graph`-homomorphism into `FreeExtension V P`, then `QuotientExtension V P N` models
`Theory.simpleGraph`. -/
theorem quotientExtension_models_simpleGraph_of_singleton_lift {V : Type w} (G : SimpleGraph V)
    {ι : Type w'} (P : ι → (@PartialEquiv Language.graph V V G.structure G.structure))
    (N : Subgroup (FreeGroup ι)) [N.Normal]
    (hlift : ∀ x : @QuotientExtension Language.graph V G.structure ι P N _,
      Nonempty (@WeakSubstructure.ofSubset Language.graph
          (@QuotientExtension Language.graph V G.structure ι P N _) _
          (@instStructureGroupExtension Language.graph _ V G.structure ι P _ _ _)
          {x} →[Language.graph]
        @FreeExtension Language.graph V G.structure ι P)) :
    @Theory.Model _ (@QuotientExtension Language.graph V G.structure ι P N _)
      (@instStructureGroupExtension Language.graph _ V G.structure ι P _ _ _)
      Theory.simpleGraph := by
  let _ := G.structure
  rw [Theory.simpleGraph_model_iff]
  refine ⟨⟨fun x hxx ↦ ?_⟩, ⟨fun x y hxy ↦ quotientExtension_graph_symm G P N x y hxy⟩⟩
  obtain ⟨φ⟩ := hlift x
  let u₀ : WeakSubstructure.ofSubset Language.graph ({x} : Set _) := ⟨x, rfl⟩
  have hrel_u : Structure.RelMap adj ![u₀, u₀] := by
    rw [WeakSubstructure.relMap_ofSubset]
    have hsub : Subtype.val ∘ ![u₀, u₀] = ![x, x] := by ext j; fin_cases j <;> rfl
    rw [hsub]
    exact hxx
  have hrel_free : Structure.RelMap adj ![φ u₀, φ u₀] := by
    have hmap := φ.map_rel adj ![u₀, u₀] hrel_u
    have hcomp : φ ∘ ![u₀, u₀] = ![φ u₀, φ u₀] := by ext j; fin_cases j <;> rfl
    rw [hcomp] at hmap
    exact hmap
  have hmod := freeExtension_models_simpleGraph G P
  rw [Theory.simpleGraph_model_iff] at hmod
  exact hmod.1.irrefl (φ u₀) hrel_free

end SimpleGraphExtensions

/-! ### 2. Empty-index quotient isomorphism and unconditional local lifting -/

section EmptyIndex

/-- When `ι` is empty, `quotientProj A P ⊥` is an `L`-isomorphism
`FreeExtension A P ≃[L] QuotientExtension A P ⊥`. -/
@[expose] def quotientProjIsEmptyEquiv
    {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} [IsEmpty ι]
    (P : ι → (A ≃ₚ[L] A)) :
    FreeExtension A P ≃[L] QuotientExtension A P (⊥ : Subgroup (FreeGroup ι)) :=
  let heq1 : ∀ a : FreeGroup ι, a = 1 := fun a ↦ by
    induction a using FreeGroup.induction_on with
    | one => rfl
    | of x => exact isEmptyElim x
    | inv_of x _ => exact isEmptyElim x
    | mul _ _ ih₁ ih₂ => rw [ih₁, ih₂, mul_one]
  let _ : Subsingleton (FreeGroup ι) := ⟨fun a b ↦ (heq1 a).trans (heq1 b).symm⟩
  let _ : Subsingleton (FreeGroup ι ⧸ (⊥ : Subgroup (FreeGroup ι))) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ congrArg _ (Subsingleton.elim x y)⟩
  let hcomp : (1 : (FreeGroup ι ⧸ (⊥ : Subgroup (FreeGroup ι))) →* FreeGroup ι).comp
      (QuotientGroup.mk' (⊥ : Subgroup (FreeGroup ι))) = MonoidHom.id (FreeGroup ι) :=
    MonoidHom.ext fun g ↦ Subsingleton.elim _ g
  let fwd : FreeExtension A P →[L] QuotientExtension A P (⊥ : Subgroup (FreeGroup ι)) :=
    quotientProj A P ⊥
  let inv : QuotientExtension A P (⊥ : Subgroup (FreeGroup ι)) →[L] FreeExtension A P :=
    groupExtension.map A P (1 : (FreeGroup ι ⧸ (⊥ : Subgroup (FreeGroup ι))) →* FreeGroup ι) hcomp
  { toFun := fwd
    invFun := inv
    left_inv := fun x ↦ by
      induction x using groupExtension.ind with
      | h a g =>
        simp only [fwd, inv, quotientProj_mk, groupExtension.map_mk, MonoidHom.one_apply]
        rw [Subsingleton.elim (1 : FreeGroup ι) g]
    right_inv := fun y ↦ by
      induction y using groupExtension.ind with
      | h a q =>
        simp only [fwd, inv, groupExtension.map_mk, MonoidHom.one_apply, quotientProj_mk, map_one]
        rw [Subsingleton.elim (1 : FreeGroup ι ⧸ (⊥ : Subgroup (FreeGroup ι))) q]
    map_fun' := fwd.map_fun'
    map_rel' := fun {k} r t ↦ by
      constructor
      · intro ht
        have hinv := inv.map_rel r (fwd ∘ t) ht
        have heq : inv ∘ fwd ∘ t = t := by
          ext j
          change inv (fwd (t j)) = t j
          induction t j using groupExtension.ind with
          | h a g =>
            simp only [fwd, inv, quotientProj_mk, groupExtension.map_mk, MonoidHom.one_apply]
            rw [Subsingleton.elim (1 : FreeGroup ι) g]
        simpa [heq] using hinv
      · intro ht
        exact fwd.map_rel r t ht }

/-- The forward map of `quotientProjIsEmptyEquiv A P` is `quotientProj A P ⊥`. -/
theorem quotientProjIsEmptyEquiv_apply
    {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} [IsEmpty ι]
    (P : ι → (A ≃ₚ[L] A)) (x : FreeExtension A P) :
    quotientProjIsEmptyEquiv A P x = quotientProj A P ⊥ x :=
  rfl

/-- Left-inverse identity for `quotientProjIsEmptyEquiv A P` against `quotientProj A P ⊥`. -/
theorem quotientProjIsEmptyEquiv_symm_quotientProj
    {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} [IsEmpty ι]
    (P : ι → (A ≃ₚ[L] A)) (x : FreeExtension A P) :
    (quotientProjIsEmptyEquiv A P).symm (quotientProj A P ⊥ x) = x :=
  (quotientProjIsEmptyEquiv A P).left_inv x

/-- Right-inverse identity for `quotientProj A P ⊥` against
`(quotientProjIsEmptyEquiv A P).symm`. -/
theorem quotientProj_quotientProjIsEmptyEquiv_symm
    {L : Language.{u, v}} [L.IsRelational]
    (A : Type w) [L.Structure A] {ι : Type w'} [IsEmpty ι]
    (P : ι → (A ≃ₚ[L] A))
    (y : QuotientExtension A P (⊥ : Subgroup (FreeGroup ι))) :
    quotientProj A P ⊥ ((quotientProjIsEmptyEquiv A P).symm y) = y :=
  (quotientProjIsEmptyEquiv A P).right_inv y

/-- When the generator index type `ι` is empty, taking `N = ⊥` makes `quotientProj A P ⊥` an
`L`-isomorphism, so `quotientSeedHom A P ⊥` embeds `A` inducedly and every weak substructure `U` of
`QuotientExtension A P ⊥` lifts to `FreeExtension A P` without weight or finiteness hypotheses. -/
theorem finiteExtension_local_lifting_isEmpty_index
    {L : Language.{u, v}} [L.IsRelational]
    {A : Type w} [L.Structure A] {ι : Type w'} [IsEmpty ι]
    (P : ι → (A ≃ₚ[L] A)) :
    ∃ (N : Subgroup (FreeGroup ι)) (_ : N.Normal) (_ : N.FiniteIndex),
      Function.Injective (quotientSeedHom A P N) ∧
      (∀ {k : ℕ} (r : L.Relations k) (t : Fin k → A),
        Structure.RelMap r (quotientSeedHom A P N ∘ t) → Structure.RelMap r t) ∧
      ∀ (U : L.WeakSubstructure (QuotientExtension A P N)),
        ∃ φ : U →[L] FreeExtension A P, ∀ u : U, quotientProj A P N (φ u) = u.1 := by
  have heq1 : ∀ a : FreeGroup ι, a = 1 := fun a ↦ by
    induction a using FreeGroup.induction_on with
    | one => rfl
    | of x => exact isEmptyElim x
    | inv_of x _ => exact isEmptyElim x
    | mul _ _ ih₁ ih₂ => rw [ih₁, ih₂, mul_one]
  let _ : Subsingleton (FreeGroup ι) := ⟨fun a b ↦ (heq1 a).trans (heq1 b).symm⟩
  let N : Subgroup (FreeGroup ι) := ⊥
  have hNorm : N.Normal := inferInstance
  have hFin : N.FiniteIndex := inferInstance
  let e := quotientProjIsEmptyEquiv A P
  refine ⟨N, hNorm, hFin, ?_, ?_, ?_⟩
  · intro a b hab
    have h1 := congrArg e.symm hab
    have ha : e.symm (quotientSeedHom A P N a) =
        groupExtension.seedHom A P (MonoidHom.id (FreeGroup ι)) a := by
      rw [← quotientProj_seedHom A P N a]
      exact quotientProjIsEmptyEquiv_symm_quotientProj A P _
    have hb : e.symm (quotientSeedHom A P N b) =
        groupExtension.seedHom A P (MonoidHom.id (FreeGroup ι)) b := by
      rw [← quotientProj_seedHom A P N b]
      exact quotientProjIsEmptyEquiv_symm_quotientProj A P _
    rw [ha, hb] at h1
    exact freeExtension_seedHom_injective A P h1
  · intro k r t ht
    have hinv := e.symm.toHom.map_rel r (quotientSeedHom A P N ∘ t) ht
    have heq : e.symm.toHom ∘ (quotientSeedHom A P N ∘ t) =
        fun j ↦ groupExtension.mk A P (MonoidHom.id (FreeGroup ι)) (t j, 1) := by
      ext j
      change e.symm (quotientProj A P N (groupExtension.seedHom A P (MonoidHom.id _) (t j))) = _
      rw [quotientProjIsEmptyEquiv_symm_quotientProj, groupExtension.seedHom_apply]
    rw [heq] at hinv
    exact (relMap_freeExtension_copy_iff A P r t 1).1 hinv
  · intro U
    exact ⟨e.symm.toHom.comp U.subtypeHom, fun u ↦
      quotientProj_quotientProjIsEmptyEquiv_symm A P u.1⟩

/-- When `ι` is empty, `QuotientExtension V P ⊥` unconditionally models `Theory.simpleGraph` for
every simple graph `G` on `V`. -/
theorem quotientExtension_models_simpleGraph_isEmpty_index {V : Type w} (G : SimpleGraph V)
    {ι : Type w'} [IsEmpty ι]
    (P : ι → (@PartialEquiv Language.graph V V G.structure G.structure)) :
    @Theory.Model _
      (@QuotientExtension Language.graph V G.structure ι P (⊥ : Subgroup (FreeGroup ι)) _)
      (@instStructureGroupExtension Language.graph _ V G.structure ι P _ _ _)
      Theory.simpleGraph := by
  let _ := G.structure
  refine quotientExtension_models_simpleGraph_of_singleton_lift G P ⊥ fun x ↦ ?_
  obtain ⟨N, _, _, _, _, hlift⟩ := finiteExtension_local_lifting_isEmpty_index P
  have hN : N = ⊥ := Subsingleton.elim N ⊥
  subst hN
  obtain ⟨φ, _⟩ := hlift (WeakSubstructure.ofSubset Language.graph {x})
  exact ⟨φ⟩

end EmptyIndex

/-! ### 3. General relational-weight bounds for finite signatures -/

section GeneralRelWeight

/-- Every finite relational signature admits a uniform upper bound `d` on the arities of its
inhabited relation symbols. -/
theorem exists_relArity_bound (L : Language.{u, v}) [Finite (Σ k, L.Relations k)] :
    ∃ d : ℕ, ∀ k : ℕ, Nonempty (L.Relations k) → k ≤ d := by
  let _ := Fintype.ofFinite (Σ k, L.Relations k)
  refine ⟨(Finset.univ : Finset (Σ k, L.Relations k)).sup Sigma.fst, fun k ⟨r⟩ ↦ ?_⟩
  exact Finset.le_sup (f := Sigma.fst) (Finset.mem_univ (⟨k, r⟩ : Σ k, L.Relations k))

/-- Sharp relational-weight upper bound in terms of isolated elements and non-isolated arity powers
for any finite relational signature `L` and finite `L`-structure `U`. -/
theorem relWeight_le_isolated_add_sum_pow (L : Language.{u, v}) {U : Type*} [L.Structure U]
    [Fintype (Σ k, L.Relations k)] [Finite U] :
    relWeight L U ≤
      Nat.card {x : U // IsIsolated L x} +
        ∑ kr : Σ k, L.Relations k, (Nat.card {x : U // ¬ IsIsolated L x}) ^ kr.1 := by
  classical
  rw [relWeight_def]
  refine Nat.add_le_add_left ?_ _
  let nonIso := {x : U // ¬ IsIsolated L x}
  let embed :
      {p : Σ (kr : Σ k, L.Relations k), Fin kr.1 → U // Structure.RelMap p.1.2 p.2} →
        Σ (kr : Σ k, L.Relations k), Fin kr.1 → nonIso :=
    fun ⟨⟨⟨k, rel⟩, t⟩, ht⟩ ↦
      ⟨⟨k, rel⟩, fun j ↦ ⟨t j, (not_isIsolated_iff L (t j)).2 ⟨k, rel, t, j, ht, rfl⟩⟩⟩
  have hinj : Function.Injective embed := by
    rintro ⟨⟨⟨k₁, r₁⟩, t₁⟩, ht₁⟩ ⟨⟨⟨k₂, r₂⟩, t₂⟩, ht₂⟩ h
    dsimp only [embed] at h
    have hkr : (⟨k₁, r₁⟩ : Σ k, L.Relations k) = ⟨k₂, r₂⟩ := congrArg Sigma.fst h
    obtain ⟨rfl, hr⟩ := Sigma.ext_iff.1 hkr
    cases eq_of_heq hr
    have hfun : (fun j ↦ (⟨t₁ j, (not_isIsolated_iff L (t₁ j)).2
          ⟨k₁, r₁, t₁, j, ht₁, rfl⟩⟩ : nonIso)) =
        (fun j ↦ ⟨t₂ j, (not_isIsolated_iff L (t₂ j)).2 ⟨k₁, r₁, t₂, j, ht₂, rfl⟩⟩) :=
      eq_of_heq (Sigma.ext_iff.1 h).2
    have ht_eq : t₁ = t₂ := funext fun j ↦ congrArg Subtype.val (congrFun hfun j)
    subst ht_eq
    rfl
  have hle := Nat.card_le_card_of_injective embed hinj
  let _ := Fintype.ofFinite nonIso
  conv_rhs at hle => rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simpa [Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card] using hle

/-- General relational-weight upper bound `relWeight L U ≤ |U| + ∑_{(k, R)} |U|^k` for any
finite relational signature `L` and finite `L`-structure `U`. -/
theorem relWeight_le_card_add_sum_pow (L : Language.{u, v}) {U : Type*} [L.Structure U]
    [Fintype (Σ k, L.Relations k)] [Finite U] :
    relWeight L U ≤ Nat.card U + ∑ kr : Σ k, L.Relations k, (Nat.card U) ^ kr.1 := by
  have h1 := relWeight_le_isolated_add_sum_pow L (U := U)
  have hiso : Nat.card {x : U // IsIsolated L x} ≤ Nat.card U :=
    Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective
  have hnonIso : Nat.card {x : U // ¬ IsIsolated L x} ≤ Nat.card U :=
    Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective
  have hsum :
      (∑ kr : Σ k, L.Relations k, (Nat.card {x : U // ¬ IsIsolated L x}) ^ kr.1) ≤
        ∑ kr : Σ k, L.Relations k, (Nat.card U) ^ kr.1 :=
    Finset.sum_le_sum fun kr _ ↦ Nat.pow_le_pow_left hnonIso kr.1
  exact h1.trans (Nat.add_le_add hiso hsum)

/-- Polynomial relational-weight upper bound `relWeight L U ≤ |U| + |Rel(L)| * |U|^d` for any
finite relational signature `L` without `0`-ary relations whose relation symbols have arity at most
`d`. -/
theorem relWeight_le_card_add_card_mul_pow (L : Language.{u, v}) {U : Type*} [L.Structure U]
    [IsEmpty (L.Relations 0)] [Finite (Σ k, L.Relations k)] [Finite U]
    {d : ℕ} (h_arity : ∀ k : ℕ, Nonempty (L.Relations k) → k ≤ d) :
    relWeight L U ≤ Nat.card U + Nat.card (Σ k, L.Relations k) * (Nat.card U) ^ d := by
  let _ := Fintype.ofFinite (Σ k, L.Relations k)
  have hbase := relWeight_le_card_add_sum_pow L (U := U)
  have hterm : ∀ kr ∈ (Finset.univ : Finset (Σ k, L.Relations k)),
      (Nat.card U) ^ kr.1 ≤ (Nat.card U) ^ d := by
    intro ⟨k, r⟩ _
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      subst hk0
      exact IsEmpty.elim ‹IsEmpty (L.Relations 0)› r
    have hkd : k ≤ d := h_arity k ⟨r⟩
    rcases Nat.eq_zero_or_pos (Nat.card U) with hU0 | hUpos
    · rw [hU0, Nat.zero_pow hk_pos, Nat.zero_pow (hk_pos.trans_le hkd)]
    · exact Nat.pow_le_pow_right hUpos hkd
  have hsum :
      (∑ kr : Σ k, L.Relations k, (Nat.card U) ^ kr.1) ≤
        Nat.card (Σ k, L.Relations k) * (Nat.card U) ^ d := by
    calc
      (∑ kr : Σ k, L.Relations k, (Nat.card U) ^ kr.1)
          ≤ ∑ _kr : Σ k, L.Relations k, (Nat.card U) ^ d := Finset.sum_le_sum hterm
      _ = Fintype.card (Σ k, L.Relations k) * (Nat.card U) ^ d := by
        simp [Finset.sum_const, smul_eq_mul]
      _ = Nat.card (Σ k, L.Relations k) * (Nat.card U) ^ d := by
        rw [← Nat.card_eq_fintype_card]
  exact hbase.trans (Nat.add_le_add_left hsum _)

/-- Relational-weight upper bound for an induced substructure `WeakSubstructure.ofSubset L S`
supported on a subset `S` of cardinality at most `h` in an arbitrary finite relational signature. -/
theorem relWeight_ofSubset_le_of_card_le (L : Language.{u, v}) [L.IsRelational]
    [Fintype (Σ k, L.Relations k)] {B : Type*} [L.Structure B]
    (S : Set B) [Finite S] {h : ℕ} (hS : Nat.card S ≤ h) :
    relWeight L (WeakSubstructure.ofSubset L S) ≤
      h + ∑ kr : Σ k, L.Relations k, h ^ kr.1 := by
  have _ : Finite (WeakSubstructure.ofSubset L S) := ‹Finite S›
  have hcard : Nat.card (WeakSubstructure.ofSubset L S) ≤ h := hS
  have hbase := relWeight_le_card_add_sum_pow L (U := WeakSubstructure.ofSubset L S)
  have hsum :
      (∑ kr : Σ k, L.Relations k, (Nat.card (WeakSubstructure.ofSubset L S)) ^ kr.1) ≤
        ∑ kr : Σ k, L.Relations k, h ^ kr.1 :=
    Finset.sum_le_sum fun kr _ ↦ Nat.pow_le_pow_left hcard kr.1
  exact hbase.trans (Nat.add_le_add hcard hsum)

/-- Polynomial relational-weight upper bound for `WeakSubstructure.ofSubset L S` when `L` has no
`0`-ary relations, all relation symbols have arity at most `d`, and `Nat.card S ≤ h`. -/
theorem relWeight_ofSubset_le_card_mul_pow_of_card_le (L : Language.{u, v}) [L.IsRelational]
    [IsEmpty (L.Relations 0)] [Finite (Σ k, L.Relations k)] {B : Type*} [L.Structure B]
    (S : Set B) [Finite S] {h d : ℕ} (hS : Nat.card S ≤ h)
    (h_arity : ∀ k : ℕ, Nonempty (L.Relations k) → k ≤ d) :
    relWeight L (WeakSubstructure.ofSubset L S) ≤
      h + Nat.card (Σ k, L.Relations k) * h ^ d := by
  have _ : Finite (WeakSubstructure.ofSubset L S) := ‹Finite S›
  have hcard : Nat.card (WeakSubstructure.ofSubset L S) ≤ h := hS
  have hbase := relWeight_le_card_add_card_mul_pow L (U := WeakSubstructure.ofSubset L S) h_arity
  have hpow : (Nat.card (WeakSubstructure.ofSubset L S)) ^ d ≤ h ^ d :=
    Nat.pow_le_pow_left hcard d
  exact hbase.trans (Nat.add_le_add hcard (Nat.mul_le_mul_left _ hpow))

/-- Specialization of `relWeight_ofSubset_le_of_card_le` to `Language.graph`: any finite subset
`S` of cardinality at most `h` has relational weight at most `h + h ^ 2`. -/
theorem relWeight_ofSubset_graph_le {B : Type*} [Language.graph.Structure B]
    (S : Set B) [Finite S] {h : ℕ} (hS : Nat.card S ≤ h) :
    relWeight Language.graph (WeakSubstructure.ofSubset Language.graph S) ≤ h + h ^ 2 := by
  have e : (Σ k, Language.graph.Relations k) ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨2, Language.adj⟩
      left_inv := fun ⟨_, r⟩ ↦ by cases r; rfl
      right_inv := fun () ↦ rfl }
  let _ : Fintype (Σ k, Language.graph.Relations k) := Fintype.ofEquiv Unit e.symm
  have hbase := relWeight_ofSubset_le_of_card_le Language.graph S hS
  have hsum : (∑ kr : Σ k, Language.graph.Relations k, h ^ kr.1) = h ^ 2 := by
    rw [Fintype.sum_equiv e (fun kr : Σ k, Language.graph.Relations k ↦ h ^ kr.1)
      (fun () ↦ h ^ 2) (fun ⟨_, r⟩ ↦ by cases r; rfl)]
    simp
  rwa [hsum] at hbase

end GeneralRelWeight

/-! ### 4. Induced lifting from weak-substructure sections -/

section InducedLifting

/-- Any homomorphism `φ : WeakSubstructure.ofSubset L S →[L] FreeExtension A P` that is a section
of `quotientProj A P N` upgrades to an induced `L`-embedding
`WeakSubstructure.ofSubset L S ↪[L] FreeExtension A P` satisfying the same section property. -/
theorem inducedEmbedding_of_weakSubstructure_lift {L : Language.{u, v}} [L.IsRelational]
    {A : Type w} [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A))
    (N : Subgroup (FreeGroup ι)) [N.Normal]
    (S : Set (QuotientExtension A P N))
    (φ : WeakSubstructure.ofSubset L S →[L] FreeExtension A P)
    (hsec : ∀ u : WeakSubstructure.ofSubset L S, quotientProj A P N (φ u) = u.1) :
    ∃ ψ : WeakSubstructure.ofSubset L S ↪[L] FreeExtension A P,
      ψ.toHom = φ ∧
      ∀ u : WeakSubstructure.ofSubset L S, quotientProj A P N (ψ u) = u.1 :=
  ⟨WeakSubstructure.embeddingOfOfSubsetSection (quotientProj A P N) φ hsec, rfl, hsec⟩

/-- If every finite weak substructure `U` of `QuotientExtension A P N` with `relWeight L U ≤ n`
lifts as a homomorphism over `quotientProj A P N`, then every finite subset `S` whose signature
weight bound `|S| + ∑_{(k, R)} |S|^k` is at most `n` lifts to an induced `L`-embedding into
`FreeExtension A P`. -/
theorem inducedEmbedding_of_relWeight_lift {L : Language.{u, v}} [L.IsRelational]
    [Fintype (Σ k, L.Relations k)]
    {A : Type w} [L.Structure A] {ι : Type w'} (P : ι → (A ≃ₚ[L] A))
    (N : Subgroup (FreeGroup ι)) [N.Normal] (n : ℕ)
    (hlift : ∀ (U : L.WeakSubstructure (QuotientExtension A P N)) [Finite U],
      relWeight L U ≤ n →
      ∃ φ : U →[L] FreeExtension A P, ∀ u : U, quotientProj A P N (φ u) = u.1)
    (S : Set (QuotientExtension A P N)) [Finite S]
    (hS : Nat.card S + ∑ kr : Σ k, L.Relations k, (Nat.card S) ^ kr.1 ≤ n) :
    ∃ ψ : WeakSubstructure.ofSubset L S ↪[L] FreeExtension A P,
      ∀ u : WeakSubstructure.ofSubset L S, quotientProj A P N (ψ u) = u.1 := by
  have _ : Finite (WeakSubstructure.ofSubset L S) := ‹Finite S›
  have hwt : relWeight L (WeakSubstructure.ofSubset L S) ≤ n :=
    (relWeight_ofSubset_le_of_card_le L S (le_refl _)).trans hS
  obtain ⟨φ, hsec⟩ := hlift (WeakSubstructure.ofSubset L S) hwt
  exact ⟨WeakSubstructure.embeddingOfOfSubsetSection (quotientProj A P N) φ hsec, hsec⟩

end InducedLifting

/-! ### 5. Sharpness counterexamples -/

section Sharpness

/-- Sharpness counterexample for the normal finite-index quotient `N = ⊤` on
`SimpleGraph.pathGraph 3` (`Fin 3`): mapping edge `{0, 1}` to `{1, 2}` makes `quotientSeedHom`
non-injective in `QuotientExtension (Fin 3) P ⊤`. -/
theorem not_quotientSeedHom_injective_top_finThree :
    ∃ (P : Unit → (@PartialEquiv Language.graph (Fin 3) (Fin 3)
      (SimpleGraph.pathGraph 3).structure (SimpleGraph.pathGraph 3).structure)),
      (⊤ : Subgroup (FreeGroup Unit)).Normal ∧
      (⊤ : Subgroup (FreeGroup Unit)).FiniteIndex ∧
      ¬ Function.Injective (@quotientSeedHom Language.graph _ (Fin 3)
        (SimpleGraph.pathGraph 3).structure Unit P ⊤ _) := by
  let _ := (SimpleGraph.pathGraph 3).structure
  let domS : Language.graph.Substructure (Fin 3) :=
    Substructure.closure Language.graph ({0, 1} : Set (Fin 3))
  let codS : Language.graph.Substructure (Fin 3) :=
    Substructure.closure Language.graph ({1, 2} : Set (Fin 3))
  let fEquiv : domS ≃[Language.graph] codS :=
    { toFun := fun ⟨x, hx⟩ ↦
        if x = 0 then ⟨1, by simp [codS]⟩ else ⟨2, by simp [codS]⟩
      invFun := fun ⟨y, hy⟩ ↦
        if y = 1 then ⟨0, by simp [domS]⟩ else ⟨1, by simp [domS]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        have hx' : x = 0 ∨ x = 1 := by
          rw [Substructure.mem_closure_iff_of_isRelational] at hx
          simpa using hx
        rcases hx' with rfl | rfl <;> simp
      right_inv := fun ⟨y, hy⟩ ↦ by
        have hy' : y = 1 ∨ y = 2 := by
          rw [Substructure.mem_closure_iff_of_isRelational] at hy
          simpa using hy
        rcases hy' with rfl | rfl <;> simp
      map_fun' := fun {n} fn ↦ isEmptyElim fn
      map_rel' := fun {n} r t ↦ by
        match n, r with
        | 2, .adj =>
          have ht0 : (t 0).1 = 0 ∨ (t 0).1 = 1 := by
            have h0 := (t 0).2
            rw [Substructure.mem_closure_iff_of_isRelational] at h0
            simpa using h0
          have ht1 : (t 1).1 = 0 ∨ (t 1).1 = 1 := by
            have h1 := (t 1).2
            rw [Substructure.mem_closure_iff_of_isRelational] at h1
            simpa using h1
          change (SimpleGraph.pathGraph 3).Adj _ _ ↔ (SimpleGraph.pathGraph 3).Adj _ _
          rcases ht0 with h0 | h0 <;> rcases ht1 with h1 | h1 <;>
            simp [h0, h1, SimpleGraph.pathGraph_adj] }
  let P : Unit → (Fin 3 ≃ₚ[Language.graph] Fin 3) := fun _ ↦ ⟨domS, codS, fEquiv⟩
  refine ⟨P, inferInstance, inferInstance, fun hinj ↦ ?_⟩
  have hx0 : (0 : Fin 3) ∈ (P ()).dom := by simp [P, domS]
  have hstep :=
    rightMul_seedHom_of_mem_dom (Fin 3) P (QuotientGroup.mk' (⊤ : Subgroup _)) (i := ()) hx0
  have htop : (QuotientGroup.mk' (⊤ : Subgroup (FreeGroup Unit))) (FreeGroup.of ()) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_top _)
  rw [htop, groupExtension.rightMul_one] at hstep
  change (quotientSeedHom (Fin 3) P ⊤) 0 = (quotientSeedHom (Fin 3) P ⊤) 1 at hstep
  have h01 : (0 : Fin 3) = 1 := hinj hstep
  exact absurd h01 (by decide)

/-- Sharpness counterexample distinguishing weak-substructure lifting from induced-substructure
lifting: on `⊤ : SimpleGraph (Fin 2)` with empty index `Empty` and `N = ⊥`, the edgeless weak
substructure `U` on `Set.univ` has weight `2` and lifts as a homomorphism
`φ : U →[Language.graph] FreeExtension (Fin 2) P` over `quotientProj`, yet no
`Language.graph`-embedding `U ↪[Language.graph] FreeExtension (Fin 2) P` exists. -/
theorem not_embedding_of_weakSubstructure_lift :
    ∃ (P : Empty → (@PartialEquiv Language.graph (Fin 2) (Fin 2)
        (⊤ : SimpleGraph (Fin 2)).structure (⊤ : SimpleGraph (Fin 2)).structure))
      (U : @WeakSubstructure Language.graph
        (@QuotientExtension Language.graph (Fin 2) (⊤ : SimpleGraph (Fin 2)).structure
          Empty P (⊥ : Subgroup (FreeGroup Empty)) _)
        _ (@instStructureGroupExtension Language.graph _ (Fin 2)
          (⊤ : SimpleGraph (Fin 2)).structure Empty P _ _ _)),
      @relWeight Language.graph U U.str = 2 ∧
      (∃ φ : @Hom Language.graph U
          (@FreeExtension Language.graph (Fin 2) (⊤ : SimpleGraph (Fin 2)).structure Empty P)
          U.str (@instStructureGroupExtension Language.graph _ (Fin 2)
            (⊤ : SimpleGraph (Fin 2)).structure Empty P _ _ _),
        ∀ u : U,
          @quotientProj Language.graph _ (Fin 2) (⊤ : SimpleGraph (Fin 2)).structure
            Empty P (⊥ : Subgroup (FreeGroup Empty)) _ (φ u) = u.1) ∧
      IsEmpty (@Embedding Language.graph U
        (@FreeExtension Language.graph (Fin 2) (⊤ : SimpleGraph (Fin 2)).structure Empty P)
        U.str (@instStructureGroupExtension Language.graph _ (Fin 2)
          (⊤ : SimpleGraph (Fin 2)).structure Empty P _ _ _)) := by
  let _ := (⊤ : SimpleGraph (Fin 2)).structure
  let P : Empty → (Fin 2 ≃ₚ[Language.graph] Fin 2) := isEmptyElim
  let B := QuotientExtension (Fin 2) P (⊥ : Subgroup (FreeGroup Empty))
  let U : Language.graph.WeakSubstructure B :=
    { carrier := Set.univ
      str :=
        { funMap := fun {_} fn ↦ isEmptyElim fn
          RelMap := fun {_} _ _ ↦ False }
      map_rel := fun _ _ h ↦ False.elim h }
  let _ : Language.graph.Structure U := U.str
  obtain ⟨N, hNorm, hFin, hinj, hrefl, hlift⟩ :=
    finiteExtension_local_lifting_isEmpty_index P
  have hN : N = ⊥ := Subsingleton.elim N ⊥
  subst hN
  refine ⟨P, U, ?_, hlift U, ⟨fun ψ ↦ ?_⟩⟩
  · rw [relWeight_def]
    have hiso : ∀ u : U, IsIsolated Language.graph u := fun u {_} _ _ hf ↦ False.elim hf
    have h1 : Nat.card {u : U // IsIsolated Language.graph u} = Nat.card U :=
      Nat.card_congr (Equiv.subtypeUnivEquiv hiso)
    have hU : Nat.card U = 2 := by
      have eU : U ≃ B := Equiv.Set.univ B
      have hcardB : Nat.card B = 2 := by
        have eB : B ≃ Fin 2 :=
          { toFun := Quotient.lift (fun p ↦ p.1) fun _ _ h ↦ by
              induction h with
              | rel _ _ hstep => cases hstep with | step i => exact isEmptyElim i
              | refl _ => rfl
              | symm _ _ _ ih => exact ih.symm
              | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
            invFun := fun a ↦ quotientSeedHom (Fin 2) P ⊥ a
            left_inv := fun y ↦ by
              induction y using groupExtension.ind with
              | h a q =>
                obtain ⟨g, rfl⟩ := Quotient.exists_rep q
                rw [Subsingleton.elim g 1]
                rfl
            right_inv := fun _ ↦ rfl }
        rw [Nat.card_congr eB, Nat.card_fin]
      rw [Nat.card_congr eU, hcardB]
    have h2 :
        IsEmpty {p : Σ (kr : Σ k, Language.graph.Relations k), Fin kr.1 → U //
          Structure.RelMap p.1.2 p.2} :=
      ⟨fun ⟨_, hf⟩ ↦ hf⟩
    rw [h1, hU, Nat.card_of_isEmpty, add_zero]
  · let u₀ : U := ⟨quotientSeedHom (Fin 2) P ⊥ 0, Set.mem_univ _⟩
    let u₁ : U := ⟨quotientSeedHom (Fin 2) P ⊥ 1, Set.mem_univ _⟩
    have hu_ne : u₀ ≠ u₁ := by
      intro heq
      have h01 : (0 : Fin 2) = 1 := hinj (congrArg Subtype.val heq)
      exact absurd h01 (by decide)
    have hψ_ne : ψ u₀ ≠ ψ u₁ := fun h ↦ hu_ne (ψ.injective h)
    obtain ⟨a₀, g₀, ha₀⟩ :
        ∃ a₀ g₀, ψ u₀ = groupExtension.mk (Fin 2) P (MonoidHom.id _) (a₀, g₀) := by
      induction ψ u₀ using groupExtension.ind with
      | h a g => exact ⟨a, g, rfl⟩
    obtain ⟨a₁, g₁, ha₁⟩ :
        ∃ a₁ g₁, ψ u₁ = groupExtension.mk (Fin 2) P (MonoidHom.id _) (a₁, g₁) := by
      induction ψ u₁ using groupExtension.ind with
      | h a g => exact ⟨a, g, rfl⟩
    have hg₀ : g₀ = 1 := Subsingleton.elim g₀ 1
    have hg₁ : g₁ = 1 := Subsingleton.elim g₁ 1
    subst hg₀; subst hg₁
    have ha_ne : a₀ ≠ a₁ := by
      intro h
      subst h
      exact hψ_ne (ha₀.trans ha₁.symm)
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj a₀ a₁ := ha_ne
    have hrel_free : Structure.RelMap adj ![ψ u₀, ψ u₁] := by
      refine (relMap_groupExtension_iff (Fin 2) P (MonoidHom.id _) adj ![ψ u₀, ψ u₁]).2
        ⟨1, ![a₀, a₁], hadj, fun j ↦ ?_⟩
      fin_cases j
      · exact ha₀
      · exact ha₁
    have hrel_u : Structure.RelMap adj ![u₀, u₁] :=
      (ψ.map_rel adj ![u₀, u₁]).1 (by
        have hcomp : ψ ∘ ![u₀, u₁] = ![ψ u₀, ψ u₁] := by ext j; fin_cases j <;> rfl
        rw [hcomp]
        exact hrel_free)
    exact hrel_u

end Sharpness

end PaperLib.ModelTheory.FiniteExtension
