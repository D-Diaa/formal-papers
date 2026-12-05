module

public import PaperLib.ModelTheory.MultiSorted.ElementaryMap

import PaperLib.ModelTheory.MultiSorted.ElementaryAmalgamation

/-!
# Change of Sort Base, Hetero-Sorted Morphisms, and Syntactic Pushforward

This module develops contravariant sort pullbacks of multi-sorted languages, structures, morphisms,
and substructures along arbitrary sort maps `ρ : S₁ → S₂`, hetero-sorted language morphisms
(`SortLHom`) and equivalences (`SortLEquiv`), covariant pushforward of variable families
(`PushVar`), bound-variable contexts, terms, bounded formulas, formulas, sentences, and theories,
unconditional Tarski satisfaction equivalence, pullback of elementary equivalence and elementary
embeddings, and the sharp satisfiability dichotomy between injective and non-injective sort maps.

## Main declarations

- `FirstOrder.MSLanguage.comapSort`, `FirstOrder.MSLanguage.LHom.comapSort`,
  `FirstOrder.MSLanguage.LEquiv.comapSort`, `FirstOrder.MSLanguage.SortLHom`,
  `FirstOrder.MSLanguage.SortLHom.IsSortInjective`, `FirstOrder.MSLanguage.SortLEquiv`,
  `FirstOrder.MSLanguage.restrictSorts`: sort pullbacks and hetero-sorted language morphisms.
- `FirstOrder.MSLanguage.MSStructure.comapSort`, `FirstOrder.MSLanguage.SortLHom.reduct`,
  `FirstOrder.MSLanguage.MSStructure.restrictSorts`, `FirstOrder.MSLanguage.Hom.comapSort`,
  `FirstOrder.MSLanguage.Embedding.comapSort`, `FirstOrder.MSLanguage.Equiv.comapSort`,
  `FirstOrder.MSLanguage.Substructure.comapSort`: sort pullbacks of structures, morphisms, and
  substructures.
- `FirstOrder.MSLanguage.PushVar`, `FirstOrder.MSLanguage.PushVar.equivVal`,
  `FirstOrder.MSLanguage.BVar.mapSort`, `FirstOrder.MSLanguage.BVar.mapSortValEquiv`,
  `FirstOrder.MSLanguage.MSTerm.mapSort`, `FirstOrder.MSLanguage.MSTerm.mapSortBound`,
  `FirstOrder.MSLanguage.MSBoundedFormula.mapSort`, `FirstOrder.MSLanguage.MSFormula.mapSort`,
  `FirstOrder.MSLanguage.MSSentence.mapSort`, `FirstOrder.MSLanguage.MSTheory.mapSort`,
  `FirstOrder.MSLanguage.SortLHom.onSentence`, `FirstOrder.MSLanguage.SortLHom.onTheory`:
  syntactic pushforward across sort maps and hetero-sorted morphisms.
- `FirstOrder.MSLanguage.MSTerm.realize_mapSort`,
  `FirstOrder.MSLanguage.MSBoundedFormula.realize_mapSort`,
  `FirstOrder.MSLanguage.MSSentence.realize_mapSort_iff`,
  `FirstOrder.MSLanguage.SortLHom.realize_onSentence_iff`,
  `FirstOrder.MSLanguage.SortLHom.models_onTheory_iff`,
  `FirstOrder.MSLanguage.ElementarilyEquivalent.reductSortLHom`,
  `FirstOrder.MSLanguage.ElementaryEmbedding.comapSort`,
  `FirstOrder.MSLanguage.SortLHom.reductElementaryEmbedding`,
  `FirstOrder.MSLanguage.MSTheory.isSatisfiable_iff_isSatisfiable_mapSort`,
  `FirstOrder.MSLanguage.sortCollapseTheory`,
  `FirstOrder.MSLanguage.exists_isSatisfiable_and_not_isSatisfiable_mapSort_of_not_injective`,
  `FirstOrder.MSLanguage.injective_iff_forall_isSatisfiable_mapSort`: change-of-sort satisfaction,
  elementary pullbacks, and the injective vs. non-injective satisfiability dichotomy.
-/

@[expose] public section

section SortPullbackLanguages

universe u v u₁ v₁ u₂ v₂ u₂' v₂' u₂'' v₂'' u₃ v₃ u₄ v₄ w w₁ w₂ w₃ w₄

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage

variable {S : Type w} {S₁ : Type w₁} {S₂ : Type w₂} {S₃ : Type w₃} {S₄ : Type w₄}

/-- Contravariant sort pullback `ρ^* L₂` of `L₂` over `S₂` along `ρ : S₁ → S₂`. -/
def comapSort (ρ : S₁ → S₂) (L₂ : MSLanguage.{u, v, w₂} S₂) : MSLanguage.{u, v, w₁} S₁ :=
  ⟨fun n σ s ↦ L₂.Functions n (ρ ∘ σ) (ρ s), fun n σ ↦ L₂.Relations n (ρ ∘ σ)⟩

/-- Definitional unfolding of `L₂.comapSort ρ`. -/
lemma comapSort_def (ρ : S₁ → S₂) (L₂ : MSLanguage.{u, v, w₂} S₂) :
    L₂.comapSort ρ = ⟨fun n σ s ↦ L₂.Functions n (ρ ∘ σ) (ρ s), fun n σ ↦ L₂.Relations n (ρ ∘ σ)⟩ :=
  rfl

/-- Function symbols of `L₂.comapSort ρ` at profile `(n, σ, s)`. -/
@[simp, grind =] lemma comapSort_functions (ρ : S₁ → S₂) (L₂ : MSLanguage.{u, v, w₂} S₂)
    (n : ℕ) (σ : Fin n → S₁) (s : S₁) :
    (L₂.comapSort ρ).Functions n σ s = L₂.Functions n (ρ ∘ σ) (ρ s) := rfl

/-- Relation symbols of `L₂.comapSort ρ` at profile `(n, σ)`. -/
@[simp, grind =] lemma comapSort_relations (ρ : S₁ → S₂) (L₂ : MSLanguage.{u, v, w₂} S₂)
    (n : ℕ) (σ : Fin n → S₁) : (L₂.comapSort ρ).Relations n σ = L₂.Relations n (ρ ∘ σ) := rfl

/-- Pulling back a language along the identity sort map returns the original language. -/
@[simp, grind =] theorem comapSort_id (L : MSLanguage.{u, v, w} S) : L.comapSort _root_.id = L :=
  rfl

/-- Contravariant functoriality of `MSLanguage.comapSort` under sort-map composition. -/
@[simp, grind =] theorem comapSort_comp (τ : S₂ → S₃) (ρ : S₁ → S₂)
    (L₃ : MSLanguage.{u, v, w₃} S₃) : L₃.comapSort (τ ∘ ρ) = (L₃.comapSort τ).comapSort ρ := rfl

/-- Pulling back the empty language along `ρ` yields the empty language over `S₁`. -/
@[simp, grind =] lemma empty_comapSort (ρ : S₁ → S₂) :
    (MSLanguage.empty.{u, v, w₂} S₂).comapSort ρ = MSLanguage.empty.{u, v, w₁} S₁ := rfl

/-- Sort pullback preserves relational multi-sorted languages. -/
theorem IsRelational.comapSort {L₂ : MSLanguage.{u, v, w₂} S₂} (h : L₂.IsRelational)
    (ρ : S₁ → S₂) : (L₂.comapSort ρ).IsRelational := fun n σ s ↦ h n (ρ ∘ σ) (ρ s)

/-- Sort pullback preserves algebraic multi-sorted languages. -/
theorem IsAlgebraic.comapSort {L₂ : MSLanguage.{u, v, w₂} S₂} (h : L₂.IsAlgebraic)
    (ρ : S₁ → S₂) : (L₂.comapSort ρ).IsAlgebraic := fun n σ ↦ h n (ρ ∘ σ)

/-- Canonical fixed-sort language equivalence between sort pullbacks along equal sort maps. -/
def comapSortCongr {ρ₁ ρ₂ : S₁ → S₂} (h : ρ₁ = ρ₂) (L₂ : MSLanguage.{u, v, w₂} S₂) :
    L₂.comapSort ρ₁ ≃ᴸ L₂.comapSort ρ₂ := h ▸ LEquiv.refl (L₂.comapSort ρ₁)

/-- Restricts `L` over `S` to a sort subset `S₀ : Set S` along `Subtype.val : ↥S₀ → S`. -/
def restrictSorts (S₀ : Set S) (L : MSLanguage.{u, v, w} S) : MSLanguage.{u, v, w} ↥S₀ :=
  L.comapSort Subtype.val

/-- Definitional unfolding of `L.restrictSorts S₀`. -/
lemma restrictSorts_def (S₀ : Set S) (L : MSLanguage.{u, v, w} S) :
    L.restrictSorts S₀ = L.comapSort Subtype.val := rfl

/-- Function symbols of `L.restrictSorts S₀` at profile `(n, σ, s)`. -/
@[simp, grind =] lemma restrictSorts_functions (S₀ : Set S) (L : MSLanguage.{u, v, w} S)
    (n : ℕ) (σ : Fin n → ↥S₀) (s : ↥S₀) :
    (L.restrictSorts S₀).Functions n σ s = L.Functions n (Subtype.val ∘ σ) s.1 := rfl

/-- Relation symbols of `L.restrictSorts S₀` at profile `(n, σ)`. -/
@[simp, grind =] lemma restrictSorts_relations (S₀ : Set S) (L : MSLanguage.{u, v, w} S)
    (n : ℕ) (σ : Fin n → ↥S₀) :
    (L.restrictSorts S₀).Relations n σ = L.Relations n (Subtype.val ∘ σ) := rfl

/-- Induced fixed-sort morphism `L₂.comapSort ρ →ᴸ L₂'.comapSort ρ` pulled back along `ρ`. -/
@[simps] def LHom.comapSort (ρ : S₁ → S₂) {L₂ : MSLanguage.{u₂, v₂, w₂} S₂}
    {L₂' : MSLanguage.{u₂', v₂', w₂} S₂} (ψ : L₂ →ᴸ L₂') :
    L₂.comapSort ρ →ᴸ L₂'.comapSort ρ := ⟨fun f ↦ ψ.onFunction f, fun r ↦ ψ.onRelation r⟩

/-- Definitional unfolding of `LHom.comapSort`. -/
lemma LHom.comapSort_def (ρ : S₁ → S₂) {L₂ : MSLanguage.{u₂, v₂, w₂} S₂}
    {L₂' : MSLanguage.{u₂', v₂', w₂} S₂} (ψ : L₂ →ᴸ L₂') :
    ψ.comapSort ρ = ⟨fun f ↦ ψ.onFunction f, fun r ↦ ψ.onRelation r⟩ := rfl

/-- Pulling back the identity language morphism along `ρ` yields the identity morphism. -/
@[simp, grind =] lemma LHom.comapSort_id (ρ : S₁ → S₂) (L₂ : MSLanguage.{u₂, v₂, w₂} S₂) :
    (LHom.id L₂).comapSort ρ = LHom.id (L₂.comapSort ρ) := rfl

/-- Pulling back fixed-sort language morphisms along `ρ` preserves composition. -/
@[simp, grind =] lemma LHom.comapSort_comp (ρ : S₁ → S₂)
    {L₂ : MSLanguage.{u₂, v₂, w₂} S₂} {L₂' : MSLanguage.{u₂', v₂', w₂} S₂}
    {L₂'' : MSLanguage.{u₂'', v₂'', w₂} S₂} (ψ' : L₂' →ᴸ L₂'') (ψ : L₂ →ᴸ L₂') :
    (ψ'.comp ψ).comapSort ρ = (ψ'.comapSort ρ).comp (ψ.comapSort ρ) := rfl

/-- Induced fixed-sort equivalence `L₂.comapSort ρ ≃ᴸ L₂'.comapSort ρ` pulled back along `ρ`. -/
@[simps] def LEquiv.comapSort (ρ : S₁ → S₂) {L₂ : MSLanguage.{u₂, v₂, w₂} S₂}
    {L₂' : MSLanguage.{u₂', v₂', w₂} S₂} (e : L₂ ≃ᴸ L₂') : L₂.comapSort ρ ≃ᴸ L₂'.comapSort ρ :=
  ⟨e.toLHom.comapSort ρ, e.invLHom.comapSort ρ,
    by rw [← LHom.comapSort_comp, e.left_inv, LHom.comapSort_id],
    by rw [← LHom.comapSort_comp, e.right_inv, LHom.comapSort_id]⟩

/-- Hetero-sorted language morphism `Φ = (onSort, toLHom) : (S₁, L₁) → (S₂, L₂)` consisting of a
map of sorts `onSort : S₁ → S₂` and a fixed-sort morphism `toLHom : L₁ →ᴸ L₂.comapSort onSort`. -/
@[ext] structure SortLHom (L₁ : MSLanguage.{u₁, v₁, w₁} S₁)
    (L₂ : MSLanguage.{u₂, v₂, w₂} S₂) : Type (max u₁ v₁ w₁ u₂ v₂ w₂) where
  /-- Underlying map of sort types `S₁ → S₂`. -/
  onSort : S₁ → S₂
  /-- Underlying fixed-sort language morphism `L₁ →ᴸ L₂.comapSort onSort`. -/
  toLHom : L₁ →ᴸ L₂.comapSort onSort

namespace SortLHom

variable {L₁ : MSLanguage.{u₁, v₁, w₁} S₁} {L₂ : MSLanguage.{u₂, v₂, w₂} S₂}
  {L₃ : MSLanguage.{u₃, v₃, w₃} S₃} {L₄ : MSLanguage.{u₄, v₄, w₄} S₄}

variable (L : MSLanguage.{u, v, w} S) in
/-- Identity hetero-sorted language morphism on `(S, L)`. -/
@[simps] protected def id : SortLHom L L := ⟨_root_.id, LHom.id L⟩

/-- `SortLHom L L` is inhabited by `SortLHom.id L`. -/
instance instInhabited {L : MSLanguage.{u, v, w} S} : Inhabited (SortLHom L L) := ⟨SortLHom.id L⟩

/-- Composite of two hetero-sorted language morphisms. -/
@[simps] def comp (Ψ : SortLHom L₂ L₃) (Φ : SortLHom L₁ L₂) : SortLHom L₁ L₃ :=
  ⟨Ψ.onSort ∘ Φ.onSort, (Ψ.toLHom.comapSort Φ.onSort).comp Φ.toLHom⟩

/-- Canonical hetero-sorted morphism `(ρ, id) : (S₁, L₂.comapSort ρ) → (S₂, L₂)`. -/
@[simps] def ofSortMap (ρ : S₁ → S₂) (L₂ : MSLanguage.{u₂, v₂, w₂} S₂) :
    SortLHom (L₂.comapSort ρ) L₂ := ⟨ρ, LHom.id (L₂.comapSort ρ)⟩

/-- Embeds a fixed-sort language morphism `ϕ : L →ᴸ L'` as a hetero-sorted morphism over `id`. -/
@[simps] def ofLHom {L : MSLanguage.{u₁, v₁, w} S} {L' : MSLanguage.{u₂, v₂, w} S}
    (ϕ : L →ᴸ L') : SortLHom L L' := ⟨_root_.id, ϕ⟩

/-- Left identity law for `SortLHom.comp`. -/
@[simp, grind =] theorem id_comp (Φ : SortLHom L₁ L₂) : (SortLHom.id L₂).comp Φ = Φ := rfl

/-- Right identity law for `SortLHom.comp`. -/
@[simp, grind =] theorem comp_id (Φ : SortLHom L₁ L₂) : Φ.comp (SortLHom.id L₁) = Φ := rfl

/-- Associativity of `SortLHom.comp`. -/
@[simp, grind =] theorem comp_assoc (Θ : SortLHom L₃ L₄) (Ψ : SortLHom L₂ L₃)
    (Φ : SortLHom L₁ L₂) : (Θ.comp Ψ).comp Φ = Θ.comp (Ψ.comp Φ) := rfl

/-- A hetero-sorted language morphism `Φ` is sort-injective if `Φ.onSort` is injective. -/
def IsSortInjective (Φ : SortLHom L₁ L₂) : Prop := Function.Injective Φ.onSort

/-- Definitional unfolding of `SortLHom.IsSortInjective`. -/
lemma isSortInjective_def (Φ : SortLHom L₁ L₂) :
    Φ.IsSortInjective ↔ Function.Injective Φ.onSort := Iff.rfl

/-- Characterization of `Φ.IsSortInjective` as `Function.Injective Φ.onSort`. -/
@[simp, grind =] lemma isSortInjective_iff {Φ : SortLHom L₁ L₂} :
    Φ.IsSortInjective ↔ Function.Injective Φ.onSort := Iff.rfl

/-- Identity hetero-sorted morphisms are sort-injective. -/
theorem IsSortInjective.id (L : MSLanguage.{u, v, w} S) :
    (SortLHom.id L).IsSortInjective := Function.injective_id

/-- Sort-injectivity is preserved under composition of hetero-sorted morphisms. -/
nonrec theorem IsSortInjective.comp {Ψ : SortLHom L₂ L₃} {Φ : SortLHom L₁ L₂}
    (hΨ : Ψ.IsSortInjective) (hΦ : Φ.IsSortInjective) : (Ψ.comp Φ).IsSortInjective := hΨ.comp hΦ

/-- Positive witness: `SortLHom` induced by `s ↦ s + 1` on `ULift ℕ` is sort-injective. -/
theorem exists_isSortInjective :
    ∃ S₁ : Type w₁, Nontrivial S₁ ∧ ∃ S₂ : Type w₂, Nontrivial S₂ ∧
      ∃ (L₁ : MSLanguage.{u₁, v₁, w₁} S₁) (L₂ : MSLanguage.{u₂, v₂, w₂} S₂)
      (Φ : SortLHom L₁ L₂), Φ.IsSortInjective :=
  ⟨ULift.{w₁} ℕ, nontrivial_ulift_nat, ULift.{w₂} ℕ, nontrivial_ulift_nat, MSLanguage.empty _,
    binaryRelLang _, ⟨fun s ↦ ULift.up (s.down + 1), ⟨fun f ↦ f.elim, fun r ↦ r.elim⟩⟩,
    fun _ _ h ↦ ULift.ext (Nat.succ.inj (ULift.up.inj h))⟩

/-- Negative witness: `SortLHom` collapsing `ULift ℕ` to a constant sort is not sort-injective. -/
theorem exists_not_isSortInjective :
    ∃ S₁ : Type w₁, Nontrivial S₁ ∧ ∃ S₂ : Type w₂, Nontrivial S₂ ∧
      ∃ (L₁ : MSLanguage.{u₁, v₁, w₁} S₁) (L₂ : MSLanguage.{u₂, v₂, w₂} S₂)
      (Φ : SortLHom L₁ L₂), ¬ Φ.IsSortInjective :=
  ⟨ULift.{w₁} ℕ, nontrivial_ulift_nat, ULift.{w₂} ℕ, nontrivial_ulift_nat, MSLanguage.empty _,
    binaryRelLang _, ⟨fun _ ↦ ULift.up 0, ⟨fun f ↦ f.elim, fun r ↦ r.elim⟩⟩,
    fun h ↦ Nat.zero_ne_one (ULift.up.inj (@h (ULift.up 0) (ULift.up 1) rfl))⟩

end SortLHom

/-- Hetero-sorted language equivalence between `(S₁, L₁)` and `(S₂, L₂)`, bundling a sort bijection
`sortEquiv : S₁ ≃ S₂` and a fixed-sort equivalence `toLEquiv : L₁ ≃ᴸ L₂.comapSort sortEquiv`. -/
@[ext] structure SortLEquiv (L₁ : MSLanguage.{u₁, v₁, w₁} S₁)
    (L₂ : MSLanguage.{u₂, v₂, w₂} S₂) : Type (max u₁ v₁ w₁ u₂ v₂ w₂) where
  /-- Underlying bijection of sort types `S₁ ≃ S₂`. -/
  sortEquiv : S₁ ≃ S₂
  /-- Underlying fixed-sort language equivalence `L₁ ≃ᴸ L₂.comapSort sortEquiv`. -/
  toLEquiv : L₁ ≃ᴸ L₂.comapSort sortEquiv

namespace SortLEquiv

variable {L₁ : MSLanguage.{u₁, v₁, w₁} S₁} {L₂ : MSLanguage.{u₂, v₂, w₂} S₂}
  {L₃ : MSLanguage.{u₃, v₃, w₃} S₃}

/-- Underlying forward hetero-sorted language morphism of a `SortLEquiv`. -/
@[simps] def toSortLHom (e : SortLEquiv L₁ L₂) : SortLHom L₁ L₂ := ⟨e.sortEquiv, e.toLEquiv.toLHom⟩

/-- Every hetero-sorted language equivalence has a sort-injective forward morphism. -/
theorem isSortInjective_toSortLHom (e : SortLEquiv L₁ L₂) :
    e.toSortLHom.IsSortInjective := e.sortEquiv.injective

variable (L : MSLanguage.{u, v, w} S) in
/-- Reflexive hetero-sorted language equivalence on `(S, L)`. -/
@[simps] protected def refl : SortLEquiv L L := ⟨_root_.Equiv.refl S, LEquiv.refl L⟩

/-- Symmetric inverse of a hetero-sorted language equivalence. -/
@[simps! sortEquiv] def symm (e : SortLEquiv L₁ L₂) : SortLEquiv L₂ L₁ :=
  ⟨e.sortEquiv.symm, (comapSortCongr (funext e.sortEquiv.apply_symm_apply) L₂).symm.trans
    (e.toLEquiv.symm.comapSort e.sortEquiv.symm)⟩

/-- Transitive composition of hetero-sorted language equivalences. -/
@[simps] def trans (e₁ : SortLEquiv L₁ L₂) (e₂ : SortLEquiv L₂ L₃) : SortLEquiv L₁ L₃ :=
  ⟨e₁.sortEquiv.trans e₂.sortEquiv, e₁.toLEquiv.trans (e₂.toLEquiv.comapSort e₁.sortEquiv)⟩

/-- `toSortLHom` sends the reflexive equivalence to `SortLHom.id`. -/
@[simp, grind =] lemma toSortLHom_refl (L : MSLanguage.{u, v, w} S) :
    (SortLEquiv.refl L).toSortLHom = SortLHom.id L := rfl

/-- `toSortLHom` sends equivalence composition to `SortLHom.comp`. -/
@[simp, grind =] lemma toSortLHom_trans (e₁ : SortLEquiv L₁ L₂) (e₂ : SortLEquiv L₂ L₃) :
    (e₁.trans e₂).toSortLHom = e₂.toSortLHom.comp e₁.toSortLHom := rfl

end SortLEquiv

end FirstOrder.MSLanguage

end SortPullbackLanguages

section SortPullbackStructuresAndMorphisms

universe u v u₁ v₁ u₂ v₂ u₃ v₃ w w₁ w₂ w₃ w' w₁' w₂' w₃'

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage

variable {S : Type w} {S₁ : Type w₁} {S₂ : Type w₂} {S₃ : Type w₃}

/-- Contravariant sort pullback `ρ^* M` of an `L₂`-structure `M` along `ρ : S₁ → S₂`. -/
@[instance_reducible]
def MSStructure.comapSort (ρ : S₁ → S₂) {L₂ : MSLanguage.{u₂, v₂, w₂} S₂}
    (M : S₂ → Type w') [S' : L₂.MSStructure M] : (L₂.comapSort ρ).MSStructure (M ∘ ρ) :=
  ⟨fun f x ↦ S'.funMap f x, fun r ↦ S'.relMap r⟩

/-- Definitional unfolding of `MSStructure.comapSort`. -/
lemma MSStructure.comapSort_def (ρ : S₁ → S₂) {L₂ : MSLanguage.{u₂, v₂, w₂} S₂}
    (M : S₂ → Type w') [S' : L₂.MSStructure M] :
    MSStructure.comapSort (L₂ := L₂) ρ M = ⟨fun f x ↦ S'.funMap f x, fun r ↦ S'.relMap r⟩ := rfl

/-- Canonical `(L₂.comapSort ρ)`-structure instance on `M ∘ ρ` induced by `[L₂.MSStructure M]`. -/
instance instMSStructureComapSort (ρ : S₁ → S₂) {L₂ : MSLanguage.{u₂, v₂, w₂} S₂}
    (M : S₂ → Type w') [L₂.MSStructure M] : (L₂.comapSort ρ).MSStructure (M ∘ ρ) :=
  MSStructure.comapSort ρ M

/-- Function interpretation in `MSStructure.comapSort ρ M` coincides with `M`. -/
@[simp, grind =] lemma MSStructure.comapSort_funMap (ρ : S₁ → S₂)
    {L₂ : MSLanguage.{u₂, v₂, w₂} S₂} (M : S₂ → Type w') [L₂.MSStructure M]
    {n : ℕ} {σ : Fin n → S₁} {s : S₁} (f : (L₂.comapSort ρ).Functions n σ s)
    (x : ∀ i, (M ∘ ρ) (σ i)) :
    @MSStructure.funMap _ (L₂.comapSort ρ) (M ∘ ρ) (MSStructure.comapSort ρ M) n σ s f x =
      MSStructure.funMap (L := L₂) (M := M) f x := rfl

/-- Relation interpretation in `MSStructure.comapSort ρ M` coincides with `M`. -/
@[simp] lemma MSStructure.comapSort_relMap (ρ : S₁ → S₂)
    {L₂ : MSLanguage.{u₂, v₂, w₂} S₂} (M : S₂ → Type w') [L₂.MSStructure M]
    {n : ℕ} {σ : Fin n → S₁} (r : (L₂.comapSort ρ).Relations n σ) :
    @MSStructure.relMap _ (L₂.comapSort ρ) (M ∘ ρ) (MSStructure.comapSort ρ M) n σ r =
      MSStructure.relMap (L := L₂) (M := M) r := rfl

/-- Pulling back a structure along `_root_.id` returns the original structure instance. -/
@[simp, grind =] lemma MSStructure.comapSort_id {L : MSLanguage.{u, v, w} S}
    (M : S → Type w') [S' : L.MSStructure M] : MSStructure.comapSort (L₂ := L) _root_.id M = S' :=
  rfl

/-- Contravariant functoriality of `MSStructure.comapSort` under sort-map composition. -/
@[simp, grind =] lemma MSStructure.comapSort_comp (τ : S₂ → S₃) (ρ : S₁ → S₂)
    {L₃ : MSLanguage.{u₃, v₃, w₃} S₃} (M : S₃ → Type w') [L₃.MSStructure M] :
    MSStructure.comapSort (L₂ := L₃) (τ ∘ ρ) M =
      @MSStructure.comapSort _ _ ρ (L₃.comapSort τ) (M ∘ τ) (MSStructure.comapSort τ M) := rfl

/-- Hetero-sorted reduct `Φ^* M` of an `L₂`-structure `M` along `Φ : SortLHom L₁ L₂`. -/
@[instance_reducible]
def SortLHom.reduct {L₁ : MSLanguage.{u₁, v₁, w₁} S₁} {L₂ : MSLanguage.{u₂, v₂, w₂} S₂}
    (Φ : SortLHom L₁ L₂) (M : S₂ → Type w') [L₂.MSStructure M] : L₁.MSStructure (M ∘ Φ.onSort) :=
  @LHom.reduct _ L₁ (L₂.comapSort Φ.onSort) Φ.toLHom (M ∘ Φ.onSort)
    (MSStructure.comapSort Φ.onSort M)

/-- Definitional unfolding of `SortLHom.reduct`. -/
lemma SortLHom.reduct_def {L₁ : MSLanguage.{u₁, v₁, w₁} S₁} {L₂ : MSLanguage.{u₂, v₂, w₂} S₂}
    (Φ : SortLHom L₁ L₂) (M : S₂ → Type w') [L₂.MSStructure M] :
    Φ.reduct M = @LHom.reduct _ L₁ (L₂.comapSort Φ.onSort) Φ.toLHom (M ∘ Φ.onSort)
      (MSStructure.comapSort Φ.onSort M) := rfl

/-- Reduct along `SortLHom.id` returns the original structure instance. -/
@[simp, grind =] lemma SortLHom.reduct_id {L : MSLanguage.{u, v, w} S}
    (M : S → Type w') [S' : L.MSStructure M] : (SortLHom.id L).reduct M = S' := rfl

/-- Reduct along `SortLHom.ofSortMap ρ L₂` agrees with `MSStructure.comapSort ρ M`. -/
@[simp, grind =] lemma SortLHom.reduct_ofSortMap (ρ : S₁ → S₂)
    {L₂ : MSLanguage.{u₂, v₂, w₂} S₂} (M : S₂ → Type w') [L₂.MSStructure M] :
    (SortLHom.ofSortMap ρ L₂).reduct M = MSStructure.comapSort ρ M := rfl

/-- Contravariant functoriality of `SortLHom.reduct` under hetero-sorted composition. -/
@[simp, grind =] lemma SortLHom.reduct_comp {L₁ : MSLanguage.{u₁, v₁, w₁} S₁}
    {L₂ : MSLanguage.{u₂, v₂, w₂} S₂} {L₃ : MSLanguage.{u₃, v₃, w₃} S₃}
    (Ψ : SortLHom L₂ L₃) (Φ : SortLHom L₁ L₂) (M : S₃ → Type w') [L₃.MSStructure M] :
    (Ψ.comp Φ).reduct M = @SortLHom.reduct _ _ L₁ L₂ Φ (M ∘ Ψ.onSort) (Ψ.reduct M) := rfl

/-- Restricts an `L`-structure `M` over `S` to a sort subset `S₀ : Set S` along `Subtype.val`. -/
@[instance_reducible]
def MSStructure.restrictSorts (S₀ : Set S) {L : MSLanguage.{u, v, w} S}
    (M : S → Type w') [L.MSStructure M] : (L.restrictSorts S₀).MSStructure (M ∘ Subtype.val) :=
  MSStructure.comapSort Subtype.val M

/-- Definitional unfolding of `MSStructure.restrictSorts`. -/
lemma MSStructure.restrictSorts_def (S₀ : Set S) {L : MSLanguage.{u, v, w} S}
    (M : S → Type w') [L.MSStructure M] :
    MSStructure.restrictSorts (L := L) S₀ M = MSStructure.comapSort (L₂ := L) Subtype.val M := rfl

section MorphismPullbacks

variable {L₂ : MSLanguage.{u₂, v₂, w₂} S₂}
  {M : S₂ → Type w₁'} {N : S₂ → Type w₂'} {P : S₂ → Type w₃'}
  [L₂.MSStructure M] [L₂.MSStructure N] [L₂.MSStructure P]

/-- Contravariant sort pullback `ρ^* h` of an `L₂`-homomorphism `h : M →[L₂] N` along `ρ`. -/
def Hom.comapSort (ρ : S₁ → S₂) (h : M →[L₂] N) :
    @Hom _ (L₂.comapSort ρ) (M ∘ ρ) (N ∘ ρ)
      (MSStructure.comapSort ρ M) (MSStructure.comapSort ρ N) :=
  ⟨fun s ↦ h (ρ s), fun f x ↦ h.map_fun f x, fun r x hx ↦ h.map_rel r x hx⟩

/-- Definitional unfolding of `Hom.comapSort`. -/
lemma Hom.comapSort_def (ρ : S₁ → S₂) (h : M →[L₂] N) :
    h.comapSort ρ = ⟨fun s ↦ h (ρ s), fun f x ↦ h.map_fun f x, fun r x hx ↦ h.map_rel r x hx⟩ := rfl

/-- Evaluation of `h.comapSort ρ` at sort `s` agrees with `h (ρ s)`. -/
@[simp, grind =] lemma Hom.comapSort_toFun (ρ : S₁ → S₂) (h : M →[L₂] N) (s : S₁) (x : M (ρ s)) :
    @Hom.toFun _ _ _ _ _ _ (h.comapSort ρ) s x = h (ρ s) x := rfl

/-- Sort pullback of the identity homomorphism is the identity homomorphism. -/
@[simp, grind =] theorem Hom.comapSort_id (ρ : S₁ → S₂) :
    (Hom.id L₂ M).comapSort ρ = @Hom.id _ _ _ _ := rfl

/-- Sort pullback preserves composition of multi-sorted homomorphisms. -/
@[simp, grind =] theorem Hom.comapSort_comp (ρ : S₁ → S₂) (g : N →[L₂] P) (f : M →[L₂] N) :
    (g.comp f).comapSort ρ = @Hom.comp _ _ _ _ _ _ _ _ (g.comapSort ρ) (f.comapSort ρ) := rfl

/-- Contravariant sort pullback `ρ^* e` of a strong `L₂`-embedding `e : M ↪[L₂] N` along `ρ`. -/
def Embedding.comapSort (ρ : S₁ → S₂) (e : M ↪[L₂] N) :
    @Embedding _ (L₂.comapSort ρ) (M ∘ ρ) (N ∘ ρ)
      (MSStructure.comapSort ρ M) (MSStructure.comapSort ρ N) :=
  ⟨fun s ↦ e.toEmbedding (ρ s), fun f x ↦ e.map_fun f x, fun r x ↦ e.map_rel r x⟩

/-- Definitional unfolding of `Embedding.comapSort`. -/
lemma Embedding.comapSort_def (ρ : S₁ → S₂) (e : M ↪[L₂] N) :
    e.comapSort ρ =
      ⟨fun s ↦ e.toEmbedding (ρ s), fun f x ↦ e.map_fun f x, fun r x ↦ e.map_rel r x⟩ :=
  rfl

/-- Underlying embedding of `e.comapSort ρ` at sort `s` is `e.toEmbedding (ρ s)`. -/
@[simp, grind =] lemma Embedding.comapSort_toEmbedding (ρ : S₁ → S₂) (e : M ↪[L₂] N) (s : S₁) :
    @Embedding.toEmbedding _ _ _ _ _ _ (e.comapSort ρ) s = e.toEmbedding (ρ s) := rfl

/-- Underlying homomorphism of `e.comapSort ρ` is `e.toHom.comapSort ρ`. -/
@[simp, grind =] lemma Embedding.comapSort_toHom (ρ : S₁ → S₂) (e : M ↪[L₂] N) :
    @Embedding.toHom _ _ _ _ _ _ (e.comapSort ρ) = e.toHom.comapSort ρ := rfl

/-- Sort pullback of the reflexive embedding is the reflexive embedding. -/
@[simp, grind =] theorem Embedding.comapSort_refl (ρ : S₁ → S₂) :
    (Embedding.refl L₂ M).comapSort ρ = @Embedding.refl _ _ _ _ := rfl

/-- Sort pullback preserves composition of strong multi-sorted embeddings. -/
@[simp, grind =] theorem Embedding.comapSort_comp (ρ : S₁ → S₂) (g : N ↪[L₂] P) (f : M ↪[L₂] N) :
    (g.comp f).comapSort ρ = @Embedding.comp _ _ _ _ _ _ _ _ (g.comapSort ρ) (f.comapSort ρ) := rfl

/-- Contravariant sort pullback `ρ^* g` of an `L₂`-isomorphism `g : M ≃[L₂] N` along `ρ`. -/
def Equiv.comapSort (ρ : S₁ → S₂) (g : M ≃[L₂] N) :
    @Equiv _ (L₂.comapSort ρ) (M ∘ ρ) (N ∘ ρ)
      (MSStructure.comapSort ρ M) (MSStructure.comapSort ρ N) :=
  ⟨fun s ↦ g.toEquiv (ρ s), fun f x ↦ g.map_fun f x, fun r x ↦ g.map_rel r x⟩

/-- Definitional unfolding of `Equiv.comapSort`. -/
lemma Equiv.comapSort_def (ρ : S₁ → S₂) (g : M ≃[L₂] N) :
    g.comapSort ρ =
      ⟨fun s ↦ g.toEquiv (ρ s), fun f x ↦ g.map_fun f x, fun r x ↦ g.map_rel r x⟩ := rfl

/-- Underlying equivalence of `g.comapSort ρ` at sort `s` is `g.toEquiv (ρ s)`. -/
@[simp, grind =] lemma Equiv.comapSort_toEquiv (ρ : S₁ → S₂) (g : M ≃[L₂] N) (s : S₁) :
    @Equiv.toEquiv _ _ _ _ _ _ (g.comapSort ρ) s = g.toEquiv (ρ s) := rfl

/-- Underlying embedding of `g.comapSort ρ` is `g.toEmbedding.comapSort ρ`. -/
@[simp, grind =] lemma Equiv.comapSort_toEmbedding (ρ : S₁ → S₂) (g : M ≃[L₂] N) :
    @Equiv.toEmbedding _ _ _ _ _ _ (g.comapSort ρ) = g.toEmbedding.comapSort ρ := rfl

/-- Sort pullback of the reflexive isomorphism is the reflexive isomorphism. -/
@[simp, grind =] theorem Equiv.comapSort_refl (ρ : S₁ → S₂) :
    (Equiv.refl L₂ M).comapSort ρ = @Equiv.refl _ _ _ _ := rfl

/-- Sort pullback commutes with inverses of multi-sorted structure isomorphisms. -/
@[simp, grind =] theorem Equiv.comapSort_symm (ρ : S₁ → S₂) (g : M ≃[L₂] N) :
    g.symm.comapSort ρ = @Equiv.symm _ _ _ _ _ _ (g.comapSort ρ) := rfl

/-- Sort pullback preserves composition of multi-sorted structure isomorphisms. -/
@[simp, grind =] theorem Equiv.comapSort_comp (ρ : S₁ → S₂) (g : N ≃[L₂] P) (f : M ≃[L₂] N) :
    (g.comp f).comapSort ρ = @Equiv.comp _ _ _ _ _ _ _ _ (g.comapSort ρ) (f.comapSort ρ) := rfl

end MorphismPullbacks

section SubstructurePullbacks

variable {L₂ : MSLanguage.{u₂, v₂, w₂} S₂} {M : S₂ → Type w'} [L₂.MSStructure M]

/-- Contravariant sort pullback `ρ^* A` of an `L₂`-substructure `A` of `M` along `ρ : S₁ → S₂`. -/
def Substructure.comapSort (ρ : S₁ → S₂) (A : L₂.Substructure M) :
    @Substructure _ (L₂.comapSort ρ) (M ∘ ρ) (MSStructure.comapSort ρ M) :=
  ⟨fun s ↦ A.carrier (ρ s), fun f x hx ↦ A.fun_mem f x hx⟩

/-- Definitional unfolding of `Substructure.comapSort`. -/
lemma Substructure.comapSort_def (ρ : S₁ → S₂) (A : L₂.Substructure M) :
    A.comapSort ρ = ⟨fun s ↦ A.carrier (ρ s), fun f x hx ↦ A.fun_mem f x hx⟩ := rfl

/-- Carrier of `A.comapSort ρ` at sort `s` is `A.carrier (ρ s)`. -/
@[simp, grind =] lemma Substructure.comapSort_carrier (ρ : S₁ → S₂) (A : L₂.Substructure M)
    (s : S₁) : @Substructure.carrier _ _ _ _ (A.comapSort ρ) s = A.carrier (ρ s) := rfl

/-- Membership in `A.comapSort ρ` at sort `s` is membership in `A` at sort `ρ s`. -/
@[simp] lemma Substructure.mem_comapSort (ρ : S₁ → S₂) (A : L₂.Substructure M)
    {s : S₁} {x : M (ρ s)} :
    x ∈ @Substructure.carrier _ _ _ _ (A.comapSort ρ) s ↔ x ∈ A.carrier (ρ s) := Iff.rfl

/-- `Substructure.comapSort` is monotone with respect to substructure inclusion. -/
theorem Substructure.comapSort_mono (ρ : S₁ → S₂) {A B : L₂.Substructure M} (h : A ≤ B) :
    @LE.le _ (@Substructure.instPartialOrder _ _ _ _).toLE (A.comapSort ρ) (B.comapSort ρ) :=
  fun s ↦ h (ρ s)

/-- Along a surjective sort map `ρ`, `Substructure.comapSort ρ` reflects and preserves inclusion. -/
theorem Substructure.comapSort_le_iff_of_surjective {ρ : S₁ → S₂} (hρ : Function.Surjective ρ)
    {A B : L₂.Substructure M} :
    @LE.le _ (@Substructure.instPartialOrder _ _ _ _).toLE (A.comapSort ρ) (B.comapSort ρ) ↔
      A ≤ B := ⟨fun h t ↦ by obtain ⟨s, rfl⟩ := hρ t; exact h s, Substructure.comapSort_mono ρ⟩

/-- `Substructure.comapSort` preserves the top substructure `⊤`. -/
@[simp, grind =] theorem Substructure.comapSort_top (ρ : S₁ → S₂) :
    (⊤ : L₂.Substructure M).comapSort ρ =
      @Top.top _ (@Substructure.instCompleteLattice _ _ _ _).toTop := by
  let _ : (L₂.comapSort ρ).MSStructure (M ∘ ρ) := MSStructure.comapSort ρ M
  exact Substructure.ext (funext fun s ↦ by simp)

/-- `Substructure.comapSort` preserves binary intersections `⊓` of substructures. -/
@[simp, grind =] theorem Substructure.comapSort_inf (ρ : S₁ → S₂) (A B : L₂.Substructure M) :
    (A ⊓ B).comapSort ρ = @Min.min _ (@Substructure.instCompleteLattice _ _ _ _).toMin
      (A.comapSort ρ) (B.comapSort ρ) := by
  let _ : (L₂.comapSort ρ).MSStructure (M ∘ ρ) := MSStructure.comapSort ρ M
  exact Substructure.ext (funext fun s ↦ by simp)

/-- `Substructure.comapSort` preserves arbitrary set infima `sInf`. -/
theorem Substructure.comapSort_sInf (ρ : S₁ → S₂) (𝒜 : Set (L₂.Substructure M)) :
    (sInf 𝒜).comapSort ρ = @sInf _ (@Substructure.instCompleteLattice _ _ _ _).toInfSet
      (Substructure.comapSort ρ '' 𝒜) := by
  let _ : (L₂.comapSort ρ).MSStructure (M ∘ ρ) := MSStructure.comapSort ρ M
  exact Substructure.ext (funext fun s ↦ by simp)

/-- `Substructure.comapSort` preserves arbitrary indexed infima `⨅`. -/
theorem Substructure.comapSort_iInf {ι : Sort*} (ρ : S₁ → S₂) (A : ι → L₂.Substructure M) :
    (⨅ i, A i).comapSort ρ = @iInf _ _ (@Substructure.instCompleteLattice _ _ _ _).toInfSet
      (fun i ↦ (A i).comapSort ρ) := by
  let _ : (L₂.comapSort ρ).MSStructure (M ∘ ρ) := MSStructure.comapSort ρ M
  exact Substructure.ext (funext fun s ↦ by simp)

private lemma bot_carrier_eq_empty_of_isRelational {L : MSLanguage.{u, v, w} S}
    {N : S → Type w'} [L.MSStructure N] (hL : L.IsRelational) (s : S) :
    (⊥ : L.Substructure N).carrier s = ∅ := by
  let E : L.Substructure N := ⟨fun _ ↦ ∅, fun {n σ r} f _ _ ↦ (hL n σ r).elim f⟩
  exact Set.eq_empty_of_subset ((Substructure.le_iff.mp (bot_le : (⊥ : L.Substructure N) ≤ E)) s)
    rfl

/-- Over a relational language `L₂`, `Substructure.comapSort` preserves `⊥` along any `ρ`. -/
theorem Substructure.comapSort_bot_of_isRelational (ρ : S₁ → S₂) (hL : L₂.IsRelational) :
    (⊥ : L₂.Substructure M).comapSort ρ =
      @Bot.bot _ (@Substructure.instCompleteLattice _ _ _ _).toBot := by
  let _ : (L₂.comapSort ρ).MSStructure (M ∘ ρ) := MSStructure.comapSort ρ M
  refine Substructure.ext (funext fun s ↦ ?_)
  rw [Substructure.comapSort_carrier, bot_carrier_eq_empty_of_isRelational hL (ρ s),
    bot_carrier_eq_empty_of_isRelational (hL.comapSort ρ) s]

/-- Along any surjective sort map `ρ`, `Substructure.comapSort` preserves `⊥` unconditionally. -/
theorem Substructure.comapSort_bot_of_surjective {ρ : S₁ → S₂} (hρ : Function.Surjective ρ) :
    (⊥ : L₂.Substructure M).comapSort ρ =
      @Bot.bot _ (@Substructure.instCompleteLattice _ _ _ _).toBot := by
  let _ : (L₂.comapSort ρ).MSStructure (M ∘ ρ) := MSStructure.comapSort ρ M
  refine le_antisymm ?_ bot_le
  let B₀ : (L₂.comapSort ρ).Substructure (M ∘ ρ) := ⊥
  let C : L₂.Substructure M :=
    { carrier := fun t ↦
        { y : M t | ∀ (s : S₁) (hs : ρ s = t), cast (congrArg M hs.symm) y ∈ B₀.carrier s }
      fun_mem := fun {n τ t} f x hx s hs ↦ by
        subst hs; choose σ hσ using fun i ↦ hρ (τ i)
        have hτ : ρ ∘ σ = τ := funext hσ; subst hτ
        exact B₀.fun_mem f x fun i ↦ hx i (σ i) rfl }
  exact fun s _ hy ↦ (bot_le : (⊥ : L₂.Substructure M) ≤ C) (ρ s) hy s rfl

end SubstructurePullbacks

/-- Counterexample showing that for non-surjective injective sort maps over non-relational
languages on nontrivial sorts and carriers, `(⊥ : L₂.Substructure M).comapSort ρ ≠ ⊥`. -/
theorem Substructure.exists_comapSort_bot_ne_bot :
    ∃ S₁ : Type w₁, Nontrivial S₁ ∧ ∃ S₂ : Type w₂, Nontrivial S₂ ∧
      ∃ ρ : S₁ → S₂, Function.Injective ρ ∧
      ∃ (L₂ : MSLanguage.{u₂, v₂, w₂} S₂) (M : S₂ → Type w'), (∀ t, Nontrivial (M t)) ∧
      ∃ instM : L₂.MSStructure M,
      @Substructure.comapSort S₁ S₂ L₂ M instM ρ
        (@Bot.bot _ (@Substructure.instCompleteLattice S₂ L₂ M instM).toBot) ≠
      @Bot.bot _ (@Substructure.instCompleteLattice S₁ (L₂.comapSort ρ) (M ∘ ρ)
        (@MSStructure.comapSort S₁ S₂ ρ L₂ M instM)).toBot := by
  let S₁ := ULift.{w₁} ℕ; let S₂ := ULift.{w₂} ℕ
  let ρ : S₁ → S₂ := fun s ↦ ULift.up (s.down + 1)
  have hρ_inj : Function.Injective ρ := fun _ _ h ↦ ULift.ext (Nat.succ.inj (ULift.up.inj h))
  let L₂ : MSLanguage.{u₂, v₂, w₂} S₂ :=
    ⟨fun n σ t ↦ ULift.{u₂} (PLift ((n = 0 ∧ t = ULift.up 0) ∨
      (∃ h : n = 1, σ (h ▸ (0 : Fin 1)) = ULift.up 0 ∧ t = ULift.up 1))), fun _ _ ↦ PEmpty⟩
  let M : S₂ → Type w' := fun _ ↦ ULift.{w'} ℕ
  let instM : L₂.MSStructure M := ⟨fun _ _ ↦ ULift.up 0, fun r ↦ r.elim⟩
  let inst₁ : (L₂.comapSort ρ).MSStructure (M ∘ ρ) := @MSStructure.comapSort S₁ S₂ ρ L₂ M instM
  refine ⟨S₁, nontrivial_ulift_nat, S₂, nontrivial_ulift_nat, ρ, hρ_inj, L₂, M,
    fun _ ↦ nontrivial_ulift_nat, instM, fun heq ↦ ?_⟩
  have hrel₁ : (L₂.comapSort ρ).IsRelational := fun n σ s ↦ ⟨fun f ↦ by
    rcases f.down.down with ⟨_, hs⟩ | ⟨h1, hσ, _⟩
    · exact Nat.succ_ne_zero s.down (ULift.up.inj hs)
    · exact Nat.succ_ne_zero (σ (h1 ▸ (0 : Fin 1))).down (ULift.up.inj hσ)⟩
  have hbot₁ : (⊥ : (L₂.comapSort ρ).Substructure (M ∘ ρ)).carrier (ULift.up 0) = ∅ :=
    bot_carrier_eq_empty_of_isRelational hrel₁ (ULift.up 0)
  have hc : ULift.up 0 ∈ (⊥ : L₂.Substructure M).carrier (ULift.up 0) :=
    (⊥ : L₂.Substructure M).fun_mem (n := 0) (σ := Fin.elim0) (s := ULift.up 0)
      (ULift.up (PLift.up (Or.inl ⟨rfl, rfl⟩))) Fin.elim0 (fun i ↦ i.elim0)
  have hf : ULift.up 0 ∈ (⊥ : L₂.Substructure M).carrier (ULift.up 1) :=
    (⊥ : L₂.Substructure M).fun_mem (n := 1) (σ := fun _ ↦ ULift.up 0) (s := ULift.up 1)
      (ULift.up (PLift.up (Or.inr ⟨rfl, rfl, rfl⟩))) (fun _ ↦ ULift.up 0) (fun _ ↦ hc)
  have hmem : ULift.up 0 ∈ (⊥ : (L₂.comapSort ρ).Substructure (M ∘ ρ)).carrier (ULift.up 0) := by
    rw [← heq]; exact hf
  rw [hbot₁] at hmem; exact hmem

end FirstOrder.MSLanguage

end SortPullbackStructuresAndMorphisms

section SyntaxPushforward

universe u v u₁ v₁ u₂ v₂ w₁ w₂ w' z₁

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage

variable {S₁ : Type w₁} {S₂ : Type w₂}

/-- Covariant pushforward `ρ_! α` of an `S₁`-indexed variable family `α` along `ρ : S₁ → S₂`. -/
inductive PushVar (ρ : S₁ → S₂) (α : S₁ → Type z₁) : S₂ → Type (max w₁ w₂ z₁)
  /-- Canonical insertion `η_s : α s → PushVar ρ α (ρ s)` of a variable of sort `s`. -/
  | mk {s : S₁} : α s → PushVar ρ α (ρ s)

namespace PushVar

/-- Canonical bijection between valuations of `PushVar ρ α` in `M` and `α` in `M ∘ ρ`. -/
@[simps] def equivVal (ρ : S₁ → S₂) (α : S₁ → Type z₁) (M : S₂ → Type w') :
    (∀ t, PushVar ρ α t → M t) ≃ (∀ s, α s → M (ρ s)) where
  toFun v s x := v (ρ s) (.mk x)
  invFun u | _, .mk x => u _ x
  left_inv v := funext fun _ ↦ funext fun y ↦ by cases y; rfl
  right_inv _ := rfl

/-- Inverse evaluation of `PushVar.equivVal` on a pushed-forward variable `.mk x`. -/
@[simp, grind =] lemma equivVal_symm_mk (ρ : S₁ → S₂) (α : S₁ → Type z₁) (M : S₂ → Type w')
    (u : ∀ s, α s → M (ρ s)) {s : S₁} (x : α s) :
    (equivVal ρ α M).symm u (ρ s) (.mk x) = u s x := rfl

/-- Eliminates the pushed-forward empty variable family `PushVar ρ (fun _ ↦ Empty)`. -/
def elimEmpty {ρ : S₁ → S₂} {β : S₂ → Sort*} :
    ∀ {t : S₂}, PushVar ρ (fun _ ↦ Empty) t → β t | _, .mk a => a.elim

/-- Any function out of `PushVar ρ (fun _ ↦ Empty)` equals `fun _ ↦ elimEmpty`. -/
lemma eq_elimEmpty {ρ : S₁ → S₂} {β : S₂ → Sort*}
    (f : ∀ t, PushVar ρ (fun _ ↦ Empty) t → β t) : f = fun _ ↦ elimEmpty :=
  funext fun _ ↦ funext fun x ↦ by cases x with | mk a => exact a.elim

/-- Extracts the `α s` value from `PushVar ρ α t` along `t = ρ s` when `ρ` is injective. -/
def invMkOfInjective {ρ : S₁ → S₂} (hρ : Function.Injective ρ)
    {α : S₁ → Type z₁} {t : S₂} (y : PushVar ρ α t) {s : S₁} (ht : t = ρ s) : α s :=
  match y with | @PushVar.mk _ _ _ _ _ x => hρ ht ▸ x

/-- Along an injective `ρ`, `PushVar.mk` gives a fiber bijection `α s ≃ PushVar ρ α (ρ s)`. -/
def fiberEquivOfInjective {ρ : S₁ → S₂} (hρ : Function.Injective ρ)
    (α : S₁ → Type z₁) (s : S₁) : α s ≃ PushVar ρ α (ρ s) where
  toFun := PushVar.mk
  invFun y := invMkOfInjective hρ y rfl
  left_inv _ := rfl
  right_inv y := by
    have h : ∀ {t : S₂} (z : PushVar ρ α t) (ht : ρ s = t),
        ht ▸ PushVar.mk (invMkOfInjective hρ z ht.symm) = z := by
      intro _ z ht; cases z with | mk _ => cases hρ ht; rfl
    exact h y rfl

/-- Evaluation of `fiberEquivOfInjective` at `x : α s`. -/
@[simp, grind =] lemma fiberEquivOfInjective_apply {ρ : S₁ → S₂} (hρ : Function.Injective ρ)
    (α : S₁ → Type z₁) (s : S₁) (x : α s) : fiberEquivOfInjective hρ α s x = .mk x := rfl

end PushVar

namespace BVar

/-- Positional pushforward of a de Bruijn bound variable along `ρ : S₁ → S₂`. -/
@[simp] def mapSort (ρ : S₁ → S₂) : ∀ {Γ : List S₁} {s : S₁}, BVar Γ s → BVar (Γ.map ρ) (ρ s)
  | _ :: _, _, .zero => .zero
  | _ :: _, _, .succ u => (mapSort ρ u).succ

/-- Reconstructs a bound-context assignment on `Γ.map ρ` in `M` from one on `Γ` in `M ∘ ρ`. -/
def unmapSortVal (ρ : S₁ → S₂) {M : S₂ → Type w'} :
    ∀ (Γ : List S₁), (∀ ⦃s⦄, BVar Γ s → M (ρ s)) → ∀ ⦃t⦄, BVar (Γ.map ρ) t → M t
  | [], _, _, v => nomatch v
  | s₀ :: Γ, ys, _, .zero => ys (@BVar.zero _ s₀ Γ)
  | _ :: Γ, ys, _, .succ v => unmapSortVal ρ Γ (fun ⦃_⦄ u ↦ ys u.succ) v

/-- Constructive equivalence between bound-context assignments on `Γ.map ρ` in `M` and on `Γ` in
`M ∘ ρ`, valid for arbitrary (possibly non-injective) sort maps `ρ : S₁ → S₂`. -/
def mapSortValEquiv (ρ : S₁ → S₂) (Γ : List S₁) (M : S₂ → Type w') :
    (∀ ⦃t⦄, BVar (Γ.map ρ) t → M t) ≃ (∀ ⦃s⦄, BVar Γ s → M (ρ s)) where
  toFun xs _ u := xs (u.mapSort ρ)
  invFun := unmapSortVal ρ Γ
  left_inv := by
    induction Γ with
    | nil => exact fun _ ↦ funext fun _ ↦ funext fun v ↦ nomatch v
    | cons _ Γ ih =>
      intro xs; funext _ v
      cases v with
      | zero => rfl
      | succ w => exact congr_fun (congr_fun (ih fun ⦃_⦄ z ↦ xs z.succ) _) w
  right_inv := by
    induction Γ with
    | nil => exact fun _ ↦ funext fun _ ↦ funext fun u ↦ nomatch u
    | cons _ Γ ih =>
      intro ys; funext _ u
      cases u with
      | zero => rfl
      | succ w => exact congr_fun (congr_fun (ih fun ⦃_⦄ z ↦ ys z.succ) _) w

/-- Forward evaluation of `mapSortValEquiv` at `u : BVar Γ s`. -/
@[simp, grind =] lemma mapSortValEquiv_apply_mapSort (ρ : S₁ → S₂) (Γ : List S₁)
    (M : S₂ → Type w') (xs : ∀ ⦃t⦄, BVar (Γ.map ρ) t → M t) {s : S₁} (u : BVar Γ s) :
    mapSortValEquiv ρ Γ M xs u = xs (u.mapSort ρ) := rfl

/-- Inverse evaluation of `mapSortValEquiv` at `u.mapSort ρ`. -/
@[simp, grind =] lemma mapSortValEquiv_symm_apply_mapSort (ρ : S₁ → S₂) (Γ : List S₁)
    (M : S₂ → Type w') (ys : ∀ ⦃s⦄, BVar Γ s → M (ρ s)) {s : S₁} (u : BVar Γ s) :
    (mapSortValEquiv ρ Γ M).symm ys (u.mapSort ρ) = ys u :=
  congr_fun (congr_fun ((mapSortValEquiv ρ Γ M).right_inv ys) s) u

/-- `mapSortValEquiv` on the empty context sends `BVar.elimNil` to `BVar.elimNil`. -/
@[simp, grind =] lemma mapSortValEquiv_elimNil (ρ : S₁ → S₂) (M : S₂ → Type w') :
    mapSortValEquiv ρ [] M BVar.elimNil = BVar.elimNil := BVar.eq_elimNil _

/-- `(mapSortValEquiv ρ [] M).symm` sends `BVar.elimNil` to `BVar.elimNil`. -/
@[simp, grind =] lemma mapSortValEquiv_symm_elimNil (ρ : S₁ → S₂) (M : S₂ → Type w') :
    (mapSortValEquiv ρ [] M).symm BVar.elimNil = BVar.elimNil := BVar.eq_elimNil _

/-- `mapSortValEquiv` commutes with prepending an element via `BVar.cons`. -/
@[simp, grind =] lemma mapSortValEquiv_cons (ρ : S₁ → S₂) (Γ : List S₁) (M : S₂ → Type w')
    {s₀ : S₁} (a : M (ρ s₀)) (xs : ∀ ⦃t⦄, BVar (Γ.map ρ) t → M t) :
    mapSortValEquiv ρ (s₀ :: Γ) M (BVar.cons a xs) =
      BVar.cons (M := M ∘ ρ) a (mapSortValEquiv ρ Γ M xs) := by funext s u; cases u <;> rfl

/-- `(mapSortValEquiv ρ (s₀ :: Γ) M).symm` commutes with `BVar.cons`. -/
@[simp, grind =] lemma mapSortValEquiv_symm_cons (ρ : S₁ → S₂) (Γ : List S₁) (M : S₂ → Type w')
    {s₀ : S₁} (a : M (ρ s₀)) (ys : ∀ ⦃s⦄, BVar Γ s → M (ρ s)) :
    (mapSortValEquiv ρ (s₀ :: Γ) M).symm (BVar.cons (M := M ∘ ρ) a ys) =
      BVar.cons a ((mapSortValEquiv ρ Γ M).symm ys) :=
  (mapSortValEquiv ρ (s₀ :: Γ) M).injective (by simp)

end BVar

section TermAndFormulaPushforward

variable {L₁ : MSLanguage.{u₁, v₁, w₁} S₁} {L₂ : MSLanguage.{u₂, v₂, w₂} S₂} {α : S₁ → Type z₁}

/-- Covariant pushforward `ρ_* t` of a `(L₂.comapSort ρ)`-term in free variables `α` along `ρ`. -/
@[simp] def MSTerm.mapSort (ρ : S₁ → S₂) :
    ∀ {s : S₁}, (L₂.comapSort ρ).MSTerm α s → L₂.MSTerm (PushVar ρ α) (ρ s)
  | _, .var a => .var (.mk a)
  | _, .func f ts => .func f (fun i ↦ (ts i).mapSort ρ)

/-- Covariant pushforward `ρ_* t` of a `(L₂.comapSort ρ)`-term in `α ⊕ BVar Γ` along `ρ`. -/
@[simp] def MSTerm.mapSortBound (ρ : S₁ → S₂) {Γ : List S₁} :
    ∀ {s : S₁}, (L₂.comapSort ρ).MSTerm (fun r ↦ α r ⊕ BVar Γ r) s →
      L₂.MSTerm (fun t ↦ PushVar ρ α t ⊕ BVar (Γ.map ρ) t) (ρ s)
  | _, .var (Sum.inl a) => .var (Sum.inl (.mk a))
  | _, .var (Sum.inr u) => .var (Sum.inr (u.mapSort ρ))
  | _, .func f ts => .func f (fun i ↦ (ts i).mapSortBound ρ)

/-- Expresses `MSTerm.mapSortBound` as a relabelling of `MSTerm.mapSort`. -/
lemma MSTerm.mapSortBound_eq_relabel_mapSort (ρ : S₁ → S₂) {Γ : List S₁} {s : S₁}
    (t : (L₂.comapSort ρ).MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) :
    t.mapSortBound ρ = (t.mapSort ρ).relabel (fun ⦃_⦄ x ↦
      match x with
      | .mk (Sum.inl a) => Sum.inl (.mk a)
      | .mk (Sum.inr u) => Sum.inr (u.mapSort ρ)) := by
  induction t with | var x => cases x <;> rfl | func _ _ ih => simp [ih]

/-- Covariant pushforward `ρ_* φ` of a `(L₂.comapSort ρ)`-bounded formula along `ρ : S₁ → S₂`. -/
@[simp] def MSBoundedFormula.mapSort (ρ : S₁ → S₂) :
    ∀ {Γ : List S₁}, (L₂.comapSort ρ).MSBoundedFormula α Γ →
      L₂.MSBoundedFormula (PushVar ρ α) (Γ.map ρ)
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (t₁.mapSortBound ρ) (t₂.mapSortBound ρ)
  | _, .rel R ts => .rel R (fun i ↦ (ts i).mapSortBound ρ)
  | _, .imp φ₁ φ₂ => .imp (φ₁.mapSort ρ) (φ₂.mapSort ρ)
  | _, .all s φ => .all (ρ s) (φ.mapSort ρ)

/-- `MSBoundedFormula.mapSort` preserves `⊥`. -/
@[simp, grind =] lemma MSBoundedFormula.mapSort_bot (ρ : S₁ → S₂) {Γ : List S₁} :
    (⊥ : (L₂.comapSort ρ).MSBoundedFormula α Γ).mapSort ρ = ⊥ := rfl

/-- `MSBoundedFormula.mapSort` commutes with negation `∼`. -/
@[simp, grind =] lemma MSBoundedFormula.mapSort_not (ρ : S₁ → S₂) {Γ : List S₁}
    (φ : (L₂.comapSort ρ).MSBoundedFormula α Γ) : (∼φ).mapSort ρ = ∼(φ.mapSort ρ) := rfl

/-- `MSBoundedFormula.mapSort` preserves `⊤`. -/
@[simp, grind =] lemma MSBoundedFormula.mapSort_top (ρ : S₁ → S₂) {Γ : List S₁} :
    (⊤ : (L₂.comapSort ρ).MSBoundedFormula α Γ).mapSort ρ = ⊤ := rfl

/-- `MSBoundedFormula.mapSort` commutes with conjunction `⊓`. -/
@[simp, grind =] lemma MSBoundedFormula.mapSort_inf (ρ : S₁ → S₂) {Γ : List S₁}
    (φ ψ : (L₂.comapSort ρ).MSBoundedFormula α Γ) :
    (φ ⊓ ψ).mapSort ρ = φ.mapSort ρ ⊓ ψ.mapSort ρ := rfl

/-- `MSBoundedFormula.mapSort` commutes with disjunction `⊔`. -/
@[simp, grind =] lemma MSBoundedFormula.mapSort_sup (ρ : S₁ → S₂) {Γ : List S₁}
    (φ ψ : (L₂.comapSort ρ).MSBoundedFormula α Γ) :
    (φ ⊔ ψ).mapSort ρ = φ.mapSort ρ ⊔ ψ.mapSort ρ := rfl

/-- `MSBoundedFormula.mapSort` commutes with existential quantification `ex`. -/
@[simp, grind =] lemma MSBoundedFormula.mapSort_ex (ρ : S₁ → S₂) {Γ : List S₁} (s : S₁)
    (φ : (L₂.comapSort ρ).MSBoundedFormula α (s :: Γ)) :
    (φ.ex s).mapSort ρ = (φ.mapSort ρ).ex (ρ s) := rfl

/-- Covariant pushforward `ρ_* φ` of a `(L₂.comapSort ρ)`-formula along `ρ : S₁ → S₂`. -/
def MSFormula.mapSort (ρ : S₁ → S₂) (φ : (L₂.comapSort ρ).MSFormula α) :
    L₂.MSFormula (PushVar ρ α) := MSBoundedFormula.mapSort ρ φ

/-- Definitional unfolding of `MSFormula.mapSort`. -/
lemma MSFormula.mapSort_def (ρ : S₁ → S₂) (φ : (L₂.comapSort ρ).MSFormula α) :
    MSFormula.mapSort ρ φ = MSBoundedFormula.mapSort ρ φ := rfl

/-- Covariant pushforward `ρ_* θ` of a `(L₂.comapSort ρ)`-sentence along `ρ : S₁ → S₂`. -/
def MSSentence.mapSort (ρ : S₁ → S₂) (θ : (L₂.comapSort ρ).MSSentence) : L₂.MSSentence :=
  (MSBoundedFormula.mapSort ρ θ).relabelFree (fun ⦃_⦄ ↦ PushVar.elimEmpty (β := fun _ ↦ Empty))

/-- Definitional unfolding of `MSSentence.mapSort`. -/
lemma MSSentence.mapSort_def (ρ : S₁ → S₂) (θ : (L₂.comapSort ρ).MSSentence) :
    MSSentence.mapSort ρ θ = (MSBoundedFormula.mapSort ρ θ).relabelFree
      (fun ⦃_⦄ ↦ PushVar.elimEmpty (β := fun _ ↦ Empty)) := rfl

/-- `MSSentence.mapSort` preserves `⊥`. -/
@[simp, grind =] lemma MSSentence.mapSort_bot (ρ : S₁ → S₂) :
    MSSentence.mapSort (L₂ := L₂) ρ ⊥ = ⊥ := rfl

/-- `MSSentence.mapSort` commutes with negation `∼`. -/
@[simp, grind =] lemma MSSentence.mapSort_not (ρ : S₁ → S₂)
    (θ : (L₂.comapSort ρ).MSSentence) : MSSentence.mapSort ρ (∼θ) = ∼(MSSentence.mapSort ρ θ) := rfl

/-- Covariant pushforward `ρ_*(T)` of a `(L₂.comapSort ρ)`-theory along `ρ : S₁ → S₂`. -/
def MSTheory.mapSort (ρ : S₁ → S₂) (T : (L₂.comapSort ρ).MSTheory) : L₂.MSTheory :=
  MSSentence.mapSort ρ '' T

/-- Definitional unfolding of `MSTheory.mapSort`. -/
lemma MSTheory.mapSort_def (ρ : S₁ → S₂) (T : (L₂.comapSort ρ).MSTheory) :
    MSTheory.mapSort ρ T = MSSentence.mapSort ρ '' T := rfl

/-- Membership characterization for `MSTheory.mapSort ρ T`. -/
@[simp, grind =] lemma MSTheory.mem_mapSort {ρ : S₁ → S₂} {T : (L₂.comapSort ρ).MSTheory}
    {ψ : L₂.MSSentence} : ψ ∈ MSTheory.mapSort ρ T ↔ ∃ θ ∈ T, MSSentence.mapSort ρ θ = ψ := Iff.rfl

/-- Translates an `L₁`-bounded formula forward along `Φ : SortLHom L₁ L₂`. -/
def SortLHom.onBoundedFormula (Φ : SortLHom L₁ L₂) {Γ : List S₁}
    (φ : L₁.MSBoundedFormula α Γ) : L₂.MSBoundedFormula (PushVar Φ.onSort α) (Γ.map Φ.onSort) :=
  (Φ.toLHom.onBoundedFormula φ).mapSort Φ.onSort

/-- Definitional unfolding of `SortLHom.onBoundedFormula`. -/
lemma SortLHom.onBoundedFormula_def (Φ : SortLHom L₁ L₂) {Γ : List S₁}
    (φ : L₁.MSBoundedFormula α Γ) :
    Φ.onBoundedFormula φ = (Φ.toLHom.onBoundedFormula φ).mapSort Φ.onSort := rfl

/-- Translates an `L₁`-formula forward along a hetero-sorted morphism `Φ : SortLHom L₁ L₂`. -/
def SortLHom.onFormula (Φ : SortLHom L₁ L₂) (φ : L₁.MSFormula α) :
    L₂.MSFormula (PushVar Φ.onSort α) := MSFormula.mapSort Φ.onSort (Φ.toLHom.onBoundedFormula φ)

/-- Definitional unfolding of `SortLHom.onFormula`. -/
lemma SortLHom.onFormula_def (Φ : SortLHom L₁ L₂) (φ : L₁.MSFormula α) :
    Φ.onFormula φ = MSFormula.mapSort Φ.onSort (Φ.toLHom.onBoundedFormula φ) := rfl

/-- Translates an `L₁`-sentence forward along a hetero-sorted morphism `Φ : SortLHom L₁ L₂`. -/
def SortLHom.onSentence (Φ : SortLHom L₁ L₂) (θ : L₁.MSSentence) : L₂.MSSentence :=
  MSSentence.mapSort Φ.onSort (Φ.toLHom.onSentence θ)

/-- Definitional unfolding of `SortLHom.onSentence`. -/
lemma SortLHom.onSentence_def (Φ : SortLHom L₁ L₂) (θ : L₁.MSSentence) :
    Φ.onSentence θ = MSSentence.mapSort Φ.onSort (Φ.toLHom.onSentence θ) := rfl

/-- `SortLHom.ofSortMap ρ L₂` acts on sentences as `MSSentence.mapSort ρ`. -/
@[simp, grind =] lemma SortLHom.onSentence_ofSortMap (ρ : S₁ → S₂)
    (θ : (L₂.comapSort ρ).MSSentence) :
    (SortLHom.ofSortMap ρ L₂).onSentence θ = MSSentence.mapSort ρ θ :=
  congrArg (MSSentence.mapSort ρ) (LHom.id_onBoundedFormula θ)

/-- Direct image `Φ_*(T)` of an `L₁`-theory along a hetero-sorted morphism `Φ : SortLHom L₁ L₂`. -/
def SortLHom.onTheory (Φ : SortLHom L₁ L₂) (T : L₁.MSTheory) : L₂.MSTheory :=
  MSTheory.mapSort Φ.onSort (Φ.toLHom.onTheory T)

/-- Definitional unfolding of `SortLHom.onTheory`. -/
lemma SortLHom.onTheory_def (Φ : SortLHom L₁ L₂) (T : L₁.MSTheory) :
    Φ.onTheory T = MSTheory.mapSort Φ.onSort (Φ.toLHom.onTheory T) := rfl

/-- Expresses `Φ.onTheory T` as the image `Φ.onSentence '' T`. -/
lemma SortLHom.onTheory_eq_image (Φ : SortLHom L₁ L₂) (T : L₁.MSTheory) :
    Φ.onTheory T = Φ.onSentence '' T := by
  ext ψ; simp [SortLHom.onTheory_def, SortLHom.onSentence_def]

/-- Membership characterization for `Φ.onTheory T`. -/
@[simp, grind =] lemma SortLHom.mem_onTheory {Φ : SortLHom L₁ L₂} {T : L₁.MSTheory}
    {ψ : L₂.MSSentence} : ψ ∈ Φ.onTheory T ↔ ∃ θ ∈ T, Φ.onSentence θ = ψ := by
  rw [SortLHom.onTheory_eq_image]; rfl

/-- `SortLHom.ofSortMap ρ L₂` acts on theories as `MSTheory.mapSort ρ`. -/
@[simp, grind =] lemma SortLHom.onTheory_ofSortMap (ρ : S₁ → S₂)
    (T : (L₂.comapSort ρ).MSTheory) :
    (SortLHom.ofSortMap ρ L₂).onTheory T = MSTheory.mapSort ρ T := by ext ψ; simp

end TermAndFormulaPushforward

end FirstOrder.MSLanguage

end SyntaxPushforward

section SortSatisfactionAndConservativity

universe u v u₁ v₁ u₂ v₂ w₁ w₂ w₁' w₂' z₁

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage

variable {S₁ : Type w₁} {S₂ : Type w₂}

section SatisfactionEquivalence

variable {L₁ : MSLanguage.{u₁, v₁, w₁} S₁} {L₂ : MSLanguage.{u₂, v₂, w₂} S₂}
  {M : S₂ → Type w₁'} {N : S₂ → Type w₂'} [L₂.MSStructure M] [L₂.MSStructure N] {α : S₁ → Type z₁}

/-- Unconditional term-evaluation compatibility between `MSTerm.mapSort ρ t` in `M` and `t` in
`MSStructure.comapSort ρ M`. -/
@[simp, grind =] theorem MSTerm.realize_mapSort (ρ : S₁ → S₂)
    (v : ∀ t, PushVar ρ α t → M t) {s : S₁} (t : (L₂.comapSort ρ).MSTerm α s) :
    (t.mapSort ρ).realize v = @MSTerm.realize _ (L₂.comapSort ρ) (M ∘ ρ)
      (MSStructure.comapSort ρ M) α (PushVar.equivVal ρ α M v) s t := by
  let _ : (L₂.comapSort ρ).MSStructure (M ∘ ρ) := MSStructure.comapSort ρ M
  induction t with
  | var => rfl
  | func f ts ih =>
    have hfun : (MSTerm.func (L := L₂) f (fun i ↦ (ts i).mapSort ρ)).realize v =
        MSStructure.funMap (L := L₂) f (fun i ↦ ((ts i).mapSort ρ).realize v) := rfl
    rw [MSTerm.mapSort, hfun, MSTerm.realize_func, MSStructure.comapSort_funMap]
    exact congrArg (MSStructure.funMap (L := L₂) (M := M) f) (funext ih)

/-- Unconditional term-evaluation compatibility for bounded-context terms `MSTerm.mapSortBound`. -/
@[simp] theorem MSTerm.realize_mapSortBound (ρ : S₁ → S₂) {Γ : List S₁}
    (v : ∀ t, PushVar ρ α t → M t) (xs : ∀ ⦃t⦄, BVar (Γ.map ρ) t → M t)
    {s : S₁} (t : (L₂.comapSort ρ).MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) :
    (t.mapSortBound ρ).realize (fun r ↦ Sum.elim (v r) (@xs r)) =
      @MSTerm.realize _ (L₂.comapSort ρ) (M ∘ ρ) (MSStructure.comapSort ρ M) _
        (fun r ↦ Sum.elim (PushVar.equivVal ρ α M v r)
          (@BVar.mapSortValEquiv _ _ ρ Γ M xs r)) s t := by
  let _ : (L₂.comapSort ρ).MSStructure (M ∘ ρ) := MSStructure.comapSort ρ M
  induction t with
  | var x => cases x <;> rfl
  | func f ts ih =>
    have hfun : (MSTerm.func (L := L₂) f (fun i ↦ (ts i).mapSortBound ρ)).realize
        (fun r ↦ Sum.elim (v r) (@xs r)) =
        MSStructure.funMap (L := L₂) f
          (fun i ↦ ((ts i).mapSortBound ρ).realize (fun r ↦ Sum.elim (v r) (@xs r))) := rfl
    rw [MSTerm.mapSortBound, hfun, MSTerm.realize_func, MSStructure.comapSort_funMap]
    exact congrArg (MSStructure.funMap (L := L₂) (M := M) f) (funext ih)

/-- **Change-of-Sort Bounded-Formula Satisfaction Equivalence**: `M` satisfies `φ.mapSort ρ` under
`v` and `xs` if and only if `M ∘ ρ` satisfies `φ` under `PushVar.equivVal ρ α M v` and
`BVar.mapSortValEquiv ρ Γ M xs` (requiring zero injectivity on `ρ` and allowing empty sorts). -/
@[simp, grind =] theorem MSBoundedFormula.realize_mapSort (ρ : S₁ → S₂) {Γ : List S₁}
    (φ : (L₂.comapSort ρ).MSBoundedFormula α Γ)
    (v : ∀ t, PushVar ρ α t → M t) (xs : ∀ ⦃t⦄, BVar (Γ.map ρ) t → M t) :
    (φ.mapSort ρ).Realize v xs ↔
      @MSBoundedFormula.Realize _ (L₂.comapSort ρ) (M ∘ ρ) (MSStructure.comapSort ρ M) α Γ φ
        (PushVar.equivVal ρ α M v) (BVar.mapSortValEquiv ρ Γ M xs) := by
  let _ : (L₂.comapSort ρ).MSStructure (M ∘ ρ) := MSStructure.comapSort ρ M
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => simp
  | rel R ts =>
    have hrel : (MSBoundedFormula.rel (L := L₂) R (fun i ↦ (ts i).mapSortBound ρ)).Realize v xs ↔
        (fun i ↦ ((ts i).mapSortBound ρ).realize (fun r ↦ Sum.elim (v r) (@xs r))) ∈
          MSStructure.relMap (L := L₂) (M := M) R := Iff.rfl
    rw [MSBoundedFormula.mapSort, hrel, MSBoundedFormula.realize_rel, MSStructure.comapSort_relMap]
    exact Iff.of_eq (congrArg (· ∈ MSStructure.relMap (L := L₂) (M := M) R)
      (funext fun i ↦ MSTerm.realize_mapSortBound ρ v xs (ts i)))
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all s₀ θ ih =>
    simp only [MSBoundedFormula.mapSort, MSBoundedFormula.realize_all]
    exact forall_congr' fun a ↦ (ih (BVar.cons a xs)).trans (by rw [BVar.mapSortValEquiv_cons])

/-- Unconditional formula satisfaction equivalence under `MSFormula.mapSort`. -/
@[simp, grind =] theorem MSFormula.realize_mapSort_iff (ρ : S₁ → S₂)
    (φ : (L₂.comapSort ρ).MSFormula α) (v : ∀ t, PushVar ρ α t → M t) :
    (MSFormula.mapSort ρ φ).Realize v ↔ @MSFormula.Realize _ (L₂.comapSort ρ) (M ∘ ρ)
      (MSStructure.comapSort ρ M) α φ (PushVar.equivVal ρ α M v) := by
  let _ : (L₂.comapSort ρ).MSStructure (M ∘ ρ) := MSStructure.comapSort ρ M
  rw [MSFormula.mapSort_def, MSFormula.realize_iff, MSFormula.realize_iff,
    MSBoundedFormula.realize_mapSort, BVar.mapSortValEquiv_elimNil]

/-- Unconditional sentence satisfaction equivalence under `MSSentence.mapSort`. -/
@[simp, grind =] theorem MSSentence.realize_mapSort_iff (ρ : S₁ → S₂)
    (θ : (L₂.comapSort ρ).MSSentence) :
    M ⊨ MSSentence.mapSort ρ θ ↔
      @MSSentence.Realize _ (L₂.comapSort ρ) (M ∘ ρ) (MSStructure.comapSort ρ M) θ := by
  let _ : (L₂.comapSort ρ).MSStructure (M ∘ ρ) := MSStructure.comapSort ρ M
  rw [MSSentence.mapSort_def, MSSentence.realize_iff, MSSentence.realize_iff,
    MSBoundedFormula.realize_relabelFree, MSBoundedFormula.realize_mapSort,
    BVar.mapSortValEquiv_elimNil]
  have hv : PushVar.equivVal ρ (fun _ ↦ Empty) M
      (fun t x ↦ Empty.elim (PushVar.elimEmpty (β := fun _ ↦ Empty) x)) = fun _ ↦ Empty.elim :=
    funext fun _ ↦ funext fun a ↦ a.elim
  rw [hv]

/-- Unconditional theory satisfaction equivalence under `MSTheory.mapSort`. -/
theorem MSTheory.models_mapSort_iff (ρ : S₁ → S₂) (T : (L₂.comapSort ρ).MSTheory) :
    M ⊨ MSTheory.mapSort ρ T ↔
      @MSTheory.Models _ (L₂.comapSort ρ) (M ∘ ρ) (MSStructure.comapSort ρ M) T := by
  let _ : (L₂.comapSort ρ).MSStructure (M ∘ ρ) := MSStructure.comapSort ρ M
  simp [MSTheory.models_iff]

/-- **Hetero-Sorted Sentence Satisfaction Equivalence**: `M ⊨ Φ.onSentence θ ↔ Φ.reduct M ⊨ θ`. -/
@[simp, grind =] theorem SortLHom.realize_onSentence_iff (Φ : SortLHom L₁ L₂)
    (θ : L₁.MSSentence) :
    M ⊨ Φ.onSentence θ ↔ @MSSentence.Realize _ L₁ (M ∘ Φ.onSort) (Φ.reduct M) θ := by
  let instC : (L₂.comapSort Φ.onSort).MSStructure (M ∘ Φ.onSort) :=
    MSStructure.comapSort Φ.onSort M
  let instR : L₁.MSStructure (M ∘ Φ.onSort) := Φ.reduct M
  have _ : @LHom.IsExpansionOn _ L₁ (L₂.comapSort Φ.onSort) Φ.toLHom (M ∘ Φ.onSort) instR instC :=
    @LHom.isExpansionOn_reduct _ L₁ (L₂.comapSort Φ.onSort) Φ.toLHom (M ∘ Φ.onSort) instC
  rw [SortLHom.onSentence_def, MSSentence.realize_mapSort_iff, LHom.realize_onSentence]

/-- **Hetero-Sorted Theory Satisfaction Equivalence**: `M ⊨ Φ.onTheory T ↔ Φ.reduct M ⊨ T`. -/
theorem SortLHom.models_onTheory_iff (Φ : SortLHom L₁ L₂) (T : L₁.MSTheory) :
    M ⊨ Φ.onTheory T ↔ @MSTheory.Models _ L₁ (M ∘ Φ.onSort) (Φ.reduct M) T := by
  let _ : L₁.MSStructure (M ∘ Φ.onSort) := Φ.reduct M
  simp [MSTheory.models_iff]

/-- Elementary equivalence pulls back along any hetero-sorted language morphism `Φ`. -/
theorem ElementarilyEquivalent.reductSortLHom (Φ : SortLHom L₁ L₂) (h : M ≅[L₂] N) :
    @ElementarilyEquivalent _ L₁ (M ∘ Φ.onSort) (N ∘ Φ.onSort) (Φ.reduct M) (Φ.reduct N) := by
  let _ : L₁.MSStructure (M ∘ Φ.onSort) := Φ.reduct M
  let _ : L₁.MSStructure (N ∘ Φ.onSort) := Φ.reduct N
  rw [elementarilyEquivalent_iff] at h ⊢
  exact fun θ ↦ (Φ.realize_onSentence_iff θ).symm.trans
    ((h (Φ.onSentence θ)).trans (Φ.realize_onSentence_iff θ))

/-- Elementary equivalence pulls back along any sort map `ρ : S₁ → S₂`. -/
theorem ElementarilyEquivalent.comapSort (ρ : S₁ → S₂) (h : M ≅[L₂] N) :
    @ElementarilyEquivalent _ (L₂.comapSort ρ) (M ∘ ρ) (N ∘ ρ)
      (MSStructure.comapSort ρ M) (MSStructure.comapSort ρ N) :=
  h.reductSortLHom (SortLHom.ofSortMap ρ L₂)

/-- Pulls `f : M ↪ₑ[L₂] N` back along `Φ : SortLHom L₁ L₂` to `Φ.reduct M ↪ₑ[L₁] Φ.reduct N`. -/
def SortLHom.reductElementaryEmbedding (Φ : SortLHom L₁ L₂) (f : M ↪ₑ[L₂] N) :
    @ElementaryEmbedding _ L₁ (M ∘ Φ.onSort) (N ∘ Φ.onSort) (Φ.reduct M) (Φ.reduct N) := by
  let instMC : (L₂.comapSort Φ.onSort).MSStructure (M ∘ Φ.onSort) :=
    MSStructure.comapSort Φ.onSort M
  let instNC : (L₂.comapSort Φ.onSort).MSStructure (N ∘ Φ.onSort) :=
    MSStructure.comapSort Φ.onSort N
  let instMR : L₁.MSStructure (M ∘ Φ.onSort) := Φ.reduct M
  let instNR : L₁.MSStructure (N ∘ Φ.onSort) := Φ.reduct N
  have _ : @LHom.IsExpansionOn _ L₁ (L₂.comapSort Φ.onSort) Φ.toLHom (M ∘ Φ.onSort) instMR instMC :=
    @LHom.isExpansionOn_reduct _ L₁ (L₂.comapSort Φ.onSort) Φ.toLHom (M ∘ Φ.onSort) instMC
  have _ : @LHom.IsExpansionOn _ L₁ (L₂.comapSort Φ.onSort) Φ.toLHom (N ∘ Φ.onSort) instNR instNC :=
    @LHom.isExpansionOn_reduct _ L₁ (L₂.comapSort Φ.onSort) Φ.toLHom (N ∘ Φ.onSort) instNC
  refine ⟨fun s ↦ f (Φ.onSort s), fun {Δ} φ v ↦ ?_⟩
  let vM : ∀ t, PushVar Φ.onSort (BVar Δ) t → M t := (PushVar.equivVal Φ.onSort (BVar Δ) M).symm v
  have hvN : (fun t x ↦ f t (vM t x)) =
      (PushVar.equivVal Φ.onSort (BVar Δ) N).symm (fun s u ↦ f (Φ.onSort s) (v s u)) := by
    funext t x; cases x; rfl
  have hL₂ := f.map_formula (Φ.onFormula φ) vM
  rw [hvN, SortLHom.onFormula_def, MSFormula.realize_mapSort_iff, MSFormula.realize_mapSort_iff,
    _root_.Equiv.apply_symm_apply, _root_.Equiv.apply_symm_apply, MSFormula.realize_iff,
    MSFormula.realize_iff, LHom.realize_onBoundedFormula, LHom.realize_onBoundedFormula,
    ← MSFormula.realize_iff, ← MSFormula.realize_iff] at hL₂
  exact hL₂

/-- Evaluation of `Φ.reductElementaryEmbedding f` at sort `s` agrees with `f (Φ.onSort s)`. -/
@[simp, grind =] lemma SortLHom.reductElementaryEmbedding_toFun (Φ : SortLHom L₁ L₂)
    (f : M ↪ₑ[L₂] N) (s : S₁) (x : M (Φ.onSort s)) :
    @ElementaryEmbedding.toFun _ L₁ (M ∘ Φ.onSort) (N ∘ Φ.onSort) (Φ.reduct M) (Φ.reduct N)
      (Φ.reductElementaryEmbedding f) s x = f (Φ.onSort s) x := rfl

/-- Pulls an `L₂`-elementary embedding `f : M ↪ₑ[L₂] N` back along `ρ : S₁ → S₂`. -/
def ElementaryEmbedding.comapSort (ρ : S₁ → S₂) (f : M ↪ₑ[L₂] N) :
    @ElementaryEmbedding _ (L₂.comapSort ρ) (M ∘ ρ) (N ∘ ρ)
      (MSStructure.comapSort ρ M) (MSStructure.comapSort ρ N) :=
  (SortLHom.ofSortMap ρ L₂).reductElementaryEmbedding f

/-- Definitional unfolding of `ElementaryEmbedding.comapSort`. -/
lemma ElementaryEmbedding.comapSort_def (ρ : S₁ → S₂) (f : M ↪ₑ[L₂] N) :
    f.comapSort ρ = (SortLHom.ofSortMap ρ L₂).reductElementaryEmbedding f := rfl

/-- Evaluation of `f.comapSort ρ` at sort `s` agrees with `f (ρ s)`. -/
@[simp, grind =] lemma ElementaryEmbedding.comapSort_toFun (ρ : S₁ → S₂) (f : M ↪ₑ[L₂] N)
    (s : S₁) (x : M (ρ s)) :
    @ElementaryEmbedding.toFun _ _ _ _ _ _ (f.comapSort ρ) s x = f (ρ s) x := rfl

end SatisfactionEquivalence

section ConservativityDichotomy

/-- Along any `Φ : SortLHom L₁ L₂`, satisfiability of `Φ.onTheory T` implies that of `T`. -/
theorem SortLHom.isSatisfiable_of_isSatisfiable_onTheory
    {L₁ : MSLanguage.{u₁, v₁, w₁} S₁} {L₂ : MSLanguage.{u₂, v₂, w₂} S₂}
    (Φ : SortLHom L₁ L₂) {T : L₁.MSTheory} (hT : (Φ.onTheory T).IsSatisfiable) :
    T.IsSatisfiable := by
  obtain ⟨M₂, inst₂, hM₂⟩ := hT
  let inst₁ : L₁.MSStructure (M₂ ∘ Φ.onSort) := @SortLHom.reduct _ _ L₁ L₂ Φ M₂ inst₂
  exact @MSTheory.isSatisfiable_of_models _ L₁ T (M₂ ∘ Φ.onSort) inst₁
    ((@SortLHom.models_onTheory_iff _ _ L₁ L₂ M₂ inst₂ Φ T).mp hM₂)

/-- **Injective Change-of-Sort Satisfiability Equivalence**: if `ρ : S₁ → S₂` is injective and
`L₂` is relational, then `T` is satisfiable if and only if `T.mapSort ρ` is satisfiable. -/
theorem MSTheory.isSatisfiable_iff_isSatisfiable_mapSort
    {L₂ : MSLanguage.{u, v, w₂} S₂} {ρ : S₁ → S₂}
    (hρ : Function.Injective ρ) (hL₂ : L₂.IsRelational) (T : (L₂.comapSort ρ).MSTheory) :
    T.IsSatisfiable ↔ (MSTheory.mapSort ρ T).IsSatisfiable := by
  refine ⟨fun ⟨M₁, inst₁, hM₁⟩ ↦ ?_, fun h ↦
    (SortLHom.ofSortMap ρ L₂).isSatisfiable_of_isSatisfiable_onTheory (by simpa using h)⟩
  have hrel_key : ∀ {n : ℕ} {σ σ' : Fin n → S₁} (h : ρ ∘ σ' = ρ ∘ σ)
      (R : (L₂.comapSort ρ).Relations n σ) (x : ∀ i, M₁ (σ' i)) (x₀ : ∀ i, M₁ (σ i)),
      x ∈ @MSStructure.relMap _ (L₂.comapSort ρ) M₁ inst₁ n σ'
        (cast (congrArg (L₂.Relations n) h.symm) R) →
      (∀ i, HEq (PushVar.mk (ρ := ρ) (x i)) (PushVar.mk (ρ := ρ) (x₀ i))) →
      x₀ ∈ @MSStructure.relMap _ (L₂.comapSort ρ) M₁ inst₁ n σ R := by
    intro n σ σ' h R x x₀ hx hheq
    cases (funext fun i ↦ hρ (congrFun h i) : σ' = σ)
    have hrfl : h = rfl := rfl
    rw [hrfl] at hx
    exact (funext fun i ↦
      (PushVar.fiberEquivOfInjective hρ M₁ (σ i)).injective (eq_of_heq (hheq i))) ▸ hx
  let M₂ : S₂ → Type (max w₁ w₂ (max u v w₁)) := PushVar ρ M₁
  let inst₂ : L₂.MSStructure M₂ :=
    { funMap := fun {n τ t} f _ ↦ (hL₂ n τ t).elim f
      relMap := fun {n τ} R ↦ { y | ∃ (σ : Fin n → S₁) (h : ρ ∘ σ = τ) (x : ∀ i, M₁ (σ i)),
        x ∈ @MSStructure.relMap _ (L₂.comapSort ρ) M₁ inst₁ n σ
          (cast (congrArg (L₂.Relations n) h.symm) R) ∧
        ∀ i, HEq (PushVar.mk (ρ := ρ) (x i)) (y i) } }
  let instC : (L₂.comapSort ρ).MSStructure (M₂ ∘ ρ) := @MSStructure.comapSort S₁ S₂ ρ L₂ M₂ inst₂
  let iso : @Equiv S₁ (L₂.comapSort ρ) M₁ (M₂ ∘ ρ) inst₁ instC :=
    { toEquiv := PushVar.fiberEquivOfInjective hρ M₁
      map_fun' := fun {n σ s} f _ ↦ (hL₂ n (ρ ∘ σ) (ρ s)).elim f
      map_rel' := fun {n σ} R x₀ ↦ by
        refine ⟨?_, fun hx₀ ↦ ⟨σ, rfl, x₀, hx₀, fun _ ↦ HEq.rfl⟩⟩
        rintro ⟨_, h, x, hx, hheq⟩; exact hrel_key h R x x₀ hx hheq }
  have hM₂C : @MSTheory.Models _ (L₂.comapSort ρ) (M₂ ∘ ρ) instC T := fun θ hθ ↦
    (@Equiv.realize_sentence _ (L₂.comapSort ρ) M₁ (M₂ ∘ ρ) inst₁ instC iso θ).mp (hM₁ θ hθ)
  exact @MSTheory.isSatisfiable_of_models _ L₂ (MSTheory.mapSort ρ T) M₂ inst₂
    ((@MSTheory.models_mapSort_iff _ _ L₂ M₂ inst₂ ρ T).mpr hM₂C)

/-- Specialization of `MSTheory.isSatisfiable_iff_isSatisfiable_mapSort` to `MSLanguage.empty`. -/
theorem MSTheory.isSatisfiable_iff_isSatisfiable_mapSort_empty
    {ρ : S₁ → S₂} (hρ : Function.Injective ρ) (T : (MSLanguage.empty.{u, v, w₁} S₁).MSTheory) :
    T.IsSatisfiable ↔
      (MSTheory.mapSort (L₂ := MSLanguage.empty.{u, v, w₂} S₂) ρ T).IsSatisfiable :=
  MSTheory.isSatisfiable_iff_isSatisfiable_mapSort (L₂ := MSLanguage.empty.{u, v, w₂} S₂)
    hρ (fun _ _ _ ↦ ⟨PEmpty.elim⟩) T

/-- Explicit two-sentence empty-language theory `{∃ x : s, x =' x, ∀ y : s', ⊥}` asserting that
sort `s` is nonempty while sort `s'` is empty. -/
def sortCollapseTheory (s s' : S₁) : (MSLanguage.empty.{u, v, w₁} S₁).MSTheory :=
  { (MSBoundedFormula.equal (.var (Sum.inr BVar.zero)) (.var (Sum.inr BVar.zero))).ex s,
    (⊥ : (MSLanguage.empty.{u, v, w₁} S₁).MSBoundedFormula (fun _ ↦ Empty) [s']).all s' }

/-- Definitional unfolding of `sortCollapseTheory`. -/
lemma sortCollapseTheory_def (s s' : S₁) :
    sortCollapseTheory.{u, v, w₁} s s' =
      { (MSBoundedFormula.equal (.var (Sum.inr BVar.zero)) (.var (Sum.inr BVar.zero))).ex s,
        (⊥ : (MSLanguage.empty.{u, v, w₁} S₁).MSBoundedFormula (fun _ ↦ Empty) [s']).all s' } := rfl

/-- Whenever `s ≠ s'`, `sortCollapseTheory s s'` is satisfiable over `S₁`. -/
theorem isSatisfiable_sortCollapseTheory {s s' : S₁} (hne : s ≠ s') :
    (sortCollapseTheory.{u, v, w₁} s s').IsSatisfiable := by
  let M₀ : S₁ → Type (max u v w₁) := fun r ↦ ULift.{max u v w₁} (PLift (r = s))
  let inst₀ : (MSLanguage.empty.{u, v, w₁} S₁).MSStructure M₀ := ⟨fun f ↦ f.elim, fun r ↦ r.elim⟩
  refine ⟨M₀, inst₀, fun φ hφ ↦ ?_⟩
  rcases hφ with rfl | rfl
  · rw [MSSentence.realize_iff, MSBoundedFormula.realize_ex]; exact ⟨ULift.up (PLift.up rfl), rfl⟩
  · exact fun y ↦ False.elim (hne y.down.down.symm)

/-- Whenever `ρ s = ρ s'`, pushing `sortCollapseTheory s s'` forward along `ρ` is unsatisfiable. -/
theorem not_isSatisfiable_mapSort_sortCollapseTheory (ρ : S₁ → S₂) {s s' : S₁}
    (hρ : ρ s = ρ s') :
    ¬ (MSTheory.mapSort (L₂ := MSLanguage.empty.{u, v, w₂} S₂) ρ
        (sortCollapseTheory.{u, v, w₁} s s')).IsSatisfiable := by
  rintro ⟨M₂, inst₂, hM₂⟩
  let inst₁ : (MSLanguage.empty.{u, v, w₁} S₁).MSStructure (M₂ ∘ ρ) :=
    @MSStructure.comapSort S₁ S₂ ρ (MSLanguage.empty.{u, v, w₂} S₂) M₂ inst₂
  have hM₁ : @MSTheory.Models _ (MSLanguage.empty.{u, v, w₁} S₁) (M₂ ∘ ρ) inst₁
      (sortCollapseTheory.{u, v, w₁} s s') :=
    (@MSTheory.models_mapSort_iff _ _ (MSLanguage.empty.{u, v, w₂} S₂) M₂ inst₂ ρ
      (sortCollapseTheory.{u, v, w₁} s s')).mp hM₂
  have hex := hM₁ _ (Or.inl rfl)
  rw [MSSentence.realize_iff, MSBoundedFormula.realize_ex] at hex
  obtain ⟨a, _⟩ := hex
  have hall : ∀ _ : M₂ (ρ s'), False := hM₁ _ (Or.inr rfl)
  exact hall (hρ ▸ (a : M₂ (ρ s)))

/-- **Non-Injective Failure of Satisfiability Preservation**: whenever `ρ : S₁ → S₂` is not
injective, there exists a satisfiable empty-language theory `T` over `S₁` whose pushforward
`T.mapSort ρ` is unsatisfiable over `S₂`. -/
theorem exists_isSatisfiable_and_not_isSatisfiable_mapSort_of_not_injective
    {ρ : S₁ → S₂} (hρ : ¬ Function.Injective ρ) :
    ∃ T : (MSLanguage.empty.{u, v, w₁} S₁).MSTheory,
      T.IsSatisfiable ∧
        ¬ (MSTheory.mapSort (L₂ := MSLanguage.empty.{u, v, w₂} S₂) ρ T).IsSatisfiable := by
  have hex : ∃ s s' : S₁, ρ s = ρ s' ∧ s ≠ s' := by
    by_contra hall; apply hρ; intro s s' hss'; by_contra hne; exact hall ⟨s, s', hss', hne⟩
  obtain ⟨s, s', hρ_eq, hne⟩ := hex
  exact ⟨sortCollapseTheory.{u, v, w₁} s s', isSatisfiable_sortCollapseTheory hne,
    not_isSatisfiable_mapSort_sortCollapseTheory ρ hρ_eq⟩

/-- **Sharp Conservativity Characterization of Sort-Map Injectivity**: `ρ : S₁ → S₂` is injective
if and only if pushing empty-language theories forward along `ρ` preserves and reflects
satisfiability. -/
theorem injective_iff_forall_isSatisfiable_mapSort (ρ : S₁ → S₂) :
    Function.Injective ρ ↔
      ∀ T : (MSLanguage.empty.{u, v, w₁} S₁).MSTheory,
        (T.IsSatisfiable ↔
          (MSTheory.mapSort (L₂ := MSLanguage.empty.{u, v, w₂} S₂) ρ T).IsSatisfiable) := by
  refine ⟨fun hρ T ↦ MSTheory.isSatisfiable_iff_isSatisfiable_mapSort_empty hρ T, fun hall ↦ ?_⟩
  by_contra hnot
  obtain ⟨T, hsat, hunsat⟩ :=
    exists_isSatisfiable_and_not_isSatisfiable_mapSort_of_not_injective.{u, v, w₁, w₂} hnot
  exact hunsat ((hall T).mp hsat)

end ConservativityDichotomy

end FirstOrder.MSLanguage

end SortSatisfactionAndConservativity
