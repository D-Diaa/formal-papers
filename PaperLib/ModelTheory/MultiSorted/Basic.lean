module

public import PaperLib.ModelTheory.MultiSorted.Syntax

/-!
# Multi-Sorted Sublanguage Reducts, Empty-Sort Quantifiers, and Formula Fragments

This module develops the lattice and theory-reduct API for `FirstOrder.MSLanguage.Sublanguage`,
quantifier rules over empty sort carriers, and the syntactic hierarchy of atomic,
quantifier-free, existential, universal, universal-existential, positive existential, positive,
and flat multi-sorted bounded formulas together with nontrivial positive and negative witnesses.

## Main declarations

- `FirstOrder.MSLanguage.Sublanguage.toLHom`, `FirstOrder.MSLanguage.Sublanguage.topEquiv`,
  `FirstOrder.MSLanguage.LHom.reductTheory`, `FirstOrder.MSLanguage.Sublanguage.reductTheory`:
  ambient inclusions, top equivalence, and restriction of theories along language morphisms.
- `FirstOrder.MSLanguage.MSBoundedFormula.realize_all_of_isEmpty`,
  `FirstOrder.MSLanguage.MSBoundedFormula.not_realize_ex_of_isEmpty`,
  `FirstOrder.MSLanguage.MSBoundedFormula.listInf`,
  `FirstOrder.MSLanguage.MSBoundedFormula.listSup`: empty-sort quantifier laws and finite list
  conjunctions and disjunctions.
- `FirstOrder.MSLanguage.MSBoundedFormula.IsAtomic`,
  `FirstOrder.MSLanguage.MSBoundedFormula.IsQF`,
  `FirstOrder.MSLanguage.MSBoundedFormula.IsExistential`,
  `FirstOrder.MSLanguage.MSBoundedFormula.IsUniversal`,
  `FirstOrder.MSLanguage.MSBoundedFormula.IsUniversalExistential`,
  `FirstOrder.MSLanguage.MSBoundedFormula.IsPositiveExistential`,
  `FirstOrder.MSLanguage.MSBoundedFormula.IsPositive`,
  `FirstOrder.MSLanguage.MSBoundedFormula.IsAtomicFlat`,
  `FirstOrder.MSLanguage.MSBoundedFormula.IsFlatLiteral`,
  `FirstOrder.MSLanguage.MSBoundedFormula.IsFlat`: syntactic formula-fragment hierarchy.
-/

@[expose] public section

section SublanguageAndEmptySorts

/- Explicit universe variables parameterize symbol, sort, variable, and carrier universes. -/
universe u v u' v' w w₁ z₁

namespace FirstOrder

namespace MSLanguage

open scoped FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S} {L' : MSLanguage.{u', v', w} S}

namespace Sublanguage

/-- The bottom sublanguage has no function symbols of any signature. -/
@[simp, grind =] lemma bot_functions (n : ℕ) (σ : Fin n → S) (s : S) :
    (⊥ : L.Sublanguage).functions n σ s = ∅ := rfl

/-- The bottom sublanguage has no relation symbols of any signature. -/
@[simp, grind =] lemma bot_relations (n : ℕ) (σ : Fin n → S) :
    (⊥ : L.Sublanguage).relations n σ = ∅ := rfl

/-- The top sublanguage contains all function symbols of every signature. -/
@[simp, grind =] lemma top_functions (n : ℕ) (σ : Fin n → S) (s : S) :
    (⊤ : L.Sublanguage).functions n σ s = Set.univ := rfl

/-- The top sublanguage contains all relation symbols of every signature. -/
@[simp, grind =] lemma top_relations (n : ℕ) (σ : Fin n → S) :
    (⊤ : L.Sublanguage).relations n σ = Set.univ := rfl

/-- Function symbols of the infimum `L₁ ⊓ L₂` are the signature-wise intersections. -/
@[simp, grind =] lemma inf_functions (L₁ L₂ : L.Sublanguage) (n : ℕ) (σ : Fin n → S) (s : S) :
    (L₁ ⊓ L₂).functions n σ s = L₁.functions n σ s ∩ L₂.functions n σ s := rfl

/-- Relation symbols of the infimum `L₁ ⊓ L₂` are the signature-wise intersections. -/
@[simp, grind =] lemma inf_relations (L₁ L₂ : L.Sublanguage) (n : ℕ) (σ : Fin n → S) :
    (L₁ ⊓ L₂).relations n σ = L₁.relations n σ ∩ L₂.relations n σ := rfl

/-- Function symbols of the supremum `L₁ ⊔ L₂` are the signature-wise unions. -/
@[simp, grind =] lemma sup_functions (L₁ L₂ : L.Sublanguage) (n : ℕ) (σ : Fin n → S) (s : S) :
    (L₁ ⊔ L₂).functions n σ s = L₁.functions n σ s ∪ L₂.functions n σ s := rfl

/-- Relation symbols of the supremum `L₁ ⊔ L₂` are the signature-wise unions. -/
@[simp, grind =] lemma sup_relations (L₁ L₂ : L.Sublanguage) (n : ℕ) (σ : Fin n → S) :
    (L₁ ⊔ L₂).relations n σ = L₁.relations n σ ∪ L₂.relations n σ := rfl

/-- Function symbols of the difference `L₁ \ L₂` are the signature-wise set differences. -/
@[simp, grind =] lemma sdiff_functions (L₁ L₂ : L.Sublanguage) (n : ℕ) (σ : Fin n → S) (s : S) :
    (L₁ \ L₂).functions n σ s = L₁.functions n σ s \ L₂.functions n σ s := rfl

/-- Relation symbols of the difference `L₁ \ L₂` are the signature-wise set differences. -/
@[simp, grind =] lemma sdiff_relations (L₁ L₂ : L.Sublanguage) (n : ℕ) (σ : Fin n → S) :
    (L₁ \ L₂).relations n σ = L₁.relations n σ \ L₂.relations n σ := rfl

/-- Canonical inclusion language morphism `L₀.toLanguage →ᴸ L` into the ambient language. -/
@[simps] def toLHom (L₀ : L.Sublanguage) : L₀.toLanguage →ᴸ L := ⟨Subtype.val, Subtype.val⟩

/-- The canonical language morphism of a sublanguage is injective on symbols. -/
theorem isInjective_toLHom (L₀ : L.Sublanguage) : L₀.toLHom.IsInjective :=
  ⟨fun {_ _ _} ↦ Subtype.val_injective, fun {_ _} ↦ Subtype.val_injective⟩

/-- Composing `L₂.toLHom` with `Sublanguage.inclusion h` recovers `L₁.toLHom`. -/
@[simp, grind =] lemma toLHom_comp_inclusion {L₁ L₂ : L.Sublanguage} (h : L₁ ≤ L₂) :
    L₂.toLHom.comp (inclusion h) = L₁.toLHom := rfl

variable (L) in
/-- Canonical language equivalence between `(⊤ : L.Sublanguage).toLanguage` and `L`. -/
@[simps] def topEquiv : (⊤ : L.Sublanguage).toLanguage ≃ᴸ L where
  toLHom := (⊤ : L.Sublanguage).toLHom
  invLHom := ⟨fun f ↦ ⟨f, trivial⟩, fun r ↦ ⟨r, trivial⟩⟩
  left_inv := rfl
  right_inv := rfl

/-- Reduct of an ambient `L`-structure `M` to `L₀.toLanguage` along `L₀.toLHom`. -/
@[instance_reducible] def reductAmbient (L₀ : L.Sublanguage) (M : S → Type w₁)
    [L.MSStructure M] : L₀.toLanguage.MSStructure M := L₀.toLHom.reduct M

/-- Definitional unfolding of `Sublanguage.reductAmbient`. -/
lemma reductAmbient_def (L₀ : L.Sublanguage) (M : S → Type w₁) [L.MSStructure M] :
    L₀.reductAmbient M = L₀.toLHom.reduct M := rfl

end Sublanguage

namespace LHom

/-- Identity language morphism is an expansion on every `L`-structure. -/
instance instIsExpansionOnId (M : S → Type w₁) [L.MSStructure M] :
    (LHom.id L).IsExpansionOn M where

/-- In an expansion along `ϕ`, interpreting `ϕ.onFunction f` agrees with interpreting `f`. -/
@[simp] lemma map_onFunction {M : S → Type w₁} [MSStructure L M] [MSStructure L' M]
    (ϕ : L →ᴸ L') [ϕ.IsExpansionOn M] {n : ℕ} {σ : Fin n → S} {s : S}
    (f : L.Functions n σ s) (x : ∀ i, M (σ i)) :
    MSStructure.funMap (ϕ.onFunction f) x = MSStructure.funMap f x :=
  IsExpansionOn.map_onFunction f x

/-- In an expansion along `ϕ`, interpreting `ϕ.onRelation r` agrees with interpreting `r`. -/
@[simp] lemma map_onRelation {M : S → Type w₁} [MSStructure L M] [MSStructure L' M]
    (ϕ : L →ᴸ L') [ϕ.IsExpansionOn M] {n : ℕ} {σ : Fin n → S} (r : L.Relations n σ) :
    MSStructure.relMap (M := M) (ϕ.onRelation r) = MSStructure.relMap (M := M) r :=
  IsExpansionOn.map_onRelation r

/-- Restriction (pullback) of an `L'`-theory `T` along `ϕ : L →ᴸ L'`, consisting of all
`L`-sentences whose `ϕ`-translation belongs to `T`. -/
def reductTheory (ϕ : L →ᴸ L') (T : L'.MSTheory) : L.MSTheory := ϕ.onSentence ⁻¹' T

/-- Definitional unfolding of `LHom.reductTheory`. -/
lemma reductTheory_def (ϕ : L →ᴸ L') (T : L'.MSTheory) :
    ϕ.reductTheory T = ϕ.onSentence ⁻¹' T := rfl

/-- Membership characterization for `LHom.reductTheory`. -/
@[simp, grind =] lemma mem_reductTheory {ϕ : L →ᴸ L'} {T : L'.MSTheory} {φ : L.MSSentence} :
    φ ∈ ϕ.reductTheory T ↔ ϕ.onSentence φ ∈ T := Iff.rfl

/-- If an expansion `M` models an `L'`-theory `T`, then `M` models `ϕ.reductTheory T`. -/
theorem models_reductTheory {M : S → Type w₁} [MSStructure L M] [MSStructure L' M]
    (ϕ : L →ᴸ L') [ϕ.IsExpansionOn M] {T : L'.MSTheory} (hT : M ⊨ T) :
    M ⊨ ϕ.reductTheory T :=
  fun φ hφ ↦ (ϕ.realize_onSentence φ).mp (hT (ϕ.onSentence φ) hφ)

/-- The `L`-complete theory of `ϕ.reduct M` equals `ϕ.reductTheory (L'.completeTheory M)`. -/
theorem completeTheory_reduct (ϕ : L →ᴸ L') (M : S → Type w₁) [L'.MSStructure M] :
    @completeTheory _ L M (ϕ.reduct M) = ϕ.reductTheory (L'.completeTheory M) := by
  let _ : L.MSStructure M := ϕ.reduct M
  have _ : ϕ.IsExpansionOn M := ϕ.isExpansionOn_reduct M
  ext φ
  exact (ϕ.realize_onSentence φ).symm

end LHom

/-- Restriction of an `L₂.toLanguage`-theory to a sublanguage `L₁ ≤ L₂`. -/
def Sublanguage.reductTheory {L₁ L₂ : L.Sublanguage} (h : L₁ ≤ L₂)
    (T : L₂.toLanguage.MSTheory) : L₁.toLanguage.MSTheory :=
  (Sublanguage.inclusion h).reductTheory T

/-- Definitional unfolding of `Sublanguage.reductTheory`. -/
lemma Sublanguage.reductTheory_def {L₁ L₂ : L.Sublanguage} (h : L₁ ≤ L₂)
    (T : L₂.toLanguage.MSTheory) :
    Sublanguage.reductTheory h T = (Sublanguage.inclusion h).reductTheory T := rfl

/-- Membership characterization for `Sublanguage.reductTheory`. -/
@[simp, grind =] lemma Sublanguage.mem_reductTheory {L₁ L₂ : L.Sublanguage} (h : L₁ ≤ L₂)
    {T : L₂.toLanguage.MSTheory} {φ : L₁.toLanguage.MSSentence} :
    φ ∈ Sublanguage.reductTheory h T ↔ (Sublanguage.inclusion h).onSentence φ ∈ T := Iff.rfl

/-- Equivalence on multi-sorted terms induced by `e : L ≃ᴸ L'`. -/
@[simps] def LEquiv.onTerm (e : L ≃ᴸ L') {α : S → Type z₁} {s : S} :
    L.MSTerm α s ≃ L'.MSTerm α s where
  toFun := e.toLHom.onTerm
  invFun := e.invLHom.onTerm
  left_inv t := by rw [← LHom.comp_onTerm, e.left_inv, LHom.id_onTerm]
  right_inv t := by rw [← LHom.comp_onTerm, e.right_inv, LHom.id_onTerm]

/-- Equivalence on multi-sorted bounded formulas induced by `e : L ≃ᴸ L'`. -/
@[simps] def LEquiv.onBoundedFormula (e : L ≃ᴸ L') {α : S → Type z₁} {Γ : List S} :
    L.MSBoundedFormula α Γ ≃ L'.MSBoundedFormula α Γ where
  toFun := e.toLHom.onBoundedFormula
  invFun := e.invLHom.onBoundedFormula
  left_inv φ := by rw [← LHom.comp_onBoundedFormula, e.left_inv, LHom.id_onBoundedFormula]
  right_inv φ := by rw [← LHom.comp_onBoundedFormula, e.right_inv, LHom.id_onBoundedFormula]

namespace MSBoundedFormula

variable {M : S → Type w₁} [L.MSStructure M] {α : S → Type z₁} {Γ : List S}

/-- Universal quantification over an empty sort carrier holds vacuously. -/
theorem realize_all_of_isEmpty {s₀ : S} [IsEmpty (M s₀)] (θ : L.MSBoundedFormula α (s₀ :: Γ))
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    (θ.all s₀).Realize v xs :=
  fun a ↦ isEmptyElim a

/-- Existential quantification over an empty sort carrier is never realized. -/
theorem not_realize_ex_of_isEmpty {s₀ : S} [IsEmpty (M s₀)] (θ : L.MSBoundedFormula α (s₀ :: Γ))
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    ¬ (θ.ex s₀).Realize v xs := by
  rw [realize_ex]
  rintro ⟨a, _⟩
  exact isEmptyElim a

/-- Finite conjunction of a list of bounded formulas, defaulting to `⊤` on `[]`. -/
@[simp] def listInf : List (L.MSBoundedFormula α Γ) → L.MSBoundedFormula α Γ
  | [] => ⊤
  | φ :: l => φ ⊓ listInf l

/-- Semantics of finite list conjunction `listInf l`. -/
@[simp] lemma realize_listInf (l : List (L.MSBoundedFormula α Γ))
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    (listInf l).Realize v xs ↔ ∀ φ ∈ l, φ.Realize v xs := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

/-- Finite disjunction of a list of bounded formulas, defaulting to `⊥` on `[]`. -/
@[simp] def listSup : List (L.MSBoundedFormula α Γ) → L.MSBoundedFormula α Γ
  | [] => ⊥
  | φ :: l => φ ⊔ listSup l

/-- Semantics of finite list disjunction `listSup l`. -/
@[simp] lemma realize_listSup (l : List (L.MSBoundedFormula α Γ))
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    (listSup l).Realize v xs ↔ ∃ φ ∈ l, φ.Realize v xs := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

/-- Iterated universal quantification across an inner sort prefix `Δ : List S`. -/
@[simp] def alls : (Δ : List S) → L.MSBoundedFormula α (Δ ++ Γ) → L.MSBoundedFormula α Γ
  | [], φ => φ
  | s :: Δ, φ => alls Δ (φ.all s)

/-- Iterated existential quantification across an inner sort prefix `Δ : List S`. -/
@[simp] def exs : (Δ : List S) → L.MSBoundedFormula α (Δ ++ Γ) → L.MSBoundedFormula α Γ
  | [], φ => φ
  | s :: Δ, φ => exs Δ (φ.ex s)

end MSBoundedFormula

end MSLanguage

end FirstOrder

end SublanguageAndEmptySorts

section SyntacticFragments

/- Explicit universe variables parameterize symbol, sort, and variable universes. -/
universe u v w z₁

namespace FirstOrder

namespace MSLanguage

open scoped FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S} {α : S → Type z₁}

namespace MSBoundedFormula

/-- An atomic bounded formula is either a sorted term equality or a relation application. -/
def IsAtomic {Γ : List S} (φ : L.MSBoundedFormula α Γ) : Prop :=
  (∃ (s : S) (t₁ t₂ : L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s), φ = equal t₁ t₂) ∨
    (∃ (n : ℕ) (σ : Fin n → S) (R : L.Relations n σ)
      (ts : ∀ i, L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) (σ i)), φ = rel R ts)

/-- Characterization of `IsAtomic` as an equality or relation atom. -/
@[grind =] lemma isAtomic_iff {Γ : List S} {φ : L.MSBoundedFormula α Γ} :
    φ.IsAtomic ↔
      (∃ (s : S) (t₁ t₂ : L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s), φ = equal t₁ t₂) ∨
        (∃ (n : ℕ) (σ : Fin n → S) (R : L.Relations n σ)
          (ts : ∀ i, L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) (σ i)), φ = rel R ts) := Iff.rfl

/-- Term equality `equal t₁ t₂` is atomic. -/
lemma isAtomic_equal {Γ : List S} {s : S}
    (t₁ t₂ : L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s) :
    (equal t₁ t₂ : L.MSBoundedFormula α Γ).IsAtomic :=
  Or.inl ⟨s, t₁, t₂, rfl⟩

/-- Relation application `rel R ts` is atomic. -/
lemma isAtomic_rel {Γ : List S} {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ)
    (ts : ∀ i, L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) (σ i)) :
    (rel R ts : L.MSBoundedFormula α Γ).IsAtomic :=
  Or.inr ⟨n, σ, R, ts, rfl⟩

/-- Logical falsehood `⊥` is not atomic. -/
lemma not_isAtomic_falsum {Γ : List S} : ¬ (⊥ : L.MSBoundedFormula α Γ).IsAtomic := by
  rintro (⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩) <;> cases h

/-- Boolean test for quantifier-free bounded formulas (containing no universal quantifiers). -/
@[simp] def isQFBool : ∀ {Γ : List S}, L.MSBoundedFormula α Γ → Bool
  | _, falsum => true
  | _, equal _ _ => true
  | _, rel _ _ => true
  | _, imp φ₁ φ₂ => φ₁.isQFBool && φ₂.isQFBool
  | _, all _ _ => false

/-- Equation lemma for `isQFBool` on implications `φ₁.imp φ₂`. -/
@[simp, defeq, grind =] lemma isQFBool_imp {Γ : List S} (φ₁ φ₂ : L.MSBoundedFormula α Γ) :
    (φ₁.imp φ₂).isQFBool = (φ₁.isQFBool && φ₂.isQFBool) := rfl

/-- Quantifier-free bounded formulas, built from `⊥`, atomic formulas, and Boolean connectives. -/
def IsQF {Γ : List S} (φ : L.MSBoundedFormula α Γ) : Prop := φ.isQFBool = true

/-- Characterization of `IsQF` via the Boolean predicate `isQFBool`. -/
@[simp, grind =] lemma isQF_iff {Γ : List S} {φ : L.MSBoundedFormula α Γ} :
    φ.IsQF ↔ φ.isQFBool = true := Iff.rfl

/-- Every atomic bounded formula is quantifier-free. -/
theorem IsAtomic.isQF {Γ : List S} {φ : L.MSBoundedFormula α Γ} (h : φ.IsAtomic) : φ.IsQF := by
  rcases h with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl

/-- `isQFBool` evaluates to `true` on `⊥`. -/
@[simp] lemma isQFBool_bot {Γ : List S} : (⊥ : L.MSBoundedFormula α Γ).isQFBool = true := rfl

/-- Negation leaves `isQFBool` unchanged. -/
@[grind =] lemma isQFBool_not {Γ : List S} (φ : L.MSBoundedFormula α Γ) :
    (∼φ).isQFBool = φ.isQFBool :=
  Bool.and_true _

/-- A negated formula `∼φ` is quantifier-free iff `φ` is quantifier-free. -/
lemma isQF_not_iff {Γ : List S} {φ : L.MSBoundedFormula α Γ} :
    (∼φ).IsQF ↔ φ.IsQF := by
  simp [IsQF]

/-- Negation preserves quantifier-freeness. -/
lemma IsQF.not {Γ : List S} {φ : L.MSBoundedFormula α Γ} (h : φ.IsQF) : (∼φ).IsQF :=
  isQF_not_iff.mpr h

/-- `isQFBool` evaluates to `true` on `⊤`. -/
@[simp] lemma isQFBool_top {Γ : List S} : (⊤ : L.MSBoundedFormula α Γ).isQFBool = true := rfl

/-- `isQFBool` on `φ ⊓ ψ` is the Boolean conjunction of `φ.isQFBool` and `ψ.isQFBool`. -/
@[simp] lemma isQFBool_inf {Γ : List S} (φ ψ : L.MSBoundedFormula α Γ) :
    (φ ⊓ ψ).isQFBool = (φ.isQFBool && ψ.isQFBool) := by simp [Min.min]

/-- `isQFBool` on `φ ⊔ ψ` is the Boolean conjunction of `φ.isQFBool` and `ψ.isQFBool`. -/
@[simp] lemma isQFBool_sup {Γ : List S} (φ ψ : L.MSBoundedFormula α Γ) :
    (φ ⊔ ψ).isQFBool = (φ.isQFBool && ψ.isQFBool) := by simp [Max.max]

/-- `isQFBool` evaluates to `false` on any existential formula `φ.ex s`. -/
@[simp] lemma isQFBool_ex {Γ : List S} (s : S) (φ : L.MSBoundedFormula α (s :: Γ)) :
    (φ.ex s).isQFBool = false := rfl

/-- Variable reindexing `mapVars` preserves and reflects quantifier-freeness. -/
lemma isQF_mapVars_iff {β : S → Type*} {Γ Δ : List S}
    (g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s) (φ : L.MSBoundedFormula α Γ) :
    (φ.mapVars g).IsQF ↔ φ.IsQF := by
  induction φ generalizing Δ with
  | falsum | equal _ _ | rel _ _ => rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [mapVars_imp, isQF_iff, isQFBool_imp, Bool.and_eq_true]
    exact and_congr (ih₁ _) (ih₂ _)
  | all _ _ => simp

/-- Variable reindexing `mapVars` preserves quantifier-freeness. -/
lemma IsQF.mapVars {β : S → Type*} {Γ Δ : List S}
    (g : ∀ ⦃s⦄, α s ⊕ BVar Γ s → β s ⊕ BVar Δ s) {φ : L.MSBoundedFormula α Γ} (hφ : φ.IsQF) :
    (φ.mapVars g).IsQF :=
  (isQF_mapVars_iff g φ).mpr hφ

/-- Finite list conjunctions of quantifier-free formulas are quantifier-free. -/
lemma IsQF.listInf {Γ : List S} {l : List (L.MSBoundedFormula α Γ)}
    (hl : ∀ ψ ∈ l, ψ.IsQF) : (MSBoundedFormula.listInf l).IsQF := by
  induction l with
  | nil => rfl
  | cons ψ l ih =>
    simp only [MSBoundedFormula.listInf, isQF_iff, isQFBool_inf, Bool.and_eq_true]
    exact ⟨hl ψ (.head _), ih fun θ hθ ↦ hl θ (.tail _ hθ)⟩

/-- Finite list disjunctions of quantifier-free formulas are quantifier-free. -/
lemma IsQF.listSup {Γ : List S} {l : List (L.MSBoundedFormula α Γ)}
    (hl : ∀ ψ ∈ l, ψ.IsQF) : (MSBoundedFormula.listSup l).IsQF := by
  induction l with
  | nil => rfl
  | cons ψ l ih =>
    simp only [MSBoundedFormula.listSup, isQF_iff, isQFBool_sup, Bool.and_eq_true]
    exact ⟨hl ψ (.head _), ih fun θ hθ ↦ hl θ (.tail _ hθ)⟩

/-- No universally quantified formula `φ.all s` is quantifier-free. -/
lemma not_all_isQF {Γ : List S} (s : S) (φ : L.MSBoundedFormula α (s :: Γ)) :
    ¬ (φ.all s).IsQF := by simp

/-- Existential ($\exists_1$) bounded formulas, generated from quantifier-free formulas, `⊥`, and
`⊤` under `⊓`, `⊔`, and sorted existential quantification `∃`. -/
inductive IsExistential : ∀ {Γ : List S}, L.MSBoundedFormula α Γ → Prop
  /-- Every quantifier-free formula is existential. -/
  | of_isQF {Γ : List S} {φ : L.MSBoundedFormula α Γ} (h : φ.IsQF) : IsExistential φ
  /-- `⊥` is existential. -/
  | bot {Γ : List S} : IsExistential (⊥ : L.MSBoundedFormula α Γ)
  /-- `⊤` is existential. -/
  | top {Γ : List S} : IsExistential (⊤ : L.MSBoundedFormula α Γ)
  /-- Conjunction preserves `IsExistential`. -/
  | inf {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula α Γ}
      (h₁ : φ₁.IsExistential) (h₂ : φ₂.IsExistential) : IsExistential (φ₁ ⊓ φ₂)
  /-- Disjunction preserves `IsExistential`. -/
  | sup {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula α Γ}
      (h₁ : φ₁.IsExistential) (h₂ : φ₂.IsExistential) : IsExistential (φ₁ ⊔ φ₂)
  /-- Existential quantification preserves `IsExistential`. -/
  | ex {Γ : List S} (s : S) {φ : L.MSBoundedFormula α (s :: Γ)}
      (h : φ.IsExistential) : IsExistential (φ.ex s)

/-- Universal ($\forall_1$) bounded formulas, generated from quantifier-free formulas, `⊥`, and
`⊤` under `⊓`, `⊔`, and sorted universal quantification `∀`. -/
inductive IsUniversal : ∀ {Γ : List S}, L.MSBoundedFormula α Γ → Prop
  /-- Every quantifier-free formula is universal. -/
  | of_isQF {Γ : List S} {φ : L.MSBoundedFormula α Γ} (h : φ.IsQF) : IsUniversal φ
  /-- `⊥` is universal. -/
  | bot {Γ : List S} : IsUniversal (⊥ : L.MSBoundedFormula α Γ)
  /-- `⊤` is universal. -/
  | top {Γ : List S} : IsUniversal (⊤ : L.MSBoundedFormula α Γ)
  /-- Conjunction preserves `IsUniversal`. -/
  | inf {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula α Γ}
      (h₁ : φ₁.IsUniversal) (h₂ : φ₂.IsUniversal) : IsUniversal (φ₁ ⊓ φ₂)
  /-- Disjunction preserves `IsUniversal`. -/
  | sup {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula α Γ}
      (h₁ : φ₁.IsUniversal) (h₂ : φ₂.IsUniversal) : IsUniversal (φ₁ ⊔ φ₂)
  /-- Universal quantification preserves `IsUniversal`. -/
  | all {Γ : List S} (s : S) {φ : L.MSBoundedFormula α (s :: Γ)}
      (h : φ.IsUniversal) : IsUniversal (φ.all s)

/-- Universal-existential ($\forall\exists$) bounded formulas, generated from existential
formulas, `⊥`, and `⊤` under `⊓`, `⊔`, and sorted universal quantification `∀`. -/
inductive IsUniversalExistential : ∀ {Γ : List S}, L.MSBoundedFormula α Γ → Prop
  /-- Every existential formula is universal-existential. -/
  | of_isExistential {Γ : List S} {φ : L.MSBoundedFormula α Γ}
      (h : φ.IsExistential) : IsUniversalExistential φ
  /-- `⊥` is universal-existential. -/
  | bot {Γ : List S} : IsUniversalExistential (⊥ : L.MSBoundedFormula α Γ)
  /-- `⊤` is universal-existential. -/
  | top {Γ : List S} : IsUniversalExistential (⊤ : L.MSBoundedFormula α Γ)
  /-- Conjunction preserves `IsUniversalExistential`. -/
  | inf {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula α Γ}
      (h₁ : φ₁.IsUniversalExistential) (h₂ : φ₂.IsUniversalExistential) :
      IsUniversalExistential (φ₁ ⊓ φ₂)
  /-- Disjunction preserves `IsUniversalExistential`. -/
  | sup {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula α Γ}
      (h₁ : φ₁.IsUniversalExistential) (h₂ : φ₂.IsUniversalExistential) :
      IsUniversalExistential (φ₁ ⊔ φ₂)
  /-- Universal quantification preserves `IsUniversalExistential`. -/
  | all {Γ : List S} (s : S) {φ : L.MSBoundedFormula α (s :: Γ)}
      (h : φ.IsUniversalExistential) : IsUniversalExistential (φ.all s)

/-- Every universal formula is universal-existential. -/
theorem IsUniversal.isUniversalExistential {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : φ.IsUniversal) : φ.IsUniversalExistential := by
  induction h with
  | of_isQF hq => exact .of_isExistential (.of_isQF hq)
  | bot => exact .bot
  | top => exact .top
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
  | all s _ ih => exact .all s ih

/-- Finite conjunctions of existential bounded formulas are existential. -/
theorem IsExistential.listInf {Γ : List S} {l : List (L.MSBoundedFormula α Γ)}
    (hl : ∀ ψ ∈ l, ψ.IsExistential) : (listInf l).IsExistential := by
  induction l with
  | nil => exact .top
  | cons ψ l ih => exact .inf (hl ψ (.head _)) (ih fun θ hθ ↦ hl θ (.tail _ hθ))

/-- Finite disjunctions of existential bounded formulas are existential. -/
theorem IsExistential.listSup {Γ : List S} {l : List (L.MSBoundedFormula α Γ)}
    (hl : ∀ ψ ∈ l, ψ.IsExistential) : (listSup l).IsExistential := by
  induction l with
  | nil => exact .bot
  | cons ψ l ih => exact .sup (hl ψ (.head _)) (ih fun θ hθ ↦ hl θ (.tail _ hθ))

/-- Finite conjunctions of universal bounded formulas are universal. -/
theorem IsUniversal.listInf {Γ : List S} {l : List (L.MSBoundedFormula α Γ)}
    (hl : ∀ ψ ∈ l, ψ.IsUniversal) : (listInf l).IsUniversal := by
  induction l with
  | nil => exact .top
  | cons ψ l ih => exact .inf (hl ψ (.head _)) (ih fun θ hθ ↦ hl θ (.tail _ hθ))

/-- Finite disjunctions of universal bounded formulas are universal. -/
theorem IsUniversal.listSup {Γ : List S} {l : List (L.MSBoundedFormula α Γ)}
    (hl : ∀ ψ ∈ l, ψ.IsUniversal) : (listSup l).IsUniversal := by
  induction l with
  | nil => exact .bot
  | cons ψ l ih => exact .sup (hl ψ (.head _)) (ih fun θ hθ ↦ hl θ (.tail _ hθ))

/-- Finite conjunctions of universal-existential bounded formulas are universal-existential. -/
theorem IsUniversalExistential.listInf {Γ : List S} {l : List (L.MSBoundedFormula α Γ)}
    (hl : ∀ ψ ∈ l, ψ.IsUniversalExistential) : (listInf l).IsUniversalExistential := by
  induction l with
  | nil => exact .top
  | cons ψ l ih => exact .inf (hl ψ (.head _)) (ih fun θ hθ ↦ hl θ (.tail _ hθ))

/-- Finite disjunctions of universal-existential bounded formulas are universal-existential. -/
theorem IsUniversalExistential.listSup {Γ : List S} {l : List (L.MSBoundedFormula α Γ)}
    (hl : ∀ ψ ∈ l, ψ.IsUniversalExistential) : (listSup l).IsUniversalExistential := by
  induction l with
  | nil => exact .bot
  | cons ψ l ih => exact .sup (hl ψ (.head _)) (ih fun θ hθ ↦ hl θ (.tail _ hθ))

/-- Relabeling free variables of `⊥` yields `⊥`. -/
@[simp, grind =] lemma relabelFree_bot {β : S → Type*} (g : ∀ ⦃s⦄, α s → β s) {Γ : List S} :
    (⊥ : L.MSBoundedFormula α Γ).relabelFree g = ⊥ := rfl

/-- Relabeling free variables commutes with negation. -/
@[simp, grind =] lemma relabelFree_not {β : S → Type*} (g : ∀ ⦃s⦄, α s → β s) {Γ : List S}
    (φ : L.MSBoundedFormula α Γ) :
    (∼φ).relabelFree g = ∼(φ.relabelFree g) := rfl

/-- Relabeling free variables of `⊤` yields `⊤`. -/
@[simp, grind =] lemma relabelFree_top {β : S → Type*} (g : ∀ ⦃s⦄, α s → β s) {Γ : List S} :
    (⊤ : L.MSBoundedFormula α Γ).relabelFree g = ⊤ := rfl

/-- Relabeling free variables commutes with conjunction. -/
@[simp, grind =] lemma relabelFree_inf {β : S → Type*} (g : ∀ ⦃s⦄, α s → β s) {Γ : List S}
    (φ ψ : L.MSBoundedFormula α Γ) :
    (φ ⊓ ψ).relabelFree g = (φ.relabelFree g) ⊓ (ψ.relabelFree g) := rfl

/-- Relabeling free variables commutes with disjunction. -/
@[simp, grind =] lemma relabelFree_sup {β : S → Type*} (g : ∀ ⦃s⦄, α s → β s) {Γ : List S}
    (φ ψ : L.MSBoundedFormula α Γ) :
    (φ ⊔ ψ).relabelFree g = (φ.relabelFree g) ⊔ (ψ.relabelFree g) := rfl

/-- A universally quantified bounded formula is never existential. -/
lemma not_all_isExistential {Γ : List S} (s : S) (φ : L.MSBoundedFormula α (s :: Γ)) :
    ¬ (φ.all s).IsExistential := fun h ↦ by
  cases h with | of_isQF hq => exact not_all_isQF s φ hq

/-- An existentially quantified bounded formula is existential iff its body is existential. -/
@[simp, grind =] lemma isExistential_ex_iff {Γ : List S} {s : S}
    {φ : L.MSBoundedFormula α (s :: Γ)} :
    (φ.ex s).IsExistential ↔ φ.IsExistential := by
  refine ⟨fun h ↦ ?_, .ex s⟩
  cases h with
  | of_isQF hq => simp at hq
  | ex _ hsub => exact hsub

/-- A universally quantified bounded formula is universal iff its body is universal. -/
@[simp, grind =] lemma isUniversal_all_iff {Γ : List S} {s : S}
    {φ : L.MSBoundedFormula α (s :: Γ)} :
    (φ.all s).IsUniversal ↔ φ.IsUniversal := by
  refine ⟨fun h ↦ ?_, .all s⟩
  cases h with
  | of_isQF hq => exact False.elim (not_all_isQF s φ hq)
  | all _ hsub => exact hsub

/-- A universally quantified bounded formula is universal-existential iff its body is. -/
@[simp, grind =] lemma isUniversalExistential_all_iff {Γ : List S} {s : S}
    {φ : L.MSBoundedFormula α (s :: Γ)} :
    (φ.all s).IsUniversalExistential ↔ φ.IsUniversalExistential := by
  refine ⟨fun h ↦ ?_, .all s⟩
  cases h with
  | of_isExistential he => exact False.elim (not_all_isExistential s φ he)
  | all _ hsub => exact hsub

/-- An existentially quantified bounded formula is never universal. -/
lemma not_ex_isUniversal {Γ : List S} (s : S) (φ : L.MSBoundedFormula α (s :: Γ)) :
    ¬ (φ.ex s).IsUniversal := fun h ↦ by
  cases h with | of_isQF hq => simp at hq

/-- An `∃∀` bounded formula is never universal-existential. -/
lemma not_ex_all_isUniversalExistential {Γ : List S} (s₁ s₂ : S)
    (φ : L.MSBoundedFormula α (s₂ :: s₁ :: Γ)) :
    ¬ ((φ.all s₂).ex s₁).IsUniversalExistential := fun h ↦ by
  cases h with
  | of_isExistential he => exact not_all_isExistential s₂ φ (isExistential_ex_iff.mp he)

/-- Positive existential bounded formulas, built from `⊥`, `⊤`, atomic formulas, `⊓`, `⊔`, and
sorted `∃`, preserved forward by arbitrary `L`-homomorphisms. -/
inductive IsPositiveExistential : ∀ {Γ : List S}, L.MSBoundedFormula α Γ → Prop
  /-- `⊥` is positive existential. -/
  | bot {Γ : List S} : IsPositiveExistential (⊥ : L.MSBoundedFormula α Γ)
  /-- `⊤` is positive existential. -/
  | top {Γ : List S} : IsPositiveExistential (⊤ : L.MSBoundedFormula α Γ)
  /-- Sorted term equality is positive existential. -/
  | equal {Γ : List S} {s : S}
      (t₁ t₂ : L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s) : IsPositiveExistential (equal t₁ t₂)
  /-- Relation symbol application is positive existential. -/
  | rel {Γ : List S} {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ)
      (ts : ∀ i, L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) (σ i)) : IsPositiveExistential (rel R ts)
  /-- Conjunction preserves `IsPositiveExistential`. -/
  | inf {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula α Γ}
      (h₁ : φ₁.IsPositiveExistential) (h₂ : φ₂.IsPositiveExistential) :
      IsPositiveExistential (φ₁ ⊓ φ₂)
  /-- Disjunction preserves `IsPositiveExistential`. -/
  | sup {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula α Γ}
      (h₁ : φ₁.IsPositiveExistential) (h₂ : φ₂.IsPositiveExistential) :
      IsPositiveExistential (φ₁ ⊔ φ₂)
  /-- Existential quantification preserves `IsPositiveExistential`. -/
  | ex {Γ : List S} (s : S) {φ : L.MSBoundedFormula α (s :: Γ)}
      (h : φ.IsPositiveExistential) : IsPositiveExistential (φ.ex s)

/-- Positive bounded formulas, built from `⊥`, `⊤`, atomic formulas, `⊓`, `⊔`, `∀`, and `∃`,
preserved forward by sort-wise surjective `L`-homomorphisms. -/
inductive IsPositive : ∀ {Γ : List S}, L.MSBoundedFormula α Γ → Prop
  /-- `⊥` is positive. -/
  | bot {Γ : List S} : IsPositive (⊥ : L.MSBoundedFormula α Γ)
  /-- `⊤` is positive. -/
  | top {Γ : List S} : IsPositive (⊤ : L.MSBoundedFormula α Γ)
  /-- Sorted term equality is positive. -/
  | equal {Γ : List S} {s : S}
      (t₁ t₂ : L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s) : IsPositive (equal t₁ t₂)
  /-- Relation symbol application is positive. -/
  | rel {Γ : List S} {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ)
      (ts : ∀ i, L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) (σ i)) : IsPositive (rel R ts)
  /-- Conjunction preserves `IsPositive`. -/
  | inf {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula α Γ}
      (h₁ : φ₁.IsPositive) (h₂ : φ₂.IsPositive) : IsPositive (φ₁ ⊓ φ₂)
  /-- Disjunction preserves `IsPositive`. -/
  | sup {Γ : List S} {φ₁ φ₂ : L.MSBoundedFormula α Γ}
      (h₁ : φ₁.IsPositive) (h₂ : φ₂.IsPositive) : IsPositive (φ₁ ⊔ φ₂)
  /-- Universal quantification preserves `IsPositive`. -/
  | all {Γ : List S} (s : S) {φ : L.MSBoundedFormula α (s :: Γ)}
      (h : φ.IsPositive) : IsPositive (φ.all s)
  /-- Existential quantification preserves `IsPositive`. -/
  | ex {Γ : List S} (s : S) {φ : L.MSBoundedFormula α (s :: Γ)}
      (h : φ.IsPositive) : IsPositive (φ.ex s)

/-- Every positive existential bounded formula is positive. -/
theorem IsPositiveExistential.isPositive {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : φ.IsPositiveExistential) : φ.IsPositive := by
  induction h with
  | bot => exact .bot
  | top => exact .top
  | equal t₁ t₂ => exact .equal t₁ t₂
  | rel R ts => exact .rel R ts
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
  | ex s _ ih => exact .ex s ih

/-- Every positive existential bounded formula is existential. -/
theorem IsPositiveExistential.isExistential {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : φ.IsPositiveExistential) : φ.IsExistential := by
  induction h with
  | bot => exact .bot
  | top => exact .top
  | equal t₁ t₂ => exact .of_isQF (isAtomic_equal t₁ t₂).isQF
  | rel R ts => exact .of_isQF (isAtomic_rel R ts).isQF
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
  | ex s _ ih => exact .ex s ih

/-- The negation of a term equality is never positive. -/
lemma not_isPositive_not_equal {Γ : List S} {s : S}
    (t₁ t₂ : L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s) :
    ¬ (∼(equal t₁ t₂ : L.MSBoundedFormula α Γ)).IsPositive := by
  rintro (_ | _ | _ | _ | _ | _ | _ | _)

/-- The negation of a term equality is never positive existential. -/
lemma not_isPositiveExistential_not_equal {Γ : List S} {s : S}
    (t₁ t₂ : L.MSTerm (fun t ↦ α t ⊕ BVar Γ t) s) :
    ¬ (∼(equal t₁ t₂ : L.MSBoundedFormula α Γ)).IsPositiveExistential :=
  fun h ↦ not_isPositive_not_equal t₁ t₂ h.isPositive

/-- Atomic flat bounded formulas: `x =' y`, `R(x₁, …, xₙ)`, or `f(x₁, …, xₙ) =' y` where all
arguments and targets are single variables. -/
def IsAtomicFlat {Γ : List S} (φ : L.MSBoundedFormula α Γ) : Prop :=
  (∃ (s : S) (x y : α s ⊕ BVar Γ s), φ = equal (.var x) (.var y)) ∨
    (∃ (n : ℕ) (σ : Fin n → S) (R : L.Relations n σ)
      (xs : ∀ i, α (σ i) ⊕ BVar Γ (σ i)), φ = rel R (fun i ↦ .var (xs i))) ∨
    (∃ (n : ℕ) (σ : Fin n → S) (s : S) (f : L.Functions n σ s)
      (xs : ∀ i, α (σ i) ⊕ BVar Γ (σ i)) (y : α s ⊕ BVar Γ s),
        φ = equal (.func f (fun i ↦ .var (xs i))) (.var y))

/-- Unfolding characterization of `MSBoundedFormula.IsAtomicFlat`. -/
@[grind =] lemma isAtomicFlat_iff {Γ : List S} {φ : L.MSBoundedFormula α Γ} :
    φ.IsAtomicFlat ↔
      (∃ (s : S) (x y : α s ⊕ BVar Γ s), φ = equal (.var x) (.var y)) ∨
        (∃ (n : ℕ) (σ : Fin n → S) (R : L.Relations n σ)
          (xs : ∀ i, α (σ i) ⊕ BVar Γ (σ i)), φ = rel R (fun i ↦ .var (xs i))) ∨
        (∃ (n : ℕ) (σ : Fin n → S) (s : S) (f : L.Functions n σ s)
          (xs : ∀ i, α (σ i) ⊕ BVar Γ (σ i)) (y : α s ⊕ BVar Γ s),
            φ = equal (.func f (fun i ↦ .var (xs i))) (.var y)) := Iff.rfl

/-- Every flat atomic bounded formula is atomic. -/
theorem IsAtomicFlat.isAtomic {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : φ.IsAtomicFlat) : φ.IsAtomic := by
  rcases h with ⟨s, x, y, rfl⟩ | ⟨n, σ, R, xs, rfl⟩ | ⟨n, σ, s, f, xs, y, rfl⟩
  · exact isAtomic_equal _ _
  · exact isAtomic_rel _ _
  · exact isAtomic_equal _ _

/-- Flat literals: atomic flat formulas or negations of atomic flat formulas. -/
def IsFlatLiteral {Γ : List S} (φ : L.MSBoundedFormula α Γ) : Prop :=
  φ.IsAtomicFlat ∨ ∃ ψ : L.MSBoundedFormula α Γ, ψ.IsAtomicFlat ∧ φ = ∼ψ

/-- Unfolding characterization of `MSBoundedFormula.IsFlatLiteral`. -/
@[grind =] lemma isFlatLiteral_iff {Γ : List S} {φ : L.MSBoundedFormula α Γ} :
    φ.IsFlatLiteral ↔
      φ.IsAtomicFlat ∨ ∃ ψ : L.MSBoundedFormula α Γ, ψ.IsAtomicFlat ∧ φ = ∼ψ := Iff.rfl

/-- Every flat literal bounded formula is quantifier-free. -/
theorem IsFlatLiteral.isQF {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (h : φ.IsFlatLiteral) : φ.IsQF := by
  rcases h with ha | ⟨ψ, ha, rfl⟩
  · exact ha.isAtomic.isQF
  · simpa using ha.isAtomic.isQF

/-- Flat bounded formulas: finite conjunctions of flat literals (including the empty conjunction
`⊤` and binary conjunctions `φ₁ ⊓ φ₂`). -/
inductive IsFlat {Γ : List S} : L.MSBoundedFormula α Γ → Prop
  /-- The empty conjunction `⊤` is flat. -/
  | top : IsFlat (⊤ : L.MSBoundedFormula α Γ)
  /-- Every flat literal is flat. -/
  | of_isFlatLiteral {φ : L.MSBoundedFormula α Γ} (h : φ.IsFlatLiteral) : IsFlat φ
  /-- Binary conjunction preserves `IsFlat`. -/
  | inf {φ₁ φ₂ : L.MSBoundedFormula α Γ} (h₁ : φ₁.IsFlat) (h₂ : φ₂.IsFlat) : IsFlat (φ₁ ⊓ φ₂)

/-- Every flat bounded formula is quantifier-free. -/
theorem IsFlat.isQF {Γ : List S} {φ : L.MSBoundedFormula α Γ} (h : φ.IsFlat) : φ.IsQF := by
  induction h with
  | top => rfl
  | of_isFlatLiteral hl => exact hl.isQF
  | inf _ _ ih₁ ih₂ => simp only [IsQF, isQFBool_inf, Bool.and_eq_true]; exact ⟨ih₁, ih₂⟩

/-- Finite conjunctions of flat bounded formulas are flat. -/
theorem IsFlat.listInf {Γ : List S} {l : List (L.MSBoundedFormula α Γ)}
    (hl : ∀ ψ ∈ l, ψ.IsFlat) : (listInf l).IsFlat := by
  induction l with
  | nil => exact .top
  | cons ψ l ih =>
    exact .inf (hl ψ (.head _)) (ih fun θ hθ ↦ hl θ (.tail _ hθ))

/-- A universally quantified bounded formula is never flat. -/
lemma not_all_isFlat {Γ : List S} (s : S) (φ : L.MSBoundedFormula α (s :: Γ)) :
    ¬ (φ.all s).IsFlat := fun h ↦ not_all_isQF s φ h.isQF

end MSBoundedFormula

end MSLanguage

end FirstOrder

end SyntacticFragments

section FragmentWitnesses

/- Explicit universe variables parameterize symbol, sort, and variable universes. -/
universe u v w z₁

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage

private def atomicFlatWitness :
    (MSLanguage.empty.{u, v, w} (ULift.{w} ℕ)).MSFormula (fun _ ↦ ULift.{z₁} ℕ) :=
  .equal (s := ULift.up 0) (.var (Sum.inl (ULift.up 0))) (.var (Sum.inl (ULift.up 1)))

private lemma isAtomicFlat_atomicFlatWitness : (atomicFlatWitness.{u, v, w, z₁}).IsAtomicFlat :=
  Or.inl ⟨ULift.up 0, Sum.inl (ULift.up 0), Sum.inl (ULift.up 1), rfl⟩

/-- Positive witness for `MSBoundedFormula.IsAtomicFlat` on nontrivial sorts and variables. -/
theorem exists_isAtomicFlat :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (α : S → Type z₁)
      (_ : ∀ s, Nontrivial (α s)) (φ : L.MSFormula α), φ.IsAtomicFlat :=
  ⟨_, nontrivial_ulift_nat, _, _, fun _ ↦ nontrivial_ulift_nat, _, isAtomicFlat_atomicFlatWitness⟩

/-- Negative witness for `MSBoundedFormula.IsAtomicFlat` on nontrivial sorts and variables. -/
theorem exists_not_isAtomicFlat :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (α : S → Type z₁)
      (_ : ∀ s, Nontrivial (α s)) (φ : L.MSFormula α), ¬ φ.IsAtomicFlat :=
  ⟨ULift.{w} ℕ, nontrivial_ulift_nat, MSLanguage.empty _, fun _ ↦ ULift.{z₁} ℕ,
    fun _ ↦ nontrivial_ulift_nat, ⊥, fun h ↦ MSBoundedFormula.not_isAtomic_falsum h.isAtomic⟩

/-- Positive witness for `MSBoundedFormula.IsAtomic` on nontrivial sorts and variables. -/
theorem exists_isAtomic :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (α : S → Type z₁)
      (_ : ∀ s, Nontrivial (α s)) (φ : L.MSFormula α), φ.IsAtomic :=
  ⟨_, nontrivial_ulift_nat, _, _, fun _ ↦ nontrivial_ulift_nat, _,
    isAtomicFlat_atomicFlatWitness.isAtomic⟩

/-- Negative witness for `MSBoundedFormula.IsAtomic` on nontrivial sorts and variables. -/
theorem exists_not_isAtomic :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (α : S → Type z₁)
      (_ : ∀ s, Nontrivial (α s)) (φ : L.MSFormula α), ¬ φ.IsAtomic :=
  ⟨ULift.{w} ℕ, nontrivial_ulift_nat, MSLanguage.empty _, fun _ ↦ ULift.{z₁} ℕ,
    fun _ ↦ nontrivial_ulift_nat, ⊥, MSBoundedFormula.not_isAtomic_falsum⟩

/-- Positive witness for `MSBoundedFormula.IsFlatLiteral` on nontrivial sorts and variables. -/
theorem exists_isFlatLiteral :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (α : S → Type z₁)
      (_ : ∀ s, Nontrivial (α s)) (φ : L.MSFormula α), φ.IsFlatLiteral :=
  ⟨_, nontrivial_ulift_nat, _, _, fun _ ↦ nontrivial_ulift_nat, _,
    Or.inl isAtomicFlat_atomicFlatWitness⟩

/-- Negative witness for `MSBoundedFormula.IsFlatLiteral` on nontrivial sorts and variables. -/
theorem exists_not_isFlatLiteral :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (α : S → Type z₁)
      (_ : ∀ s, Nontrivial (α s)) (φ : L.MSFormula α), ¬ φ.IsFlatLiteral :=
  ⟨ULift.{w} ℕ, nontrivial_ulift_nat, MSLanguage.empty _, fun _ ↦ ULift.{z₁} ℕ,
    fun _ ↦ nontrivial_ulift_nat, ⊥,
    fun h ↦ h.elim (fun ha ↦ MSBoundedFormula.not_isAtomic_falsum ha.isAtomic)
      fun ⟨_, _, h'⟩ ↦ nomatch h'⟩

/-- Positive witness for `MSBoundedFormula.IsFlat` on nontrivial sorts and variables. -/
theorem exists_isFlat :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (α : S → Type z₁)
      (_ : ∀ s, Nontrivial (α s)) (φ : L.MSFormula α), φ.IsFlat :=
  ⟨_, nontrivial_ulift_nat, _, _, fun _ ↦ nontrivial_ulift_nat, _,
    .of_isFlatLiteral (Or.inl isAtomicFlat_atomicFlatWitness)⟩

/-- Negative witness for `MSBoundedFormula.IsFlat` on nontrivial sorts and variables. -/
theorem exists_not_isFlat :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (α : S → Type z₁)
      (_ : ∀ s, Nontrivial (α s)) (φ : L.MSFormula α), ¬ φ.IsFlat :=
  ⟨ULift.{w} ℕ, nontrivial_ulift_nat, MSLanguage.empty _, fun _ ↦ ULift.{z₁} ℕ,
    fun _ ↦ nontrivial_ulift_nat, (⊥ : MSBoundedFormula _ _ [ULift.up 0]).all (ULift.up 0),
    MSBoundedFormula.not_all_isFlat _ ⊥⟩

/-- Positive witness for `MSBoundedFormula.IsQF` on nontrivial sorts and variables. -/
theorem exists_isQF :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (α : S → Type z₁)
      (_ : ∀ s, Nontrivial (α s)) (φ : L.MSFormula α), φ.IsQF :=
  ⟨_, nontrivial_ulift_nat, _, _, fun _ ↦ nontrivial_ulift_nat, _,
    isAtomicFlat_atomicFlatWitness.isAtomic.isQF⟩

/-- Negative witness for `MSBoundedFormula.IsQF` on nontrivial sorts and variables. -/
theorem exists_not_isQF :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (α : S → Type z₁)
      (_ : ∀ s, Nontrivial (α s)) (φ : L.MSFormula α), ¬ φ.IsQF :=
  ⟨ULift.{w} ℕ, nontrivial_ulift_nat, MSLanguage.empty _, fun _ ↦ ULift.{z₁} ℕ,
    fun _ ↦ nontrivial_ulift_nat, (⊥ : MSBoundedFormula _ _ [ULift.up 0]).all (ULift.up 0),
    MSBoundedFormula.not_all_isQF _ ⊥⟩

/-- Positive witness for `MSBoundedFormula.IsExistential` on nontrivial sorts and variables. -/
theorem exists_isExistential :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (α : S → Type z₁)
      (_ : ∀ s, Nontrivial (α s)) (φ : L.MSFormula α), φ.IsExistential :=
  ⟨ULift.{w} ℕ, nontrivial_ulift_nat, MSLanguage.empty _, fun _ ↦ ULift.{z₁} ℕ,
    fun _ ↦ nontrivial_ulift_nat,
    (MSBoundedFormula.equal (s := ULift.up 0) (.var (Sum.inl (ULift.up 0)))
      (.var (Sum.inr .zero))).ex (ULift.up 0),
    .ex _ (.of_isQF (MSBoundedFormula.isAtomic_equal _ _).isQF)⟩

/-- Negative witness for `MSBoundedFormula.IsExistential` on nontrivial sorts and variables. -/
theorem exists_not_isExistential :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (α : S → Type z₁)
      (_ : ∀ s, Nontrivial (α s)) (φ : L.MSFormula α), ¬ φ.IsExistential :=
  ⟨ULift.{w} ℕ, nontrivial_ulift_nat, MSLanguage.empty _, fun _ ↦ ULift.{z₁} ℕ,
    fun _ ↦ nontrivial_ulift_nat, (⊥ : MSBoundedFormula _ _ [ULift.up 0]).all (ULift.up 0),
    MSBoundedFormula.not_all_isExistential _ ⊥⟩

/-- Positive witness for `MSBoundedFormula.IsUniversal` on nontrivial sorts and variables. -/
theorem exists_isUniversal :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (α : S → Type z₁)
      (_ : ∀ s, Nontrivial (α s)) (φ : L.MSFormula α), φ.IsUniversal :=
  ⟨ULift.{w} ℕ, nontrivial_ulift_nat, MSLanguage.empty _, fun _ ↦ ULift.{z₁} ℕ,
    fun _ ↦ nontrivial_ulift_nat,
    (MSBoundedFormula.equal (s := ULift.up 0) (.var (Sum.inl (ULift.up 0)))
      (.var (Sum.inr .zero))).all (ULift.up 0),
    .all _ (.of_isQF (MSBoundedFormula.isAtomic_equal _ _).isQF)⟩

/-- Negative witness for `MSBoundedFormula.IsUniversal` on nontrivial sorts and variables. -/
theorem exists_not_isUniversal :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (α : S → Type z₁)
      (_ : ∀ s, Nontrivial (α s)) (φ : L.MSFormula α), ¬ φ.IsUniversal :=
  ⟨ULift.{w} ℕ, nontrivial_ulift_nat, MSLanguage.empty _, fun _ ↦ ULift.{z₁} ℕ,
    fun _ ↦ nontrivial_ulift_nat, (⊥ : MSBoundedFormula _ _ [ULift.up 0]).ex (ULift.up 0),
    MSBoundedFormula.not_ex_isUniversal _ ⊥⟩

/-- Positive witness for `MSBoundedFormula.IsUniversalExistential` on nontrivial sorts. -/
theorem exists_isUniversalExistential :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (α : S → Type z₁)
      (_ : ∀ s, Nontrivial (α s)) (φ : L.MSFormula α), φ.IsUniversalExistential :=
  ⟨ULift.{w} ℕ, nontrivial_ulift_nat, MSLanguage.empty _, fun _ ↦ ULift.{z₁} ℕ,
    fun _ ↦ nontrivial_ulift_nat,
    ((MSBoundedFormula.equal (s := ULift.up 0) (.var (Sum.inr (.succ .zero)))
      (.var (Sum.inr .zero))).ex (ULift.up 0)).all (ULift.up 0),
    .all _ (.of_isExistential (.ex _ (.of_isQF (MSBoundedFormula.isAtomic_equal _ _).isQF)))⟩

/-- Negative witness for `MSBoundedFormula.IsUniversalExistential` on nontrivial sorts. -/
theorem exists_not_isUniversalExistential :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (α : S → Type z₁)
      (_ : ∀ s, Nontrivial (α s)) (φ : L.MSFormula α), ¬ φ.IsUniversalExistential :=
  ⟨ULift.{w} ℕ, nontrivial_ulift_nat, MSLanguage.empty _, fun _ ↦ ULift.{z₁} ℕ,
    fun _ ↦ nontrivial_ulift_nat,
    ((⊥ : MSBoundedFormula _ _ [ULift.up 0, ULift.up 0]).all (ULift.up 0)).ex (ULift.up 0),
    MSBoundedFormula.not_ex_all_isUniversalExistential _ _ ⊥⟩

/-- Positive witness for `MSBoundedFormula.IsPositiveExistential` on nontrivial sorts. -/
theorem exists_isPositiveExistential :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (α : S → Type z₁)
      (_ : ∀ s, Nontrivial (α s)) (φ : L.MSFormula α), φ.IsPositiveExistential :=
  ⟨_, nontrivial_ulift_nat, _, _, fun _ ↦ nontrivial_ulift_nat, atomicFlatWitness, .equal _ _⟩

/-- Negative witness for `MSBoundedFormula.IsPositiveExistential` on nontrivial sorts. -/
theorem exists_not_isPositiveExistential :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (α : S → Type z₁)
      (_ : ∀ s, Nontrivial (α s)) (φ : L.MSFormula α), ¬ φ.IsPositiveExistential :=
  ⟨_, nontrivial_ulift_nat, _, _, fun _ ↦ nontrivial_ulift_nat, ∼atomicFlatWitness,
    MSBoundedFormula.not_isPositiveExistential_not_equal _ _⟩

/-- Positive witness for `MSBoundedFormula.IsPositive` on nontrivial sorts and variables. -/
theorem exists_isPositive :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (α : S → Type z₁)
      (_ : ∀ s, Nontrivial (α s)) (φ : L.MSFormula α), φ.IsPositive :=
  ⟨_, nontrivial_ulift_nat, _, _, fun _ ↦ nontrivial_ulift_nat, atomicFlatWitness, .equal _ _⟩

/-- Negative witness for `MSBoundedFormula.IsPositive` on nontrivial sorts and variables. -/
theorem exists_not_isPositive :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (α : S → Type z₁)
      (_ : ∀ s, Nontrivial (α s)) (φ : L.MSFormula α), ¬ φ.IsPositive :=
  ⟨_, nontrivial_ulift_nat, _, _, fun _ ↦ nontrivial_ulift_nat, ∼atomicFlatWitness,
    MSBoundedFormula.not_isPositive_not_equal _ _⟩

end FirstOrder.MSLanguage

end FragmentWitnesses
