module

public import Mathlib.ModelTheory.Order

import TauCeti.ModelTheory.Order

/-!
# End Extensions, Cofinal Embeddings, and Bounded-Quantifier Persistence

Order-theoretic substructures and embeddings over ordered first-order languages
(`FirstOrder.Language.IsOrdered`), together with bounded quantifiers and the ordered
$\Delta_0 / \Sigma_1 / \Pi_1$ syntactic hierarchy on `FirstOrder.Language.BoundedFormula`.

## Main declarations

- `Substructure.IsInitialSegment`, `Substructure.IsProperCut`, `Embedding.IsEndExtension`,
  `Embedding.IsProperEndExtension`, `Embedding.IsCofinal`, `ElementaryEmbedding.IsEndExtension`,
  `ElementaryEmbedding.IsProperEndExtension`, `ElementaryEmbedding.IsCofinal`,
  `Embedding.isEndExtension_and_isCofinal_iff_surjective`
- `Embedding.convexHullSet`, `Embedding.convexHullSubstructure`, `Embedding.toConvexHull`,
  `Embedding.isCofinal_codRestrict_and_isEndExtension_subtype_iff`
- `BoundedFormula.bdAllLe`, `BoundedFormula.bdExLe`, `BoundedFormula.bdAllLt`,
  `BoundedFormula.bdExLt`, `BoundedFormula.IsOrderDelta0`, `BoundedFormula.IsOrderSigma1`,
  `BoundedFormula.IsOrderPi1`, `Embedding.IsEndExtension.realize_isOrderDelta0_iff`,
  `Embedding.IsEndExtension.realize_of_isOrderSigma1`,
  `Embedding.IsEndExtension.realize_of_isOrderPi1`
-/

@[expose] public section

namespace FirstOrder.Language
open FirstOrder Structure
/-! ### 1. Initial segments and proper cuts -/
namespace Substructure
section LE
variable {L : Language} {M : Type*} [L.Structure M] [LE M]
/-- An `L`-substructure `S` of `M` is an *initial segment* if `(S : Set M)` is a lower set. -/
def IsInitialSegment (S : L.Substructure M) : Prop := IsLowerSet (S : Set M)

/-- Definitional equation unfolding `Substructure.IsInitialSegment` as `IsLowerSet`. -/
theorem isInitialSegment_def (S : L.Substructure M) :
    S.IsInitialSegment = IsLowerSet (S : Set M) := rfl

/-- Elementwise characterization of `Substructure.IsInitialSegment`. -/
@[simp, grind =] theorem isInitialSegment_iff {S : L.Substructure M} :
    S.IsInitialSegment ↔ ∀ ⦃a b : M⦄, a ∈ S → b ≤ a → b ∈ S :=
  ⟨fun h _ _ ha hba ↦ h hba ha, fun h _ _ hba ha ↦ h ha hba⟩

/-- The top substructure `⊤ : L.Substructure M` is an initial segment. -/
theorem IsInitialSegment.top : (⊤ : L.Substructure M).IsInitialSegment := isLowerSet_univ

/-- Binary infima of initial-segment substructures are initial segments. -/
theorem IsInitialSegment.inf {S T : L.Substructure M}
    (hS : S.IsInitialSegment) (hT : T.IsInitialSegment) : (S ⊓ T).IsInitialSegment := hS.inter hT

/-- Arbitrary set infima of initial-segment substructures are initial segments. -/
theorem IsInitialSegment.sInf {𝒜 : Set (L.Substructure M)}
    (h𝒜 : ∀ S ∈ 𝒜, S.IsInitialSegment) : (InfSet.sInf 𝒜).IsInitialSegment := isLowerSet_iInter₂ h𝒜

/-- Indexed infima of initial-segment substructures are initial segments. -/
theorem IsInitialSegment.iInf {ι : Sort*} {S : ι → L.Substructure M}
    (hS : ∀ i, (S i).IsInitialSegment) : (⨅ i, S i).IsInitialSegment := by
  rw [isInitialSegment_def, coe_iInf]; exact isLowerSet_iInter hS

/-- Over a purely relational language, the bottom substructure `⊥` is an initial segment. -/
theorem IsInitialSegment.bot [L.IsRelational] : (⊥ : L.Substructure M).IsInitialSegment := by
  rw [isInitialSegment_iff]; intro a _ ha _
  rw [← closure_empty, mem_closure_iff_of_isRelational] at ha; exact ha.elim

/-- An `L`-substructure `S` of `M` is a *proper cut* if it is a nonempty, proper initial segment. -/
def IsProperCut (S : L.Substructure M) : Prop :=
  S.IsInitialSegment ∧ (S : Set M).Nonempty ∧ (S : Set M) ≠ Set.univ

/-- Definitional equation unfolding `Substructure.IsProperCut`. -/
theorem isProperCut_def (S : L.Substructure M) :
    S.IsProperCut = (S.IsInitialSegment ∧ (S : Set M).Nonempty ∧ (S : Set M) ≠ Set.univ) := rfl

/-- Characterization of `Substructure.IsProperCut` as a nonempty proper initial segment. -/
@[simp, grind =] theorem isProperCut_iff {S : L.Substructure M} :
    S.IsProperCut ↔ S.IsInitialSegment ∧ (S : Set M).Nonempty ∧ (S : Set M) ≠ Set.univ := Iff.rfl

/-- Every proper cut is an initial segment. -/
theorem IsProperCut.isInitialSegment {S : L.Substructure M} (hS : S.IsProperCut) :
    S.IsInitialSegment := hS.1

/-- Every proper cut has a nonempty underlying carrier. -/
theorem IsProperCut.nonempty {S : L.Substructure M} (hS : S.IsProperCut) :
    (S : Set M).Nonempty := hS.2.1

/-- Every proper cut is strictly contained in the ambient structure. -/
theorem IsProperCut.ne_univ {S : L.Substructure M} (hS : S.IsProperCut) :
    (S : Set M) ≠ Set.univ := hS.2.2

/-- The top substructure `⊤` is never a proper cut. -/
theorem not_isProperCut_top : ¬ (⊤ : L.Substructure M).IsProperCut := fun h ↦ h.ne_univ rfl
end LE
section LinearOrder
variable {L : Language} {M : Type*} [L.Structure M] [LinearOrder M]
/-- Over a linear order `M`, `S` is an initial segment iff every `a ∈ S` is `< b` for `b ∉ S`. -/
theorem isInitialSegment_iff_forall_notMem_lt {S : L.Substructure M} :
    S.IsInitialSegment ↔ ∀ ⦃a b : M⦄, a ∈ S → b ∉ S → a < b := by
  rw [isInitialSegment_iff]
  exact ⟨fun h _ _ ha hb ↦ lt_of_not_ge fun hba ↦ hb (h ha hba),
    fun h _ _ ha hba ↦ by_contra fun hb ↦ not_lt_of_ge hba (h ha hb)⟩

/-- Every element of a proper cut in a linear order is strictly less than every element outside. -/
theorem IsProperCut.lt_of_notMem {S : L.Substructure M} (hS : S.IsProperCut)
    {a b : M} (ha : a ∈ S) (hb : b ∉ S) : a < b :=
  isInitialSegment_iff_forall_notMem_lt.mp hS.isInitialSegment ha hb
end LinearOrder
end Substructure
/-! ### 2. End extensions, proper end extensions, and cofinal embeddings -/
section MapLeHelper
private lemma map_le_iff_of_orderedStructure {L : Language} [L.IsOrdered]
    {M N : Type*} [L.Structure M] [L.Structure N] [LE M] [LE N]
    [L.OrderedStructure M] [L.OrderedStructure N]
    {F : Type*} [FunLike F M N] [L.StrongHomClass F M N] (f : F) {a b : M} : f a ≤ f b ↔ a ≤ b := by
  simpa only [relMap_leSymb, Fin.isValue, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] using StrongHomClass.map_rel f leSymb ![a, b]

private lemma map_le_of_orderedStructure {L : Language} [L.IsOrdered]
    {M N : Type*} [L.Structure M] [L.Structure N] [LE M] [LE N]
    [L.OrderedStructure M] [L.OrderedStructure N]
    {F : Type*} [FunLike F M N] [L.HomClass F M N] (f : F) {a b : M} (hab : a ≤ b) : f a ≤ f b := by
  have h := HomClass.map_rel f leSymb ![a, b]
  simp only [relMap_leSymb, Fin.isValue, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h; exact h hab
end MapLeHelper
namespace Embedding
section LE
variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N] [LE N]
/-- `f : M ↪[L] N` is an *end extension* if `Set.range f` is downward closed in `N`. -/
def IsEndExtension (f : M ↪[L] N) : Prop := ∀ ⦃a : M⦄ ⦃b : N⦄, b ≤ f a → b ∈ Set.range f

/-- Definitional equation unfolding `Embedding.IsEndExtension`. -/
theorem isEndExtension_def (f : M ↪[L] N) :
    f.IsEndExtension = (∀ ⦃a : M⦄ ⦃b : N⦄, b ≤ f a → b ∈ Set.range f) := rfl

/-- Elementwise characterization of `Embedding.IsEndExtension`. -/
@[simp, grind =] theorem isEndExtension_iff {f : M ↪[L] N} :
    f.IsEndExtension ↔ ∀ ⦃a : M⦄ ⦃b : N⦄, b ≤ f a → b ∈ Set.range f := Iff.rfl

/-- `f : M ↪[L] N` is an end extension iff `f.toHom.range` is an initial segment of `N`. -/
theorem isEndExtension_iff_isInitialSegment_range {f : M ↪[L] N} :
    f.IsEndExtension ↔ f.toHom.range.IsInitialSegment := by
  rw [Substructure.isInitialSegment_iff, isEndExtension_iff]
  exact ⟨fun hf _ _ ⟨_, ha⟩ hba ↦ hf (ha ▸ hba), fun hf a _ hba ↦ hf (f.toHom.mem_range_self a) hba⟩

/-- Every surjective `L`-embedding is an end extension. -/
theorem IsEndExtension.of_surjective {f : M ↪[L] N} (hf : Function.Surjective f) :
    f.IsEndExtension := fun _ b _ ↦ hf b

/-- `f : M ↪[L] N` is a *proper end extension* if it is a non-surjective end extension. -/
def IsProperEndExtension (f : M ↪[L] N) : Prop := f.IsEndExtension ∧ ¬ Function.Surjective f

/-- Definitional equation unfolding `Embedding.IsProperEndExtension`. -/
theorem isProperEndExtension_def (f : M ↪[L] N) :
    f.IsProperEndExtension = (f.IsEndExtension ∧ ¬ Function.Surjective f) := rfl

/-- Characterization of `Embedding.IsProperEndExtension` as a non-surjective end extension. -/
@[simp, grind =] theorem isProperEndExtension_iff {f : M ↪[L] N} :
    f.IsProperEndExtension ↔ f.IsEndExtension ∧ ¬ Function.Surjective f := Iff.rfl

/-- Every proper end extension is an end extension. -/
theorem IsProperEndExtension.isEndExtension {f : M ↪[L] N} (hf : f.IsProperEndExtension) :
    f.IsEndExtension := hf.1

/-- Every proper end extension is non-surjective. -/
theorem IsProperEndExtension.not_surjective {f : M ↪[L] N} (hf : f.IsProperEndExtension) :
    ¬ Function.Surjective f := hf.2

/-- `f : M ↪[L] N` is *cofinal* if every element of `N` is bounded above by `Set.range f`. -/
def IsCofinal (f : M ↪[L] N) : Prop := ∀ b : N, ∃ a : M, b ≤ f a

/-- Definitional equation unfolding `Embedding.IsCofinal`. -/
theorem isCofinal_def (f : M ↪[L] N) : f.IsCofinal = (∀ b : N, ∃ a : M, b ≤ f a) := rfl

/-- Elementwise characterization of `Embedding.IsCofinal`. -/
@[simp, grind =] theorem isCofinal_iff {f : M ↪[L] N} :
    f.IsCofinal ↔ ∀ b : N, ∃ a : M, b ≤ f a := Iff.rfl
end LE
/-- The identity `L`-embedding is an end extension. -/
theorem IsEndExtension.refl {L : Language} {M : Type*} [L.Structure M] [LE M] :
    (Embedding.refl L M).IsEndExtension := fun _ b _ ↦ ⟨b, rfl⟩

/-- The identity `L`-embedding on a preordered structure is cofinal. -/
theorem IsCofinal.refl {L : Language} {M : Type*} [L.Structure M] [Preorder M] :
    (Embedding.refl L M).IsCofinal := fun b ↦ ⟨b, le_rfl⟩
section CompEnd
variable {L : Language} [L.IsOrdered] {M N P : Type*} [L.Structure M] [L.Structure N]
  [L.Structure P] [LE N] [LE P] [L.OrderedStructure N] [L.OrderedStructure P]
/-- Composition of end extensions is an end extension. -/
theorem IsEndExtension.comp {f : M ↪[L] N} {g : N ↪[L] P}
    (hg : g.IsEndExtension) (hf : f.IsEndExtension) : (g.comp f).IsEndExtension := by
  intro a c hc; obtain ⟨b, rfl⟩ := hg hc
  obtain ⟨a', rfl⟩ := hf ((map_le_iff_of_orderedStructure g).mp hc); exact ⟨a', rfl⟩

/-- Left cancellation for end extensions: if `g.comp f` is an end extension, so is `f`. -/
theorem IsEndExtension.of_comp_left {f : M ↪[L] N} {g : N ↪[L] P}
    (hgf : (g.comp f).IsEndExtension) : f.IsEndExtension := by
  intro a b hba
  obtain ⟨a', ha'⟩ := hgf (map_le_of_orderedStructure g hba : g b ≤ (g.comp f) a)
  exact ⟨a', g.injective ha'⟩
end CompEnd
/-- Right cancellation for cofinal embeddings: if `g.comp f` is cofinal, then `g` is cofinal. -/
theorem IsCofinal.of_comp_right {L : Language} {M N P : Type*} [L.Structure M] [L.Structure N]
    [L.Structure P] [LE P] {f : M ↪[L] N} {g : N ↪[L] P} (hgf : (g.comp f).IsCofinal) :
    g.IsCofinal := fun c ↦ let ⟨a, ha⟩ := hgf c; ⟨f a, ha⟩

/-- Left cancellation for cofinal embeddings: if `g.comp f` is cofinal, then `f` is cofinal. -/
theorem IsCofinal.of_comp_left {L : Language} [L.IsOrdered] {M N P : Type*} [L.Structure M]
    [L.Structure N] [L.Structure P] [LE N] [LE P] [L.OrderedStructure N] [L.OrderedStructure P]
    {f : M ↪[L] N} {g : N ↪[L] P} (hgf : (g.comp f).IsCofinal) : f.IsCofinal :=
  fun b ↦ let ⟨a, ha⟩ := hgf (g b); ⟨a, (map_le_iff_of_orderedStructure g).mp ha⟩

/-- Composition of cofinal embeddings into a preordered target is cofinal. -/
theorem IsCofinal.comp {L : Language} [L.IsOrdered] {M N P : Type*} [L.Structure M]
    [L.Structure N] [L.Structure P] [LE N] [Preorder P] [L.OrderedStructure N]
    [L.OrderedStructure P] {f : M ↪[L] N} {g : N ↪[L] P} (hg : g.IsCofinal) (hf : f.IsCofinal) :
    (g.comp f).IsCofinal :=
  fun c ↦ let ⟨b, hcb⟩ := hg c; let ⟨a, hba⟩ := hf b
    ⟨a, hcb.trans (map_le_of_orderedStructure g hba)⟩
section Rigidity
variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N] [Preorder N]
/-- Every surjective `L`-embedding into a preordered structure is cofinal. -/
theorem IsCofinal.of_surjective {f : M ↪[L] N} (hf : Function.Surjective f) :
    f.IsCofinal := fun b ↦ let ⟨a, ha⟩ := hf b; ⟨a, ha.ge⟩

/-- Over a preordered `N`, `f : M ↪[L] N` is an end extension and cofinal iff surjective. -/
theorem isEndExtension_and_isCofinal_iff_surjective {f : M ↪[L] N} :
    f.IsEndExtension ∧ f.IsCofinal ↔ Function.Surjective f :=
  ⟨fun ⟨hend, hcof⟩ b ↦ let ⟨_, hba⟩ := hcof b; hend hba,
   fun hsurj ↦ ⟨.of_surjective hsurj, .of_surjective hsurj⟩⟩

/-- No proper end extension into a preordered `L`-structure is cofinal. -/
theorem IsProperEndExtension.not_isCofinal {f : M ↪[L] N} (hf : f.IsProperEndExtension) :
    ¬ f.IsCofinal :=
  fun hcof ↦ hf.not_surjective (isEndExtension_and_isCofinal_iff_surjective.mp ⟨hf.1, hcof⟩)
end Rigidity
section LinearOrder
variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N] [LinearOrder N]
/-- Over a linear order `N`, `f` is an end extension iff `N \ Set.range f` dominates `f`. -/
theorem isEndExtension_iff_forall_notMem_lt {f : M ↪[L] N} :
    f.IsEndExtension ↔ ∀ ⦃b : N⦄, b ∉ Set.range f → ∀ a : M, f a < b := by
  rw [isEndExtension_iff_isInitialSegment_range, Substructure.isInitialSegment_iff_forall_notMem_lt]
  exact ⟨fun h _ hb a ↦ h (f.toHom.mem_range_self a) hb, fun h _ _ ⟨a, ha⟩ hb ↦ ha ▸ h hb a⟩

/-- Over a linear order `N`, `f` is a proper end extension iff `∃ b ∉ Set.range f`. -/
theorem isProperEndExtension_iff_exists_notMem_range {f : M ↪[L] N} :
    f.IsProperEndExtension ↔ f.IsEndExtension ∧ ∃ b : N, b ∉ Set.range f := by
  rw [isProperEndExtension_iff, Function.Surjective]; simp only [Set.mem_range, not_forall]

/-- Every proper end extension into a linear order admits an element above `Set.range f`. -/
theorem IsProperEndExtension.exists_forall_lt {f : M ↪[L] N} (hf : f.IsProperEndExtension) :
    ∃ b : N, ∀ a : M, f a < b :=
  let ⟨hend, b, hb⟩ := isProperEndExtension_iff_exists_notMem_range.mp hf
  ⟨b, isEndExtension_iff_forall_notMem_lt.mp hend hb⟩
end LinearOrder
end Embedding
namespace Equiv
/-- Every `L`-isomorphism `e : M ≃[L] N` is an end extension. -/
theorem isEndExtension {L : Language} {M N : Type*} [L.Structure M] [L.Structure N] [LE N]
    (e : M ≃[L] N) : e.toEmbedding.IsEndExtension :=
  Embedding.IsEndExtension.of_surjective e.surjective

/-- Every `L`-isomorphism `e : M ≃[L] N` into a preordered structure is cofinal. -/
theorem isCofinal {L : Language} {M N : Type*} [L.Structure M] [L.Structure N] [Preorder N]
    (e : M ≃[L] N) : e.toEmbedding.IsCofinal :=
  Embedding.IsCofinal.of_surjective e.surjective
end Equiv
namespace ElementaryEmbedding
section LE
variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N] [LE N]
/-- `f : M ↪ₑ[L] N` is an *elementary end extension* if `f.toEmbedding` is an end extension. -/
def IsEndExtension (f : M ↪ₑ[L] N) : Prop := f.toEmbedding.IsEndExtension

/-- Definitional equation unfolding `ElementaryEmbedding.IsEndExtension`. -/
theorem isEndExtension_def (f : M ↪ₑ[L] N) : f.IsEndExtension = f.toEmbedding.IsEndExtension := rfl

/-- Equivalence between `f.toEmbedding.IsEndExtension` and `f.IsEndExtension`. -/
@[grind =] theorem isEndExtension_toEmbedding {f : M ↪ₑ[L] N} :
    f.toEmbedding.IsEndExtension ↔ f.IsEndExtension := Iff.rfl

/-- Elementwise characterization of `ElementaryEmbedding.IsEndExtension`. -/
@[simp, grind =] theorem isEndExtension_iff {f : M ↪ₑ[L] N} :
    f.IsEndExtension ↔ ∀ ⦃a : M⦄ ⦃b : N⦄, b ≤ f a → b ∈ Set.range f := Iff.rfl

/-- `f : M ↪ₑ[L] N` is a *proper elementary end extension* if `f.toEmbedding` is proper. -/
def IsProperEndExtension (f : M ↪ₑ[L] N) : Prop := f.toEmbedding.IsProperEndExtension

/-- Definitional equation unfolding `ElementaryEmbedding.IsProperEndExtension`. -/
theorem isProperEndExtension_def (f : M ↪ₑ[L] N) :
    f.IsProperEndExtension = f.toEmbedding.IsProperEndExtension := rfl

/-- Equivalence between `f.toEmbedding.IsProperEndExtension` and `f.IsProperEndExtension`. -/
@[grind =] theorem isProperEndExtension_toEmbedding {f : M ↪ₑ[L] N} :
    f.toEmbedding.IsProperEndExtension ↔ f.IsProperEndExtension := Iff.rfl

/-- Characterization of `ElementaryEmbedding.IsProperEndExtension`. -/
@[simp, grind =] theorem isProperEndExtension_iff {f : M ↪ₑ[L] N} :
    f.IsProperEndExtension ↔ f.IsEndExtension ∧ ¬ Function.Surjective f := Iff.rfl

/-- `f : M ↪ₑ[L] N` is *cofinal* if `f.toEmbedding` is cofinal. -/
def IsCofinal (f : M ↪ₑ[L] N) : Prop := f.toEmbedding.IsCofinal

/-- Definitional equation unfolding `ElementaryEmbedding.IsCofinal`. -/
theorem isCofinal_def (f : M ↪ₑ[L] N) : f.IsCofinal = f.toEmbedding.IsCofinal := rfl

/-- Equivalence between `f.toEmbedding.IsCofinal` and `f.IsCofinal`. -/
@[grind =] theorem isCofinal_toEmbedding {f : M ↪ₑ[L] N} :
    f.toEmbedding.IsCofinal ↔ f.IsCofinal := Iff.rfl

/-- Elementwise characterization of `ElementaryEmbedding.IsCofinal`. -/
@[simp, grind =] theorem isCofinal_iff {f : M ↪ₑ[L] N} :
    f.IsCofinal ↔ ∀ b : N, ∃ a : M, b ≤ f a := Iff.rfl
end LE
/-- The identity elementary embedding is an elementary end extension. -/
theorem IsEndExtension.refl {L : Language} {M : Type*} [L.Structure M] [LE M] :
    (ElementaryEmbedding.refl L M).IsEndExtension := fun _ b _ ↦ ⟨b, rfl⟩

/-- The identity elementary embedding on a preordered structure is cofinal. -/
theorem IsCofinal.refl {L : Language} {M : Type*} [L.Structure M] [Preorder M] :
    (ElementaryEmbedding.refl L M).IsCofinal := fun b ↦ ⟨b, le_rfl⟩

/-- Composition of elementary end extensions is an elementary end extension. -/
theorem IsEndExtension.comp {L : Language} [L.IsOrdered] {M N P : Type*} [L.Structure M]
    [L.Structure N] [L.Structure P] [LE N] [LE P] [L.OrderedStructure N] [L.OrderedStructure P]
    {f : M ↪ₑ[L] N} {g : N ↪ₑ[L] P} (hg : g.IsEndExtension) (hf : f.IsEndExtension) :
    (g.comp f).IsEndExtension := Embedding.IsEndExtension.comp hg hf

/-- Composition of cofinal elementary embeddings into a preordered target is cofinal. -/
theorem IsCofinal.comp {L : Language} [L.IsOrdered] {M N P : Type*} [L.Structure M]
    [L.Structure N] [L.Structure P] [LE N] [Preorder P] [L.OrderedStructure N]
    [L.OrderedStructure P] {f : M ↪ₑ[L] N} {g : N ↪ₑ[L] P} (hg : g.IsCofinal) (hf : f.IsCofinal) :
    (g.comp f).IsCofinal := Embedding.IsCofinal.comp hg hf
end ElementaryEmbedding
/-! ### 3. Canonical convex-hull factorization -/
namespace Embedding
section ConvexHullSet
variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N]
/-- The downward closure `C_f = {b : N | ∃ a : M, b ≤ f a}` of the image of `f : M ↪[L] N`. -/
def convexHullSet [LE N] (f : M ↪[L] N) : Set N := {b : N | ∃ a : M, b ≤ f a}

/-- Definitional equation unfolding `Embedding.convexHullSet`. -/
theorem convexHullSet_def [LE N] (f : M ↪[L] N) :
    f.convexHullSet = {b : N | ∃ a : M, b ≤ f a} := rfl

/-- Membership characterization for `Embedding.convexHullSet`. -/
@[simp, grind =] theorem mem_convexHullSet_iff [LE N] {f : M ↪[L] N} {b : N} :
    b ∈ f.convexHullSet ↔ ∃ a : M, b ≤ f a := Iff.rfl

/-- Every lower set of `N` containing `Set.range f` contains `f.convexHullSet`. -/
theorem convexHullSet_subset_of_isLowerSet [LE N] {f : M ↪[L] N} {s : Set N}
    (hs : IsLowerSet s) (hr : Set.range f ⊆ s) : f.convexHullSet ⊆ s :=
  fun _ ⟨a, hba⟩ ↦ hs hba (hr ⟨a, rfl⟩)

/-- Over a preordered structure `N`, `f.convexHullSet` is a lower set. -/
theorem isLowerSet_convexHullSet [Preorder N] (f : M ↪[L] N) : IsLowerSet f.convexHullSet :=
  fun _ _ hcb ⟨a, hba⟩ ↦ ⟨a, hcb.trans hba⟩

/-- Over a preordered structure `N`, `Set.range f` is contained in `f.convexHullSet`. -/
theorem range_subset_convexHullSet [Preorder N] (f : M ↪[L] N) :
    Set.range f ⊆ f.convexHullSet := fun _ ⟨a, ha⟩ ↦ ⟨a, ha.ge⟩

/-- An embedding `f : M ↪[L] N` is cofinal iff `f.convexHullSet = Set.univ`. -/
theorem isCofinal_iff_convexHullSet_eq_univ [LE N] {f : M ↪[L] N} :
    f.IsCofinal ↔ f.convexHullSet = Set.univ := by
  rw [isCofinal_iff, Set.eq_univ_iff_forall]; rfl

/-- Corestriction to `S ⊇ Set.range f` is cofinal and `S.subtype` is end iff `S = C_f`. -/
theorem isCofinal_codRestrict_and_isEndExtension_subtype_iff [Preorder N]
    {f : M ↪[L] N} {S : L.Substructure N} (hS : ∀ a : M, f a ∈ S) :
    (f.codRestrict S hS).IsCofinal ∧ S.subtype.IsEndExtension ↔ (S : Set N) = f.convexHullSet := by
  have hrange : Set.range f ⊆ (S : Set N) := fun _ ⟨a, ha⟩ ↦ ha ▸ hS a
  rw [isEndExtension_iff_isInitialSegment_range, Substructure.range_subtype]
  refine ⟨fun ⟨hcof, hinit⟩ ↦ Set.Subset.antisymm (fun b hb ↦ hcof ⟨b, hb⟩)
    (convexHullSet_subset_of_isLowerSet hinit hrange), fun hEq ↦ ⟨fun ⟨b, hb⟩ ↦ ?_, ?_⟩⟩
  · have hb' : b ∈ f.convexHullSet := hEq ▸ hb; exact hb'
  · rw [Substructure.isInitialSegment_def, hEq]; exact f.isLowerSet_convexHullSet
end ConvexHullSet
section RelationalFactorization
variable {L : Language} [L.IsRelational] {M N : Type*} [L.Structure M] [L.Structure N] [Preorder N]
/-- Over a relational language `L`, `f.convexHullSet` forms a canonical `L`-substructure of `N`. -/
def convexHullSubstructure (f : M ↪[L] N) : L.Substructure N where
  carrier := f.convexHullSet
  fun_mem {_} fn := isEmptyElim fn

/-- The underlying carrier of `f.convexHullSubstructure` is `f.convexHullSet`. -/
@[simp, grind =] theorem coe_convexHullSubstructure (f : M ↪[L] N) :
    (f.convexHullSubstructure : Set N) = f.convexHullSet := rfl

/-- Membership characterization for `f.convexHullSubstructure`. -/
@[simp, grind =] theorem mem_convexHullSubstructure_iff {f : M ↪[L] N} {b : N} :
    b ∈ f.convexHullSubstructure ↔ ∃ a : M, b ≤ f a := Iff.rfl

/-- Canonical corestriction `M ↪[L] f.convexHullSubstructure` over a relational language. -/
def toConvexHull (f : M ↪[L] N) : M ↪[L] f.convexHullSubstructure :=
  f.codRestrict f.convexHullSubstructure fun a ↦ ⟨a, le_rfl⟩

/-- Definitional equation unfolding `Embedding.toConvexHull`. -/
theorem toConvexHull_def (f : M ↪[L] N) :
    f.toConvexHull = f.codRestrict f.convexHullSubstructure (fun a ↦ ⟨a, le_rfl⟩) := rfl

/-- Coercion of `f.toConvexHull a` to `N` equals `f a`. -/
@[simp, grind =] theorem coe_toConvexHull_apply (f : M ↪[L] N) (a : M) :
    (f.toConvexHull a : N) = f a := rfl

/-- The canonical corestriction `f.toConvexHull` is cofinal. -/
theorem isCofinal_toConvexHull (f : M ↪[L] N) : f.toConvexHull.IsCofinal :=
  fun ⟨_, a, hba⟩ ↦ ⟨a, hba⟩

/-- The inclusion `f.convexHullSubstructure.subtype` is an end extension. -/
theorem isEndExtension_subtype_convexHullSubstructure (f : M ↪[L] N) :
    f.convexHullSubstructure.subtype.IsEndExtension :=
  fun ⟨_, a, hba⟩ c hcb ↦ ⟨⟨c, a, hcb.trans hba⟩, rfl⟩

/-- Canonical factorization `f.convexHullSubstructure.subtype.comp f.toConvexHull = f`. -/
@[simp, grind =] theorem subtype_comp_toConvexHull (f : M ↪[L] N) :
    f.convexHullSubstructure.subtype.comp f.toConvexHull = f := by ext a; rfl

/-- Uniqueness of the intermediate substructure in the relational convex-hull factorization. -/
theorem eq_convexHullSubstructure_of_factorization {f : M ↪[L] N}
    {S : L.Substructure N} (hS : ∀ a : M, f a ∈ S)
    (hcof : (f.codRestrict S hS).IsCofinal) (hend : S.subtype.IsEndExtension) :
    S = f.convexHullSubstructure :=
  SetLike.coe_injective <| (isCofinal_codRestrict_and_isEndExtension_subtype_iff hS).mp ⟨hcof, hend⟩
end RelationalFactorization
end Embedding
/-! ### 4. Bounded quantifiers and the ordered $\Delta_0 / \Sigma_1 / \Pi_1$ hierarchy -/
namespace BoundedFormula
section BoundedQuantifiers
variable {L : Language} [L.IsOrdered] {α : Type*} {n : ℕ}
/-- Bounded universal quantification $(\forall v_n \le t)\,\varphi$ over an ordered language `L`. -/
def bdAllLe (t : L.Term (α ⊕ Fin n)) (φ : L.BoundedFormula α (n + 1)) : L.BoundedFormula α n :=
  ∀' (((Term.var (Sum.inr (Fin.last n))).le (t.relabel (Sum.map id Fin.castSucc))) ⟹ φ)

/-- Definitional equation unfolding `BoundedFormula.bdAllLe`. -/
theorem bdAllLe_def (t : L.Term (α ⊕ Fin n)) (φ : L.BoundedFormula α (n + 1)) :
    bdAllLe t φ =
      (∀' (((Term.var (Sum.inr (Fin.last n))).le (t.relabel (Sum.map id Fin.castSucc))) ⟹ φ)) := rfl

/-- Bounded existential quantification $(\exists v_n \le t)\,\varphi$ over an ordered language. -/
def bdExLe (t : L.Term (α ⊕ Fin n)) (φ : L.BoundedFormula α (n + 1)) : L.BoundedFormula α n :=
  ∃' (((Term.var (Sum.inr (Fin.last n))).le (t.relabel (Sum.map id Fin.castSucc))) ⊓ φ)

/-- Definitional equation unfolding `BoundedFormula.bdExLe`. -/
theorem bdExLe_def (t : L.Term (α ⊕ Fin n)) (φ : L.BoundedFormula α (n + 1)) :
    bdExLe t φ =
      (∃' (((Term.var (Sum.inr (Fin.last n))).le (t.relabel (Sum.map id Fin.castSucc))) ⊓ φ)) := rfl

/-- Strict bounded universal quantification $(\forall v_n < t)\,\varphi$. -/
def bdAllLt (t : L.Term (α ⊕ Fin n)) (φ : L.BoundedFormula α (n + 1)) : L.BoundedFormula α n :=
  ∀' (((Term.var (Sum.inr (Fin.last n))).lt (t.relabel (Sum.map id Fin.castSucc))) ⟹ φ)

/-- Definitional equation unfolding `BoundedFormula.bdAllLt`. -/
theorem bdAllLt_def (t : L.Term (α ⊕ Fin n)) (φ : L.BoundedFormula α (n + 1)) :
    bdAllLt t φ =
      (∀' (((Term.var (Sum.inr (Fin.last n))).lt (t.relabel (Sum.map id Fin.castSucc))) ⟹ φ)) := rfl

/-- Strict bounded existential quantification $(\exists v_n < t)\,\varphi$. -/
def bdExLt (t : L.Term (α ⊕ Fin n)) (φ : L.BoundedFormula α (n + 1)) : L.BoundedFormula α n :=
  ∃' (((Term.var (Sum.inr (Fin.last n))).lt (t.relabel (Sum.map id Fin.castSucc))) ⊓ φ)

/-- Definitional equation unfolding `BoundedFormula.bdExLt`. -/
theorem bdExLt_def (t : L.Term (α ⊕ Fin n)) (φ : L.BoundedFormula α (n + 1)) :
    bdExLt t φ =
      (∃' (((Term.var (Sum.inr (Fin.last n))).lt (t.relabel (Sum.map id Fin.castSucc))) ⊓ φ)) := rfl
end BoundedQuantifiers
section RealizeBoundedQuantifiers
private lemma sumElim_snoc_comp_castSucc {α M : Type*} {n : ℕ}
    (v : α → M) (xs : Fin n → M) (x : M) :
    Sum.elim v (Fin.snoc xs x) ∘ Sum.map id Fin.castSucc = Sum.elim v xs :=
  funext fun | .inl _ => rfl | .inr i => @Fin.snoc_castSucc n (fun _ ↦ M) x xs i
variable {L : Language} [L.IsOrdered] {α : Type*} {n : ℕ}
/-- Realization of bounded universal quantification `bdAllLe t φ` in an ordered structure. -/
@[simp, grind =] theorem realize_bdAllLe {M : Type*} [L.Structure M] [LE M] [L.OrderedStructure M]
    {t : L.Term (α ⊕ Fin n)} {φ : L.BoundedFormula α (n + 1)} {v : α → M} {xs : Fin n → M} :
    (bdAllLe t φ).Realize v xs ↔
      ∀ x ≤ t.realize (Sum.elim v xs), φ.Realize v (Fin.snoc xs x) := by
  simp [bdAllLe, sumElim_snoc_comp_castSucc]

/-- Realization of bounded existential quantification `bdExLe t φ` in an ordered structure. -/
@[simp, grind =] theorem realize_bdExLe {M : Type*} [L.Structure M] [LE M] [L.OrderedStructure M]
    {t : L.Term (α ⊕ Fin n)} {φ : L.BoundedFormula α (n + 1)} {v : α → M} {xs : Fin n → M} :
    (bdExLe t φ).Realize v xs ↔
      ∃ x ≤ t.realize (Sum.elim v xs), φ.Realize v (Fin.snoc xs x) := by
  simp [bdExLe, sumElim_snoc_comp_castSucc]

/-- Realization of strict bounded universal quantification `bdAllLt t φ` in a preordered
ordered structure. -/
@[simp, grind =] theorem realize_bdAllLt
    {M : Type*} [L.Structure M] [Preorder M] [L.OrderedStructure M]
    {t : L.Term (α ⊕ Fin n)} {φ : L.BoundedFormula α (n + 1)} {v : α → M} {xs : Fin n → M} :
    (bdAllLt t φ).Realize v xs ↔
      ∀ x < t.realize (Sum.elim v xs), φ.Realize v (Fin.snoc xs x) := by
  simp [bdAllLt, sumElim_snoc_comp_castSucc]

/-- Realization of strict bounded existential quantification `bdExLt t φ` in a preordered
ordered structure. -/
@[simp, grind =] theorem realize_bdExLt
    {M : Type*} [L.Structure M] [Preorder M] [L.OrderedStructure M]
    {t : L.Term (α ⊕ Fin n)} {φ : L.BoundedFormula α (n + 1)} {v : α → M} {xs : Fin n → M} :
    (bdExLt t φ).Realize v xs ↔
      ∃ x < t.realize (Sum.elim v xs), φ.Realize v (Fin.snoc xs x) := by
  simp [bdExLt, sumElim_snoc_comp_castSucc]
end RealizeBoundedQuantifiers
section HierarchyDefs
variable {L : Language} [L.IsOrdered] {α : Type*}
/-- *Ordered $\Delta_0$-formulas*: built from `falsum` and atoms via `imp`, `bdAllLe`, `bdExLe`. -/
inductive IsOrderDelta0 : ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  /-- Falsum `⊥` is `IsOrderDelta0`. -/
  | falsum {n : ℕ} : IsOrderDelta0 (falsum : L.BoundedFormula α n)
  /-- Every atomic formula is `IsOrderDelta0`. -/
  | of_isAtomic {n : ℕ} {φ : L.BoundedFormula α n} : φ.IsAtomic → IsOrderDelta0 φ
  /-- `IsOrderDelta0` is closed under implication `imp`. -/
  | imp {n : ℕ} {φ₁ φ₂ : L.BoundedFormula α n} :
      IsOrderDelta0 φ₁ → IsOrderDelta0 φ₂ → IsOrderDelta0 (φ₁.imp φ₂)
  /-- `IsOrderDelta0` is closed under bounded universal quantification `bdAllLe`. -/
  | bdAllLe {n : ℕ} (t : L.Term (α ⊕ Fin n)) {φ : L.BoundedFormula α (n + 1)} :
      IsOrderDelta0 φ → IsOrderDelta0 (BoundedFormula.bdAllLe t φ)
  /-- `IsOrderDelta0` is closed under bounded existential quantification `bdExLe`. -/
  | bdExLe {n : ℕ} (t : L.Term (α ⊕ Fin n)) {φ : L.BoundedFormula α (n + 1)} :
      IsOrderDelta0 φ → IsOrderDelta0 (BoundedFormula.bdExLe t φ)

/-- *Ordered $\Sigma_1$-formulas*: closure of `IsOrderDelta0` under `⊓`, `⊔`, bounded, and `ex`. -/
inductive IsOrderSigma1 : ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  /-- Every `IsOrderDelta0` formula is `IsOrderSigma1`. -/
  | of_isOrderDelta0 {n : ℕ} {φ : L.BoundedFormula α n} : IsOrderDelta0 φ → IsOrderSigma1 φ
  /-- `IsOrderSigma1` is closed under conjunction `⊓`. -/
  | inf {n : ℕ} {φ₁ φ₂ : L.BoundedFormula α n} :
      IsOrderSigma1 φ₁ → IsOrderSigma1 φ₂ → IsOrderSigma1 (φ₁ ⊓ φ₂)
  /-- `IsOrderSigma1` is closed under disjunction `⊔`. -/
  | sup {n : ℕ} {φ₁ φ₂ : L.BoundedFormula α n} :
      IsOrderSigma1 φ₁ → IsOrderSigma1 φ₂ → IsOrderSigma1 (φ₁ ⊔ φ₂)
  /-- `IsOrderSigma1` is closed under bounded universal quantification `bdAllLe`. -/
  | bdAllLe {n : ℕ} (t : L.Term (α ⊕ Fin n)) {φ : L.BoundedFormula α (n + 1)} :
      IsOrderSigma1 φ → IsOrderSigma1 (BoundedFormula.bdAllLe t φ)
  /-- `IsOrderSigma1` is closed under bounded existential quantification `bdExLe`. -/
  | bdExLe {n : ℕ} (t : L.Term (α ⊕ Fin n)) {φ : L.BoundedFormula α (n + 1)} :
      IsOrderSigma1 φ → IsOrderSigma1 (BoundedFormula.bdExLe t φ)
  /-- `IsOrderSigma1` is closed under unbounded existential quantification `ex`. -/
  | ex {n : ℕ} {φ : L.BoundedFormula α (n + 1)} : IsOrderSigma1 φ → IsOrderSigma1 φ.ex

/-- *Ordered $\Pi_1$-formulas*: closure of `IsOrderDelta0` under `⊓`, `⊔`, bounded, and `all`. -/
inductive IsOrderPi1 : ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  /-- Every `IsOrderDelta0` formula is `IsOrderPi1`. -/
  | of_isOrderDelta0 {n : ℕ} {φ : L.BoundedFormula α n} : IsOrderDelta0 φ → IsOrderPi1 φ
  /-- `IsOrderPi1` is closed under conjunction `⊓`. -/
  | inf {n : ℕ} {φ₁ φ₂ : L.BoundedFormula α n} :
      IsOrderPi1 φ₁ → IsOrderPi1 φ₂ → IsOrderPi1 (φ₁ ⊓ φ₂)
  /-- `IsOrderPi1` is closed under disjunction `⊔`. -/
  | sup {n : ℕ} {φ₁ φ₂ : L.BoundedFormula α n} :
      IsOrderPi1 φ₁ → IsOrderPi1 φ₂ → IsOrderPi1 (φ₁ ⊔ φ₂)
  /-- `IsOrderPi1` is closed under bounded universal quantification `bdAllLe`. -/
  | bdAllLe {n : ℕ} (t : L.Term (α ⊕ Fin n)) {φ : L.BoundedFormula α (n + 1)} :
      IsOrderPi1 φ → IsOrderPi1 (BoundedFormula.bdAllLe t φ)
  /-- `IsOrderPi1` is closed under bounded existential quantification `bdExLe`. -/
  | bdExLe {n : ℕ} (t : L.Term (α ⊕ Fin n)) {φ : L.BoundedFormula α (n + 1)} :
      IsOrderPi1 φ → IsOrderPi1 (BoundedFormula.bdExLe t φ)
  /-- `IsOrderPi1` is closed under unbounded universal quantification `all`. -/
  | all {n : ℕ} {φ : L.BoundedFormula α (n + 1)} : IsOrderPi1 φ → IsOrderPi1 φ.all
end HierarchyDefs
section TermRelabelHelpers
variable {L : Language} {α β : Type*} {n : ℕ}
private lemma relabel_castSucc_relabelAux {m k : ℕ} (g : α → β ⊕ Fin m) (t : L.Term (α ⊕ Fin k)) :
    (t.relabel (Sum.map id Fin.castSucc)).relabel (relabelAux g (k + 1)) =
      (t.relabel (relabelAux g k)).relabel (Sum.map id Fin.castSucc) := by
  simp only [Term.relabel_relabel]; refine congrArg (fun f ↦ t.relabel f) (funext fun x ↦ ?_)
  rcases x with x | _
  · simp only [Function.comp_apply, Sum.map_inl, id_eq, relabelAux]
    cases g x <;> simp [Fin.ext_iff]
  · simp [relabelAux]

private lemma relabel_last_var {m k : ℕ} (g : α → β ⊕ Fin m) :
    ((Term.var (Sum.inr (Fin.last k)) : L.Term (α ⊕ Fin (k + 1))).relabel
      (relabelAux g (k + 1))) = Term.var (Sum.inr (Fin.last (m + k))) := by
  simp [relabelAux, finSumFinEquiv]

private lemma last_var_liftAt_of_le {n' m : ℕ} (hm : m ≤ n) (heq : n + 1 + n' ≤ n + n' + 1) :
    (((Term.var (Sum.inr (Fin.last n)) : L.Term (α ⊕ Fin (n + 1))).liftAt n' m).relabel
      (Sum.map id (Fin.castLE heq))) = Term.var (Sum.inr (Fin.last (n + n'))) := by
  simp only [Term.liftAt, Term.relabel, Sum.map_inr, Term.var.injEq, Sum.inr.injEq, Fin.ext_iff]
  split_ifs with hlt <;> [exact absurd hlt (by simp [hm]); simp]

private lemma castSucc_liftAt_of_le {n' : ℕ} (m : ℕ) (t : L.Term (α ⊕ Fin n))
    (heq : n + 1 + n' ≤ n + n' + 1) :
    ((t.relabel (Sum.map id Fin.castSucc)).liftAt n' m).relabel (Sum.map id (Fin.castLE heq)) =
      (t.liftAt n' m).relabel (Sum.map id Fin.castSucc) := by
  simp only [Term.liftAt, Term.relabel_relabel]; congr 1; ext (_ | j); · rfl
  simp only [Function.comp_apply, Sum.map_inr, Sum.inr.injEq, Fin.ext_iff, Fin.val_castSucc]
  split_ifs <;> simp

private lemma iSup_closed {P : L.BoundedFormula α n → Prop} [Finite β]
    (hbot : P ⊥) (hsup : ∀ {φ ψ}, P φ → P ψ → P (φ ⊔ ψ))
    {f : β → L.BoundedFormula α n} (hf : ∀ b, P (f b)) : P (BoundedFormula.iSup f) := by
  let _ := Fintype.ofFinite β
  suffices ∀ l : List β, P ((l.map f).foldr (· ⊔ ·) ⊥) from this _
  intro l; induction l with | nil => exact hbot | cons b _ ih => exact hsup (hf b) ih

private lemma iInf_closed {P : L.BoundedFormula α n → Prop} [Finite β]
    (htop : P ⊤) (hinf : ∀ {φ ψ}, P φ → P ψ → P (φ ⊓ ψ))
    {f : β → L.BoundedFormula α n} (hf : ∀ b, P (f b)) : P (BoundedFormula.iInf f) := by
  let _ := Fintype.ofFinite β
  suffices ∀ l : List β, P ((l.map f).foldr (· ⊓ ·) ⊤) from this _
  intro l; induction l with | nil => exact htop | cons b _ ih => exact hinf (hf b) ih
end TermRelabelHelpers
section SyntacticClosure
universe w
variable {L : Language} [L.IsOrdered] {α β : Type*} {n m k : ℕ}
/-- The falsity constant `⊥` is `IsOrderDelta0`. -/
@[simp] theorem isOrderDelta0_bot : (⊥ : L.BoundedFormula α n).IsOrderDelta0 := IsOrderDelta0.falsum

/-- Every atomic formula over an ordered language is `IsOrderDelta0`. -/
theorem IsAtomic.isOrderDelta0 {φ : L.BoundedFormula α n} (h : φ.IsAtomic) :
    φ.IsOrderDelta0 := IsOrderDelta0.of_isAtomic h

/-- Every quantifier-free formula over an ordered language is `IsOrderDelta0`. -/
theorem IsQF.isOrderDelta0 {φ : L.BoundedFormula α n} (h : φ.IsQF) : φ.IsOrderDelta0 :=
  IsQF.recOn h .falsum (fun ha ↦ ha.isOrderDelta0) fun _ _ ih₁ ih₂ ↦ ih₁.imp ih₂

/-- Every `IsOrderDelta0` formula is `IsOrderSigma1`. -/
theorem IsOrderDelta0.isOrderSigma1 {φ : L.BoundedFormula α n} (h : φ.IsOrderDelta0) :
    φ.IsOrderSigma1 := IsOrderSigma1.of_isOrderDelta0 h

/-- Every `IsOrderDelta0` formula is `IsOrderPi1`. -/
theorem IsOrderDelta0.isOrderPi1 {φ : L.BoundedFormula α n} (h : φ.IsOrderDelta0) :
    φ.IsOrderPi1 := IsOrderPi1.of_isOrderDelta0 h

/-- `IsOrderDelta0` is closed under negation. -/
theorem IsOrderDelta0.not {φ : L.BoundedFormula α n} (h : φ.IsOrderDelta0) :
    φ.not.IsOrderDelta0 := h.imp .falsum

/-- The truth constant `⊤` is `IsOrderDelta0`. -/
@[simp] theorem IsOrderDelta0.top : (⊤ : L.BoundedFormula α n).IsOrderDelta0 :=
  isOrderDelta0_bot.not

/-- `IsOrderDelta0` is closed under disjunction `⊔`. -/
theorem IsOrderDelta0.sup {φ ψ : L.BoundedFormula α n}
    (hφ : φ.IsOrderDelta0) (hψ : ψ.IsOrderDelta0) : (φ ⊔ ψ).IsOrderDelta0 := hφ.not.imp hψ

/-- `IsOrderDelta0` is closed under conjunction `⊓`. -/
theorem IsOrderDelta0.inf {φ ψ : L.BoundedFormula α n}
    (hφ : φ.IsOrderDelta0) (hψ : ψ.IsOrderDelta0) : (φ ⊓ ψ).IsOrderDelta0 := (hφ.imp hψ.not).not

/-- `IsOrderDelta0` is closed under bi-implication `BoundedFormula.iff`. -/
theorem IsOrderDelta0.iff {φ ψ : L.BoundedFormula α n}
    (hφ : φ.IsOrderDelta0) (hψ : ψ.IsOrderDelta0) :
    (φ.iff ψ).IsOrderDelta0 := (hφ.imp hψ).inf (hψ.imp hφ)

/-- The falsity constant `⊥` is `IsOrderSigma1`. -/
@[simp] theorem isOrderSigma1_bot : (⊥ : L.BoundedFormula α n).IsOrderSigma1 :=
  .of_isOrderDelta0 .falsum

/-- The truth constant `⊤` is `IsOrderSigma1`. -/
@[simp] theorem isOrderSigma1_top : (⊤ : L.BoundedFormula α n).IsOrderSigma1 :=
  IsOrderDelta0.top.isOrderSigma1

/-- The falsity constant `⊥` is `IsOrderPi1`. -/
@[simp] theorem isOrderPi1_bot : (⊥ : L.BoundedFormula α n).IsOrderPi1 :=
  .of_isOrderDelta0 .falsum

/-- The truth constant `⊤` is `IsOrderPi1`. -/
@[simp] theorem isOrderPi1_top : (⊤ : L.BoundedFormula α n).IsOrderPi1 :=
  IsOrderDelta0.top.isOrderPi1

/-- Finite disjunctions `BoundedFormula.iSup` preserve `IsOrderDelta0`. -/
theorem IsOrderDelta0.iSup [Finite β] {f : β → L.BoundedFormula α n}
    (hf : ∀ b, (f b).IsOrderDelta0) : (BoundedFormula.iSup f).IsOrderDelta0 :=
  iSup_closed isOrderDelta0_bot (fun h₁ h₂ ↦ h₁.sup h₂) hf

/-- Finite conjunctions `BoundedFormula.iInf` preserve `IsOrderDelta0`. -/
theorem IsOrderDelta0.iInf [Finite β] {f : β → L.BoundedFormula α n}
    (hf : ∀ b, (f b).IsOrderDelta0) : (BoundedFormula.iInf f).IsOrderDelta0 :=
  iInf_closed IsOrderDelta0.top (fun h₁ h₂ ↦ h₁.inf h₂) hf

/-- Finite disjunctions `BoundedFormula.iSup` preserve `IsOrderSigma1`. -/
theorem IsOrderSigma1.iSup [Finite β] {f : β → L.BoundedFormula α n}
    (hf : ∀ b, (f b).IsOrderSigma1) : (BoundedFormula.iSup f).IsOrderSigma1 :=
  iSup_closed isOrderSigma1_bot (fun h₁ h₂ ↦ h₁.sup h₂) hf

/-- Finite conjunctions `BoundedFormula.iInf` preserve `IsOrderSigma1`. -/
theorem IsOrderSigma1.iInf [Finite β] {f : β → L.BoundedFormula α n}
    (hf : ∀ b, (f b).IsOrderSigma1) : (BoundedFormula.iInf f).IsOrderSigma1 :=
  iInf_closed isOrderSigma1_top (fun h₁ h₂ ↦ h₁.inf h₂) hf

/-- Finite disjunctions `BoundedFormula.iSup` preserve `IsOrderPi1`. -/
theorem IsOrderPi1.iSup [Finite β] {f : β → L.BoundedFormula α n}
    (hf : ∀ b, (f b).IsOrderPi1) : (BoundedFormula.iSup f).IsOrderPi1 :=
  iSup_closed isOrderPi1_bot (fun h₁ h₂ ↦ h₁.sup h₂) hf

/-- Finite conjunctions `BoundedFormula.iInf` preserve `IsOrderPi1`. -/
theorem IsOrderPi1.iInf [Finite β] {f : β → L.BoundedFormula α n}
    (hf : ∀ b, (f b).IsOrderPi1) : (BoundedFormula.iInf f).IsOrderPi1 :=
  iInf_closed isOrderPi1_top (fun h₁ h₂ ↦ h₁.inf h₂) hf

private lemma mapTermRel_id_term_le {g : ℕ → ℕ}
    (ft : ∀ n, L.Term (α ⊕ Fin n) → L.Term (β ⊕ Fin (g n)))
    (h : ∀ n, L.BoundedFormula β (g (n + 1)) → L.BoundedFormula β (g n + 1))
    (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (t₁.le t₂).mapTermRel ft (fun _ ↦ id) h = (ft n t₁).le (ft n t₂) := by
  simp only [Term.le, Relations.boundedFormula₂, Relations.boundedFormula, mapTermRel, id_eq]
  exact congrArg (BoundedFormula.rel leSymb) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))

private lemma castLE_term_le (h : m ≤ n) (t₁ t₂ : L.Term (α ⊕ Fin m)) :
    (t₁.le t₂).castLE h =
      (t₁.relabel (Sum.map id (Fin.castLE h))).le (t₂.relabel (Sum.map id (Fin.castLE h))) := by
  simp only [Term.le, Relations.boundedFormula₂, Relations.boundedFormula, castLE]
  exact congrArg (BoundedFormula.rel leSymb) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))

private lemma relabel_term_le (g : α → β ⊕ Fin m) (t₁ t₂ : L.Term (α ⊕ Fin k)) :
    (t₁.le t₂).relabel g = (t₁.relabel (relabelAux g k)).le (t₂.relabel (relabelAux g k)) :=
  mapTermRel_id_term_le _ _ t₁ t₂

private lemma relabel_bdAllLe (g : α → β ⊕ Fin m) (t : L.Term (α ⊕ Fin k))
    (φ : L.BoundedFormula α (k + 1)) :
    (bdAllLe t φ).relabel g = bdAllLe (t.relabel (relabelAux g k)) (φ.relabel g) := by
  simp only [bdAllLe, relabel_all, relabel_imp, relabel_term_le, relabel_castSucc_relabelAux,
    relabel_last_var]

private lemma relabel_bdExLe (g : α → β ⊕ Fin m) (t : L.Term (α ⊕ Fin k))
    (φ : L.BoundedFormula α (k + 1)) :
    (bdExLe t φ).relabel g = bdExLe (t.relabel (relabelAux g k)) (φ.relabel g) := by
  simp only [bdExLe, relabel_ex, Min.min, relabel_not, relabel_imp, relabel_term_le,
    relabel_castSucc_relabelAux, relabel_last_var]

/-- `IsOrderDelta0` is closed under `BoundedFormula.relabel`. -/
theorem IsOrderDelta0.relabel {φ : L.BoundedFormula α k} (hφ : φ.IsOrderDelta0)
    (g : α → β ⊕ Fin m) : (φ.relabel g).IsOrderDelta0 :=
  IsOrderDelta0.recOn hφ .falsum (fun ha ↦ (ha.relabel g).isOrderDelta0) (fun _ _ h₁ h₂ ↦ h₁.imp h₂)
    (fun t _ _ ih ↦ (relabel_bdAllLe g t _).symm ▸ IsOrderDelta0.bdAllLe _ ih)
    fun t _ _ ih ↦ (relabel_bdExLe g t _).symm ▸ IsOrderDelta0.bdExLe _ ih

/-- `IsOrderSigma1` is closed under `BoundedFormula.relabel`. -/
theorem IsOrderSigma1.relabel {φ : L.BoundedFormula α k} (hφ : φ.IsOrderSigma1)
    (g : α → β ⊕ Fin m) : (φ.relabel g).IsOrderSigma1 :=
  IsOrderSigma1.recOn hφ (fun h ↦ (h.relabel g).isOrderSigma1) (fun _ _ h₁ h₂ ↦ h₁.inf h₂)
    (fun _ _ h₁ h₂ ↦ h₁.sup h₂)
    (fun t _ _ ih ↦ (relabel_bdAllLe g t _).symm ▸ IsOrderSigma1.bdAllLe _ ih)
    (fun t _ _ ih ↦ (relabel_bdExLe g t _).symm ▸ IsOrderSigma1.bdExLe _ ih)
    fun _ ih ↦ (relabel_ex g _).symm ▸ ih.ex

/-- `IsOrderPi1` is closed under `BoundedFormula.relabel`. -/
theorem IsOrderPi1.relabel {φ : L.BoundedFormula α k} (hφ : φ.IsOrderPi1)
    (g : α → β ⊕ Fin m) : (φ.relabel g).IsOrderPi1 :=
  IsOrderPi1.recOn hφ (fun h ↦ (h.relabel g).isOrderPi1) (fun _ _ h₁ h₂ ↦ h₁.inf h₂)
    (fun _ _ h₁ h₂ ↦ h₁.sup h₂)
    (fun t _ _ ih ↦ (relabel_bdAllLe g t _).symm ▸ IsOrderPi1.bdAllLe _ ih)
    (fun t _ _ ih ↦ (relabel_bdExLe g t _).symm ▸ IsOrderPi1.bdExLe _ ih)
    fun _ ih ↦ (relabel_all g _).symm ▸ ih.all

/-- `IsOrderDelta0` is preserved under `BoundedFormula.castLE` along equal bound arities. -/
theorem IsOrderDelta0.castLE_of_eq {φ : L.BoundedFormula α m} (hφ : φ.IsOrderDelta0)
    (h : m = n) (h' : m ≤ n) : (φ.castLE h').IsOrderDelta0 := by subst h; simpa using hφ

/-- `IsOrderSigma1` is preserved under `BoundedFormula.castLE` along equal bound arities. -/
theorem IsOrderSigma1.castLE_of_eq {φ : L.BoundedFormula α m} (hφ : φ.IsOrderSigma1)
    (h : m = n) (h' : m ≤ n) : (φ.castLE h').IsOrderSigma1 := by subst h; simpa using hφ

/-- `IsOrderPi1` is preserved under `BoundedFormula.castLE` along equal bound arities. -/
theorem IsOrderPi1.castLE_of_eq {φ : L.BoundedFormula α m} (hφ : φ.IsOrderPi1)
    (h : m = n) (h' : m ≤ n) : (φ.castLE h').IsOrderPi1 := by subst h; simpa using hφ

/-- Free-parameter relabeling `f : α → β` preserves `IsOrderDelta0`. -/
theorem IsOrderDelta0.relabelFree {φ : L.BoundedFormula α n} (hφ : φ.IsOrderDelta0) (f : α → β) :
    ((φ.relabel (Sum.inl ∘ f)).castLE (Nat.zero_add n).le).IsOrderDelta0 :=
  (hφ.relabel (Sum.inl ∘ f)).castLE_of_eq (Nat.zero_add n) (Nat.zero_add n).le

/-- Free-parameter relabeling `f : α → β` preserves `IsOrderSigma1`. -/
theorem IsOrderSigma1.relabelFree {φ : L.BoundedFormula α n} (hφ : φ.IsOrderSigma1) (f : α → β) :
    ((φ.relabel (Sum.inl ∘ f)).castLE (Nat.zero_add n).le).IsOrderSigma1 :=
  (hφ.relabel (Sum.inl ∘ f)).castLE_of_eq (Nat.zero_add n) (Nat.zero_add n).le

/-- Free-parameter relabeling `f : α → β` preserves `IsOrderPi1`. -/
theorem IsOrderPi1.relabelFree {φ : L.BoundedFormula α n} (hφ : φ.IsOrderPi1) (f : α → β) :
    ((φ.relabel (Sum.inl ∘ f)).castLE (Nat.zero_add n).le).IsOrderPi1 :=
  (hφ.relabel (Sum.inl ∘ f)).castLE_of_eq (Nat.zero_add n) (Nat.zero_add n).le

private lemma liftAt_bound_atom {n' : ℕ} (hm : m ≤ n) (t : L.Term (α ⊕ Fin n)) :
    (((Term.var (Sum.inr (Fin.last n))).le
        (t.relabel (Sum.map id Fin.castSucc))).liftAt n' m).castLE
      (by omega : n + 1 + n' ≤ n + n' + 1) =
    (Term.var (Sum.inr (Fin.last (n + n')))).le
      ((t.liftAt n' m).relabel (Sum.map id Fin.castSucc)) := by
  rw [show ∀ u₁ u₂ : L.Term (α ⊕ Fin (n + 1)), (u₁.le u₂).liftAt n' m =
      (u₁.liftAt n' m).le (u₂.liftAt n' m) from fun u₁ u₂ ↦ mapTermRel_id_term_le _ _ u₁ u₂,
    castLE_term_le, last_var_liftAt_of_le hm, castSucc_liftAt_of_le m]

private lemma liftAt_bdAllLe_of_le {n' : ℕ} (hm : m ≤ n) (t : L.Term (α ⊕ Fin n))
    (φ : L.BoundedFormula α (n + 1)) : (bdAllLe t φ).liftAt n' m =
      bdAllLe (t.liftAt n' m) ((φ.liftAt n' m).castLE (by omega : n + 1 + n' ≤ n + n' + 1)) := by
  change ((((Term.var (Sum.inr (Fin.last n))).le
      (t.relabel (Sum.map id Fin.castSucc))).liftAt n' m).castLE _ ⟹
    (φ.liftAt n' m).castLE _).all = _
  rw [liftAt_bound_atom hm]; rfl

private lemma liftAt_bdExLe_of_le {n' : ℕ} (hm : m ≤ n) (t : L.Term (α ⊕ Fin n))
    (φ : L.BoundedFormula α (n + 1)) : (bdExLe t φ).liftAt n' m =
      bdExLe (t.liftAt n' m) ((φ.liftAt n' m).castLE (by omega : n + 1 + n' ≤ n + n' + 1)) := by
  change ((((Term.var (Sum.inr (Fin.last n))).le
      (t.relabel (Sum.map id Fin.castSucc))).liftAt n' m).castLE _ ⊓
    (φ.liftAt n' m).castLE _).ex = _
  rw [liftAt_bound_atom hm]; rfl

/-- `IsOrderDelta0` is preserved under `BoundedFormula.liftAt` when lifting at `m ≤ n`. -/
theorem IsOrderDelta0.liftAt_of_le {φ : L.BoundedFormula α n} (hφ : φ.IsOrderDelta0) :
    ∀ {n' m : ℕ}, m ≤ n → (φ.liftAt n' m).IsOrderDelta0 := by
  induction hφ with
  | falsum => exact fun _ ↦ .falsum
  | of_isAtomic ha => exact fun _ ↦ ha.liftAt.isOrderDelta0
  | imp _ _ ih₁ ih₂ => exact fun hm ↦ (ih₁ hm).imp (ih₂ hm)
  | @bdAllLe k t _ _ ih =>
    exact fun hm ↦ (liftAt_bdAllLe_of_le hm t _) ▸
      IsOrderDelta0.bdAllLe _ ((ih (hm.trans k.le_succ)).castLE_of_eq (by omega) _)
  | @bdExLe k t _ _ ih =>
    exact fun hm ↦ (liftAt_bdExLe_of_le hm t _) ▸
      IsOrderDelta0.bdExLe _ ((ih (hm.trans k.le_succ)).castLE_of_eq (by omega) _)

/-- `IsOrderSigma1` is preserved under `BoundedFormula.liftAt` when lifting at `m ≤ n`. -/
theorem IsOrderSigma1.liftAt_of_le {φ : L.BoundedFormula α n} (hφ : φ.IsOrderSigma1) :
    ∀ {n' m : ℕ}, m ≤ n → (φ.liftAt n' m).IsOrderSigma1 := by
  induction hφ with
  | of_isOrderDelta0 h => exact fun hm ↦ (h.liftAt_of_le hm).isOrderSigma1
  | inf _ _ ih₁ ih₂ => exact fun hm ↦ (ih₁ hm).inf (ih₂ hm)
  | sup _ _ ih₁ ih₂ => exact fun hm ↦ (ih₁ hm).sup (ih₂ hm)
  | @bdAllLe k t _ _ ih =>
    exact fun hm ↦ (liftAt_bdAllLe_of_le hm t _) ▸
      IsOrderSigma1.bdAllLe _ ((ih (hm.trans k.le_succ)).castLE_of_eq (by omega) _)
  | @bdExLe k t _ _ ih =>
    exact fun hm ↦ (liftAt_bdExLe_of_le hm t _) ▸
      IsOrderSigma1.bdExLe _ ((ih (hm.trans k.le_succ)).castLE_of_eq (by omega) _)
  | @ex k _ _ ih => intro n' _ hm; exact ((ih (hm.trans k.le_succ)).castLE_of_eq (by omega) _).ex

/-- `IsOrderPi1` is preserved under `BoundedFormula.liftAt` when lifting at `m ≤ n`. -/
theorem IsOrderPi1.liftAt_of_le {φ : L.BoundedFormula α n} (hφ : φ.IsOrderPi1) :
    ∀ {n' m : ℕ}, m ≤ n → (φ.liftAt n' m).IsOrderPi1 := by
  induction hφ with
  | of_isOrderDelta0 h => exact fun hm ↦ (h.liftAt_of_le hm).isOrderPi1
  | inf _ _ ih₁ ih₂ => exact fun hm ↦ (ih₁ hm).inf (ih₂ hm)
  | sup _ _ ih₁ ih₂ => exact fun hm ↦ (ih₁ hm).sup (ih₂ hm)
  | @bdAllLe k t _ _ ih =>
    exact fun hm ↦ (liftAt_bdAllLe_of_le hm t _) ▸
      IsOrderPi1.bdAllLe _ ((ih (hm.trans k.le_succ)).castLE_of_eq (by omega) _)
  | @bdExLe k t _ _ ih =>
    exact fun hm ↦ (liftAt_bdExLe_of_le hm t _) ▸
      IsOrderPi1.bdExLe _ ((ih (hm.trans k.le_succ)).castLE_of_eq (by omega) _)
  | @all k _ _ ih => intro n' _ hm; exact ((ih (hm.trans k.le_succ)).castLE_of_eq (by omega) _).all

private lemma bdExLe_realize_iff_not_bdAllLe (t : L.Term (α ⊕ Fin k))
    {φ ψ : L.BoundedFormula α (k + 1)}
    (h : ∀ (M : Type w) [L.Structure M] [LE M] [L.OrderedStructure M]
      (v : α → M) (xs : Fin (k + 1) → M), ψ.Realize v xs ↔ ¬ φ.Realize v xs)
    (M : Type w) [L.Structure M] [LE M] [L.OrderedStructure M] (v : α → M) (xs : Fin k → M) :
    (bdExLe t ψ).Realize v xs ↔ ¬ (bdAllLe t φ).Realize v xs := by
  rw [realize_bdExLe, realize_bdAllLe, not_forall]
  exact exists_congr fun x ↦ ⟨fun ⟨hx, hψx⟩ hc ↦ (h M v _).mp hψx (hc hx),
    fun hc ↦ ⟨by_contra fun hx ↦ hc (hx.elim ·), (h M v _).mpr fun hφx ↦ hc fun _ ↦ hφx⟩⟩

private lemma bdAllLe_realize_iff_not_bdExLe (t : L.Term (α ⊕ Fin k))
    {φ ψ : L.BoundedFormula α (k + 1)}
    (h : ∀ (M : Type w) [L.Structure M] [LE M] [L.OrderedStructure M]
      (v : α → M) (xs : Fin (k + 1) → M), ψ.Realize v xs ↔ ¬ φ.Realize v xs)
    (M : Type w) [L.Structure M] [LE M] [L.OrderedStructure M] (v : α → M) (xs : Fin k → M) :
    (bdAllLe t ψ).Realize v xs ↔ ¬ (bdExLe t φ).Realize v xs := by
  rw [realize_bdAllLe, realize_bdExLe]
  exact ⟨fun hall ⟨x, hx, hφx⟩ ↦ (h M v _).mp (hall x hx) hφx,
    fun hne x hx ↦ (h M v _).mpr fun hφx ↦ hne ⟨x, hx, hφx⟩⟩

/-- Every `IsOrderSigma1` formula admits an `IsOrderPi1` semantic negation across all models. -/
theorem IsOrderSigma1.exists_isOrderPi1_not {φ : L.BoundedFormula α n} (hφ : φ.IsOrderSigma1) :
    ∃ ψ : L.BoundedFormula α n, ψ.IsOrderPi1 ∧
      ∀ (M : Type w) [L.Structure M] [LE M] [L.OrderedStructure M]
        (v : α → M) (xs : Fin n → M), ψ.Realize v xs ↔ ¬ φ.Realize v xs := by
  induction hφ with
  | @of_isOrderDelta0 _ θ h0 => exact ⟨θ.not, h0.not.isOrderPi1, fun _ _ _ _ _ _ ↦ Iff.rfl⟩
  | inf _ _ ih₁ ih₂ =>
    exact let ⟨ψ₁, hψ₁, h₁⟩ := ih₁; let ⟨ψ₂, hψ₂, h₂⟩ := ih₂
      ⟨ψ₁ ⊔ ψ₂, hψ₁.sup hψ₂, fun M _ _ _ v xs ↦ by
        rw [realize_sup, realize_inf, h₁ M v xs, h₂ M v xs, not_and_or]⟩
  | sup _ _ ih₁ ih₂ =>
    exact let ⟨ψ₁, hψ₁, h₁⟩ := ih₁; let ⟨ψ₂, hψ₂, h₂⟩ := ih₂
      ⟨ψ₁ ⊓ ψ₂, hψ₁.inf hψ₂, fun M _ _ _ v xs ↦ by simp [h₁ M v xs, h₂ M v xs]⟩
  | bdAllLe t _ ih =>
    exact let ⟨ψ, hψ, h⟩ := ih; ⟨_, .bdExLe t hψ, bdExLe_realize_iff_not_bdAllLe t h⟩
  | bdExLe t _ ih =>
    exact let ⟨ψ, hψ, h⟩ := ih; ⟨_, .bdAllLe t hψ, bdAllLe_realize_iff_not_bdExLe t h⟩
  | ex _ ih => exact let ⟨ψ, hψ, h⟩ := ih; ⟨ψ.all, hψ.all, fun M _ _ _ v _ ↦ by simp [h M v]⟩

/-- Every `IsOrderPi1` formula admits an `IsOrderSigma1` semantic negation across all models. -/
theorem IsOrderPi1.exists_isOrderSigma1_not {φ : L.BoundedFormula α n} (hφ : φ.IsOrderPi1) :
    ∃ ψ : L.BoundedFormula α n, ψ.IsOrderSigma1 ∧
      ∀ (M : Type w) [L.Structure M] [LE M] [L.OrderedStructure M]
        (v : α → M) (xs : Fin n → M), ψ.Realize v xs ↔ ¬ φ.Realize v xs := by
  induction hφ with
  | @of_isOrderDelta0 _ θ h0 => exact ⟨θ.not, h0.not.isOrderSigma1, fun _ _ _ _ _ _ ↦ Iff.rfl⟩
  | inf _ _ ih₁ ih₂ =>
    exact let ⟨ψ₁, hψ₁, h₁⟩ := ih₁; let ⟨ψ₂, hψ₂, h₂⟩ := ih₂
      ⟨ψ₁ ⊔ ψ₂, hψ₁.sup hψ₂, fun M _ _ _ v xs ↦ by
        rw [realize_sup, realize_inf, h₁ M v xs, h₂ M v xs, not_and_or]⟩
  | sup _ _ ih₁ ih₂ =>
    exact let ⟨ψ₁, hψ₁, h₁⟩ := ih₁; let ⟨ψ₂, hψ₂, h₂⟩ := ih₂
      ⟨ψ₁ ⊓ ψ₂, hψ₁.inf hψ₂, fun M _ _ _ v xs ↦ by simp [h₁ M v xs, h₂ M v xs]⟩
  | bdAllLe t _ ih =>
    exact let ⟨ψ, hψ, h⟩ := ih; ⟨_, .bdExLe t hψ, bdExLe_realize_iff_not_bdAllLe t h⟩
  | bdExLe t _ ih =>
    exact let ⟨ψ, hψ, h⟩ := ih; ⟨_, .bdAllLe t hψ, bdAllLe_realize_iff_not_bdExLe t h⟩
  | all _ ih => exact let ⟨ψ, hψ, h⟩ := ih; ⟨ψ.ex, hψ.ex, fun M _ _ _ v _ ↦ by simp [h M v]⟩
end SyntacticClosure
end BoundedFormula
/-! ### 5. End-extension persistence ($\Delta_0$, $\Sigma_1$, and $\Pi_1$) -/
namespace Embedding.IsEndExtension
section Persistence
variable {L : Language} [L.IsOrdered] {M N : Type*} [L.Structure M] [L.Structure N]
  [LE M] [LE N] [L.OrderedStructure M] [L.OrderedStructure N]
/-- Every `IsOrderDelta0` bounded formula is absolute along an end extension `f : M ↪[L] N`. -/
theorem realize_isOrderDelta0_iff {f : M ↪[L] N} (hf : f.IsEndExtension)
    {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n} (hφ : φ.IsOrderDelta0)
    {v : α → M} {xs : Fin n → M} : φ.Realize (f ∘ v) (f ∘ xs) ↔ φ.Realize v xs := by
  induction hφ with
  | falsum => rfl
  | of_isAtomic ha => exact ha.isQF.realize_embedding f
  | imp _ _ ih₁ ih₂ => simp only [BoundedFormula.realize_imp, ih₁, ih₂]
  | bdAllLe t _ ih =>
    simp only [BoundedFormula.realize_bdAllLe, ← Sum.comp_elim, HomClass.realize_term]
    refine ⟨fun h a ha ↦ ?_, fun h y hy ↦ ?_⟩
    · have hN := h (f a) ((map_le_iff_of_orderedStructure f).mpr ha)
      rw [← Fin.comp_snoc] at hN; exact ih.mp hN
    · obtain ⟨a, rfl⟩ := hf hy
      rw [← Fin.comp_snoc]; exact ih.mpr (h a ((map_le_iff_of_orderedStructure f).mp hy))
  | bdExLe t _ ih =>
    simp only [BoundedFormula.realize_bdExLe, ← Sum.comp_elim, HomClass.realize_term]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, hN⟩; obtain ⟨a, rfl⟩ := hf hy
      rw [← Fin.comp_snoc] at hN; exact ⟨a, (map_le_iff_of_orderedStructure f).mp hy, ih.mp hN⟩
    · rintro ⟨a, ha, hM⟩; refine ⟨f a, (map_le_iff_of_orderedStructure f).mpr ha, ?_⟩
      rw [← Fin.comp_snoc]; exact ih.mpr hM

/-- Formula-level $\Delta_0$-absoluteness along an end extension `f : M ↪[L] N`. -/
theorem realize_formula_of_isOrderDelta0_iff {f : M ↪[L] N} (hf : f.IsEndExtension)
    {α : Type*} {φ : L.Formula α} (hφ : φ.IsOrderDelta0) {v : α → M} :
    φ.Realize (f ∘ v) ↔ φ.Realize v := by
  simpa [Formula.Realize, Subsingleton.elim (f ∘ (default : Fin 0 → M)) default] using
    hf.realize_isOrderDelta0_iff hφ (v := v) (xs := default)

/-- Sentence-level $\Delta_0$-absoluteness along an end extension `f : M ↪[L] N`. -/
theorem realize_sentence_of_isOrderDelta0_iff {f : M ↪[L] N} (hf : f.IsEndExtension)
    {σ : L.Sentence} (hσ : σ.IsOrderDelta0) : N ⊨ σ ↔ M ⊨ σ := by
  simpa [Sentence.Realize, Subsingleton.elim (f ∘ (default : Empty → M)) default] using
    hf.realize_formula_of_isOrderDelta0_iff hσ (v := default)

/-- Every `IsOrderSigma1` bounded formula persists upward along an end extension `f : M ↪[L] N`. -/
theorem realize_of_isOrderSigma1 {f : M ↪[L] N} (hf : f.IsEndExtension)
    {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n} (hφ : φ.IsOrderSigma1)
    {v : α → M} {xs : Fin n → M} : φ.Realize v xs → φ.Realize (f ∘ v) (f ∘ xs) := by
  induction hφ with
  | of_isOrderDelta0 h0 => exact (hf.realize_isOrderDelta0_iff h0).mpr
  | inf _ _ ih₁ ih₂ => simp only [BoundedFormula.realize_inf]; exact fun ⟨h₁, h₂⟩ ↦ ⟨ih₁ h₁, ih₂ h₂⟩
  | sup _ _ ih₁ ih₂ => simp only [BoundedFormula.realize_sup]; exact Or.imp ih₁ ih₂
  | bdAllLe t _ ih =>
    simp only [BoundedFormula.realize_bdAllLe, ← Sum.comp_elim, HomClass.realize_term]
    intro h y hy; obtain ⟨a, rfl⟩ := hf hy
    rw [← Fin.comp_snoc]; exact ih (h a ((map_le_iff_of_orderedStructure f).mp hy))
  | bdExLe t _ ih =>
    simp only [BoundedFormula.realize_bdExLe, ← Sum.comp_elim, HomClass.realize_term]
    rintro ⟨a, ha, hM⟩; refine ⟨f a, (map_le_iff_of_orderedStructure f).mpr ha, ?_⟩
    rw [← Fin.comp_snoc]; exact ih hM
  | ex _ ih =>
    simp only [BoundedFormula.realize_ex]
    rintro ⟨a, hM⟩; refine ⟨f a, ?_⟩; rw [← Fin.comp_snoc]; exact ih hM

/-- Formula-level $\Sigma_1$-upward persistence along an end extension `f : M ↪[L] N`. -/
theorem realize_formula_of_isOrderSigma1 {f : M ↪[L] N} (hf : f.IsEndExtension)
    {α : Type*} {φ : L.Formula α} (hφ : φ.IsOrderSigma1) {v : α → M} :
    φ.Realize v → φ.Realize (f ∘ v) := by
  simpa [Formula.Realize, Subsingleton.elim (f ∘ (default : Fin 0 → M)) default] using
    hf.realize_of_isOrderSigma1 hφ (v := v) (xs := default)

/-- Sentence-level $\Sigma_1$-upward persistence along an end extension `f : M ↪[L] N`. -/
theorem realize_sentence_of_isOrderSigma1 {f : M ↪[L] N} (hf : f.IsEndExtension)
    {σ : L.Sentence} (hσ : σ.IsOrderSigma1) : M ⊨ σ → N ⊨ σ := by
  simpa [Sentence.Realize, Subsingleton.elim (f ∘ (default : Empty → M)) default] using
    hf.realize_formula_of_isOrderSigma1 hσ (v := default)

/-- Every `IsOrderPi1` bounded formula reflects downward along an end extension `f : M ↪[L] N`. -/
theorem realize_of_isOrderPi1 {f : M ↪[L] N} (hf : f.IsEndExtension)
    {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n} (hφ : φ.IsOrderPi1)
    {v : α → M} {xs : Fin n → M} : φ.Realize (f ∘ v) (f ∘ xs) → φ.Realize v xs := by
  induction hφ with
  | of_isOrderDelta0 h0 => exact (hf.realize_isOrderDelta0_iff h0).mp
  | inf _ _ ih₁ ih₂ => simp only [BoundedFormula.realize_inf]; exact fun ⟨h₁, h₂⟩ ↦ ⟨ih₁ h₁, ih₂ h₂⟩
  | sup _ _ ih₁ ih₂ => simp only [BoundedFormula.realize_sup]; exact Or.imp ih₁ ih₂
  | bdAllLe t _ ih =>
    simp only [BoundedFormula.realize_bdAllLe, ← Sum.comp_elim, HomClass.realize_term]
    intro h a ha; have hN := h (f a) ((map_le_iff_of_orderedStructure f).mpr ha)
    rw [← Fin.comp_snoc] at hN; exact ih hN
  | bdExLe t _ ih =>
    simp only [BoundedFormula.realize_bdExLe, ← Sum.comp_elim, HomClass.realize_term]
    rintro ⟨y, hy, hN⟩; obtain ⟨a, rfl⟩ := hf hy
    rw [← Fin.comp_snoc] at hN; exact ⟨a, (map_le_iff_of_orderedStructure f).mp hy, ih hN⟩
  | all _ ih =>
    simp only [BoundedFormula.realize_all]
    intro h a; have hN := h (f a); rw [← Fin.comp_snoc] at hN; exact ih hN

/-- Formula-level $\Pi_1$-downward persistence along an end extension `f : M ↪[L] N`. -/
theorem realize_formula_of_isOrderPi1 {f : M ↪[L] N} (hf : f.IsEndExtension)
    {α : Type*} {φ : L.Formula α} (hφ : φ.IsOrderPi1) {v : α → M} :
    φ.Realize (f ∘ v) → φ.Realize v := by
  simpa [Formula.Realize, Subsingleton.elim (f ∘ (default : Fin 0 → M)) default] using
    hf.realize_of_isOrderPi1 hφ (v := v) (xs := default)

/-- Sentence-level $\Pi_1$-downward persistence along an end extension `f : M ↪[L] N`. -/
theorem realize_sentence_of_isOrderPi1 {f : M ↪[L] N} (hf : f.IsEndExtension)
    {σ : L.Sentence} (hσ : σ.IsOrderPi1) : N ⊨ σ → M ⊨ σ := by
  simpa [Sentence.Realize, Subsingleton.elim (f ∘ (default : Empty → M)) default] using
    hf.realize_formula_of_isOrderPi1 hσ (v := default)
end Persistence
end Embedding.IsEndExtension
/-! ### 6. Separating nontrivial witnesses over `Language.order` -/
section Witnesses
/-- `inl : ℕ ↪[Language.order] (ℕ ⊕ₗ ℕ)` is a proper end extension whose range is a proper cut. -/
theorem exists_nontrivial_isProperEndExtension_and_isProperCut :
    let _ : Language.order.Structure ℕ := orderStructure ℕ
    let _ : Language.order.Structure (ℕ ⊕ₗ ℕ) := orderStructure (ℕ ⊕ₗ ℕ)
    Nontrivial ℕ ∧ Nontrivial (ℕ ⊕ₗ ℕ) ∧ ∃ f : ℕ ↪[Language.order] (ℕ ⊕ₗ ℕ),
      f.IsProperEndExtension ∧ ¬ f.IsCofinal ∧ f.toHom.range.IsProperCut := by
  let _ : Language.order.Structure ℕ := orderStructure ℕ
  let _ : Language.order.Structure (ℕ ⊕ₗ ℕ) := orderStructure (ℕ ⊕ₗ ℕ)
  have hntLex : Nontrivial (ℕ ⊕ₗ ℕ) :=
    ⟨toLex (Sum.inl 0), toLex (Sum.inr 0), fun h ↦ Sum.inl_ne_inr (ofLex.injective h)⟩
  let f : ℕ ↪[Language.order] (ℕ ⊕ₗ ℕ) := StrongHomClass.toEmbedding
    (⟨⟨fun n ↦ toLex (Sum.inl n), fun _ _ h ↦ Sum.inl.inj (ofLex.injective h)⟩,
      Sum.Lex.inl_le_inl_iff⟩ : ℕ ↪o (ℕ ⊕ₗ ℕ))
  have hend : f.IsEndExtension := fun _ b hb ↦ by
    rcases b with _ | _; · exact ⟨_, rfl⟩
    · exact absurd hb Sum.Lex.not_inr_le_inl
  have hnot_surj : ¬ Function.Surjective f := fun hsurj ↦ by
    obtain ⟨n, hn⟩ := hsurj (toLex (Sum.inr 0)); exact Sum.inl_ne_inr (ofLex.injective hn)
  have hprop : f.IsProperEndExtension := ⟨hend, hnot_surj⟩
  exact ⟨inferInstance, hntLex, f, hprop, hprop.not_isCofinal,
    Embedding.isEndExtension_iff_isInitialSegment_range.mp hend,
    ⟨f 0, f.toHom.mem_range_self 0⟩, fun huniv ↦ hnot_surj (Set.range_eq_univ.mp huniv)⟩

/-- The full carrier `⊤` of `(ℕ ⊕ₗ ℕ, ≤)` is an initial segment that is not a proper cut. -/
theorem exists_nontrivial_isInitialSegment_not_isProperCut :
    let _ : Language.order.Structure (ℕ ⊕ₗ ℕ) := orderStructure (ℕ ⊕ₗ ℕ)
    Nontrivial (ℕ ⊕ₗ ℕ) ∧
      ∃ S : Language.order.Substructure (ℕ ⊕ₗ ℕ), S.IsInitialSegment ∧ ¬ S.IsProperCut := by
  let _ : Language.order.Structure (ℕ ⊕ₗ ℕ) := orderStructure (ℕ ⊕ₗ ℕ)
  exact ⟨⟨toLex (Sum.inl 0), toLex (Sum.inr 0), fun h ↦ Sum.inl_ne_inr (ofLex.injective h)⟩,
    ⊤, Substructure.IsInitialSegment.top, Substructure.not_isProperCut_top⟩

/-- The upper ray `{toLex (Sum.inr n) | n : ℕ}` in `(ℕ ⊕ₗ ℕ, ≤)` is not an initial segment. -/
theorem exists_nontrivial_not_isInitialSegment :
    let _ : Language.order.Structure (ℕ ⊕ₗ ℕ) := orderStructure (ℕ ⊕ₗ ℕ)
    Nontrivial (ℕ ⊕ₗ ℕ) ∧ ∃ S : Language.order.Substructure (ℕ ⊕ₗ ℕ),
      (S : Set (ℕ ⊕ₗ ℕ)).Nonempty ∧ ¬ S.IsInitialSegment := by
  let _ : Language.order.Structure (ℕ ⊕ₗ ℕ) := orderStructure (ℕ ⊕ₗ ℕ)
  let S : Language.order.Substructure (ℕ ⊕ₗ ℕ) :=
    { carrier := Set.range (fun n : ℕ ↦ toLex (Sum.inr n)), fun_mem := fun {_} fn ↦ isEmptyElim fn }
  refine ⟨⟨toLex (Sum.inl 0), toLex (Sum.inr 0), fun h ↦ Sum.inl_ne_inr (ofLex.injective h)⟩,
    S, ⟨toLex (Sum.inr 0), 0, rfl⟩, fun hinit ↦ ?_⟩
  obtain ⟨n, hn⟩ := Substructure.isInitialSegment_iff.mp hinit ⟨0, rfl⟩ (Sum.Lex.inl_le_inr 0 0)
  exact Sum.inr_ne_inl (ofLex.injective hn)

/-- Standard inclusion `(ℤ, ≤) ↪ (ℚ, ≤)` is cofinal and not an end extension. -/
theorem exists_nontrivial_isCofinal_not_isEndExtension :
    let _ : Language.order.Structure ℤ := orderStructure ℤ
    let _ : Language.order.Structure ℚ := orderStructure ℚ
    Nontrivial ℤ ∧ Nontrivial ℚ ∧
      ∃ f : ℤ ↪[Language.order] ℚ, f.IsCofinal ∧ ¬ f.IsEndExtension := by
  let _ : Language.order.Structure ℤ := orderStructure ℤ
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  let f : ℤ ↪[Language.order] ℚ :=
    StrongHomClass.toEmbedding (⟨⟨Int.cast, Int.cast_injective⟩, Int.cast_le⟩ : ℤ ↪o ℚ)
  refine ⟨inferInstance, inferInstance, f, fun q ↦ ⟨⌈q⌉, Int.le_ceil q⟩, fun hend ↦ ?_⟩
  obtain ⟨z, hz⟩ := hend (show (1 / 2 : ℚ) ≤ f 1 by change (1 / 2 : ℚ) ≤ (1 : ℚ); norm_num)
  have h2 : (z * 2 : ℤ) = 1 := by
    exact_mod_cast (show (z : ℚ) * 2 = 1 by change (z : ℚ) = _ at hz; linarith)
  omega

/-- Inclusion `{0, 1} ↪ (ℤ, ≤)` is neither an end extension nor cofinal. -/
theorem exists_nontrivial_not_isEndExtension_not_isCofinal :
    let _ : Language.order.Structure ℤ := orderStructure ℤ
    ∃ S : Language.order.Substructure ℤ,
      Nontrivial S ∧ ¬ S.subtype.IsEndExtension ∧ ¬ S.subtype.IsCofinal := by
  let _ : Language.order.Structure ℤ := orderStructure ℤ
  let S : Language.order.Substructure ℤ :=
    { carrier := ({0, 1} : Set ℤ), fun_mem := fun {_} fn ↦ isEmptyElim fn }
  refine ⟨S, ⟨⟨0, Or.inl rfl⟩, ⟨1, Or.inr rfl⟩, fun h ↦ by injection h with h01; omega⟩,
    fun hend ↦ ?_, fun hcof ↦ ?_⟩
  · obtain ⟨⟨z, hz⟩, heq⟩ := hend (show (-1 : ℤ) ≤ S.subtype ⟨0, Or.inl rfl⟩ by
      change (-1 : ℤ) ≤ 0; omega)
    change z = -1 at heq; rcases hz with rfl | rfl <;> omega
  · obtain ⟨⟨z, hz⟩, h2⟩ := hcof 2
    change (2 : ℤ) ≤ z at h2; rcases hz with rfl | rfl <;> omega

/-- Doubling `n ↦ 2 * n` on `(ℕ, ≤)` is cofinal, not end, and fails `IsOrderDelta0`-absoluteness. -/
theorem exists_nontrivial_isCofinal_not_isEndExtension_not_delta0_absolute :
    let _ : Language.order.Structure ℕ := orderStructure ℕ
    Nontrivial ℕ ∧
      ∃ (f : ℕ ↪[Language.order] ℕ) (φ : Language.order.Formula (Fin 2)) (v : Fin 2 → ℕ),
        f.IsCofinal ∧ ¬ f.IsEndExtension ∧ φ.IsOrderDelta0 ∧
          ¬ φ.Realize v ∧ φ.Realize (f ∘ v) := by
  let _ : Language.order.Structure ℕ := orderStructure ℕ
  let f : ℕ ↪[Language.order] ℕ := StrongHomClass.toEmbedding
    ({ toFun := fun n ↦ 2 * n, inj' := fun a b (h : 2 * a = 2 * b) ↦ by omega
       map_rel_iff' := @fun a b ↦ (show 2 * a ≤ 2 * b ↔ a ≤ b by omega) } : ℕ ↪o ℕ)
  have hf_apply : ∀ n : ℕ, f n = 2 * n := fun _ ↦ rfl
  have hcof : f.IsCofinal := fun m ↦ ⟨m, by rw [hf_apply]; omega⟩
  have hnot_end : ¬ f.IsEndExtension := fun hend ↦ by
    obtain ⟨k, hk⟩ := hend (show (1 : ℕ) ≤ f 1 by rw [hf_apply]; omega); rw [hf_apply] at hk; omega
  let φ : Language.order.Formula (Fin 2) := BoundedFormula.bdExLe (Term.var (Sum.inl 1))
    (((Term.var (Sum.inr 0)).le (Term.var (Sum.inl 0))).not ⊓
      ((Term.var (Sum.inl 1)).le (Term.var (Sum.inr 0))).not)
  have hφ : φ.IsOrderDelta0 :=
    BoundedFormula.IsOrderDelta0.bdExLe _ <|
      ((BoundedFormula.IsAtomic.rel leSymb _).isOrderDelta0.not).inf
        ((BoundedFormula.IsAtomic.rel leSymb _).isOrderDelta0.not)
  let v : Fin 2 → ℕ := ![0, 1]
  have hy : ∀ (w : Fin 2 → ℕ) (u : Fin 0 → ℕ) (k : ℕ),
      (Term.var (Sum.inr 0) : Language.order.Term _).realize (Sum.elim w (Fin.snoc u k)) = k :=
    fun _ u k ↦ @Fin.snoc_last 0 (fun _ ↦ ℕ) k u
  have h01 : v 0 = 0 ∧ v 1 = 1 := ⟨rfl, rfl⟩
  have hnot_v : ¬ φ.Realize v := by
    rw [Formula.Realize, BoundedFormula.realize_bdExLe]; rintro ⟨k, hk1, hk⟩
    rw [Term.realize_var, Sum.elim_inl, h01.2] at hk1
    rw [BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_not,
      Term.realize_le, Term.realize_le, hy] at hk
    simp only [Term.realize_var, Sum.elim_inl, h01.1, h01.2] at hk; omega
  have hv_f : φ.Realize (f ∘ v) := by
    rw [Formula.Realize, BoundedFormula.realize_bdExLe]; refine ⟨1, ?_, ?_⟩
    · rw [Term.realize_var, Sum.elim_inl, Function.comp_apply, h01.2, hf_apply]; omega
    · rw [BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_not,
        Term.realize_le, Term.realize_le, hy]
      simp only [Term.realize_var, Sum.elim_inl, Function.comp_apply, h01.1, h01.2, hf_apply]; omega
  exact ⟨inferInstance, f, φ, v, hcof, hnot_end, hφ, hnot_v, hv_f⟩
end Witnesses
end FirstOrder.Language
