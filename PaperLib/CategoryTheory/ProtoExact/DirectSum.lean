module

public import PaperLib.CategoryTheory.ProtoExact.ExactFunctors
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Order.Hom.Basic

import Mathlib.Basic.Finite.Prod

/-!
# Exact Direct Sums and Combinatorial Proto-Exact Categories

This module develops exact direct sums and combinatorial proto-exact categories on top of
`PaperLib.CategoryTheory.ProtoExact.Basic`. An exact direct sum on a proto-exact category
`(C, P)` is a symmetric monoidal structure whose unit is a zero object, whose tensor bifunctor is
exact with respect to the product proto-exact structure, whose canonical injections and projections
are jointly epimorphic and jointly monomorphic, and whose split admissible extensions decompose as
tensor products. A proto-exact category with an exact direct sum is combinatorial when every
admissible subobject of `S ⊗ T` and every admissible quotient of `S ⊗ T` decomposes as a tensor
product of admissible subobjects or quotients of `S` and `T`.

## Main declarations

* `CategoryTheory.ProtoExact.ExactDirectSum`: an exact direct sum structure on a pointed symmetric
  monoidal proto-exact category `(C, P)`, with canonical injections `inl`, `inr`, canonical
  projections `fst`, `snd`, exactness and naturality lemmas, admissible split extensions
  `admissibleExtensionInlSnd` and `admissibleExtensionInrFst`, additivity in the
  Grothendieck group `grothendieckGroup_of_tensor`, splitting isomorphisms
  `isoTensorOfSection` and `isoTensorOfRetraction`, pullback characterizations
  `isPullback_inl_of_decomp` and `isPullback_inr_of_decomp`, quotient compatibility
  `quotientTensorIso`, and complement isomorphisms `tensorComplementIso` and
  `quotientTensorComplementIso`.
* `CategoryTheory.ProtoExact.IsCombinatorial`: a combinatorial proto-exact structure extending
  `ExactDirectSum P`, together with the admissible subobject product order isomorphism
  `admissibleSubobjectProdOrderIso`, compatibility with `AdmissibleSubobject.admLe`, and the
  cofinitariness equivalence `isAdmissiblyCofinitary_tensor_iff`.

## References

* Tobias Dyckerhoff and Mikhail Kapranov, *Higher Segal Spaces*, Lecture Notes in Mathematics
  **2244**, Springer, 2019.
* Matt Szczęsny, *Representations of quivers over $\mathbb{F}_1$ and Hall algebras*, Bull.
  London Math. Soc. **44** (2012), 237–254.
-/

@[expose] public section

namespace CategoryTheory

open CategoryTheory.Limits ZeroObject MonoidalCategory BraidedCategory

universe v u

namespace ProtoExact

noncomputable section

/-! ### Exact direct sums -/

/-- An exact direct sum on a pointed symmetric monoidal proto-exact category `(C, P)` consists of
a zero monoidal unit, an exact tensor product bifunctor `C × C ⥤ C`, joint epimorphy of the
canonical injections, joint monomorphy of the canonical projections, and tensor-product splittings
for admissible extensions admitting sections or retractions. -/
structure ExactDirectSum {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
    [MonoidalCategory C] [SymmetricCategory C] (P : ProtoExactStructure C) where
  /-- The monoidal unit `𝟙_ C` is a zero object. -/
  isZero_unit : IsZero (𝟙_ C)
  /-- The tensor product bifunctor is exact with respect to `P.prod P`. -/
  exactTensor : ExactFunctor (P.prod P) P
  /-- The underlying functor of `exactTensor` is `MonoidalCategory.tensor C`. -/
  exactTensor_toFunctor : exactTensor.toFunctor = MonoidalCategory.tensor C
  /-- The canonical injections `A ⟶ A ⊗ B` and `B ⟶ A ⊗ B` are jointly epimorphic. -/
  hom_ext_of_inl_inr : ∀ {A B E : C} {f g : A ⊗ B ⟶ E},
    ((ρ_ A).inv ≫ (𝟙 A ⊗ₘ (0 : 𝟙_ C ⟶ B))) ≫ f =
      ((ρ_ A).inv ≫ (𝟙 A ⊗ₘ (0 : 𝟙_ C ⟶ B))) ≫ g →
    ((λ_ B).inv ≫ ((0 : 𝟙_ C ⟶ A) ⊗ₘ 𝟙 B)) ≫ f =
      ((λ_ B).inv ≫ ((0 : 𝟙_ C ⟶ A) ⊗ₘ 𝟙 B)) ≫ g → f = g
  /-- The canonical projections `A ⊗ B ⟶ A` and `A ⊗ B ⟶ B` are jointly monomorphic. -/
  hom_ext_of_fst_snd : ∀ {E A B : C} {f g : E ⟶ A ⊗ B},
    f ≫ ((𝟙 A ⊗ₘ (0 : B ⟶ 𝟙_ C)) ≫ (ρ_ A).hom) =
      g ≫ ((𝟙 A ⊗ₘ (0 : B ⟶ 𝟙_ C)) ≫ (ρ_ A).hom) →
    f ≫ (((0 : A ⟶ 𝟙_ C) ⊗ₘ 𝟙 B) ≫ (λ_ B).hom) =
      g ≫ (((0 : A ⟶ 𝟙_ C) ⊗ₘ 𝟙 B) ≫ (λ_ B).hom) → f = g
  /-- Every admissible extension admitting a section splits as a tensor product. -/
  exists_iso_of_section : ∀ {A B C' : C} (ext : AdmissibleExtension P A B C') (s : C' ⟶ B),
    s ≫ ext.epi = 𝟙 C' → ∃ φ : A ⊗ C' ≅ B,
      ((ρ_ A).inv ≫ (𝟙 A ⊗ₘ (0 : 𝟙_ C ⟶ C'))) ≫ φ.hom = ext.hom ∧
      ((λ_ C').inv ≫ ((0 : 𝟙_ C ⟶ A) ⊗ₘ 𝟙 C')) ≫ φ.hom = s
  /-- Every admissible extension admitting a retraction splits as a tensor product. -/
  exists_iso_of_retraction : ∀ {A B C' : C} (ext : AdmissibleExtension P A B C') (r : B ⟶ A),
    ext.hom ≫ r = 𝟙 A → ∃ ψ : B ≅ A ⊗ C',
      ψ.hom ≫ ((𝟙 A ⊗ₘ (0 : C' ⟶ 𝟙_ C)) ≫ (ρ_ A).hom) = r ∧
      ψ.hom ≫ (((0 : A ⟶ 𝟙_ C) ⊗ₘ 𝟙 C') ≫ (λ_ C').hom) = ext.epi

namespace ExactDirectSum

section

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  [MonoidalCategory C] [SymmetricCategory C] {P : ProtoExactStructure C}

/-- Two exact direct sum structures on the same proto-exact category are equal. -/
@[ext] theorem ext {D₁ D₂ : ExactDirectSum P} : D₁ = D₂ := by
  rcases D₁ with ⟨_, F₁, hF₁, _, _, _, _⟩; rcases D₂ with ⟨_, F₂, hF₂, _, _, _, _⟩
  obtain rfl : F₁ = F₂ := ExactFunctor.ext (hF₁.trans hF₂.symm); rfl

/-- The exact functor whose underlying functor is definitionally `MonoidalCategory.tensor C`. -/
def tensorExact (D : ExactDirectSum P) : ExactFunctor (P.prod P) P :=
  D.exactTensor.ofNatIso (eqToIso D.exactTensor_toFunctor)

/-- The underlying functor of `tensorExact` is definitionally `MonoidalCategory.tensor C`. -/
@[simp] theorem tensorExact_toFunctor (D : ExactDirectSum P) :
    D.tensorExact.toFunctor = MonoidalCategory.tensor C := rfl

/-- The tensor product of two admissible monomorphisms is an admissible monomorphism. -/
theorem admissibleMonos_tensorHom (D : ExactDirectSum P) {X₁ Y₁ X₂ Y₂ : C}
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} (hf₁ : P.admissibleMonos f₁) (hf₂ : P.admissibleMonos f₂) :
    P.admissibleMonos (f₁ ⊗ₘ f₂) :=
  D.tensorExact.map_admissibleMono (X := (X₁, X₂)) (Y := (Y₁, Y₂)) (f := (f₁, f₂)) ⟨hf₁, hf₂⟩

/-- The tensor product of two admissible epimorphisms is an admissible epimorphism. -/
theorem admissibleEpis_tensorHom (D : ExactDirectSum P) {X₁ Y₁ X₂ Y₂ : C}
    {p₁ : X₁ ⟶ Y₁} {p₂ : X₂ ⟶ Y₂} (hp₁ : P.admissibleEpis p₁) (hp₂ : P.admissibleEpis p₂) :
    P.admissibleEpis (p₁ ⊗ₘ p₂) :=
  D.tensorExact.map_admissibleEpi (X := (X₁, X₂)) (Y := (Y₁, Y₂)) (f := (p₁, p₂)) ⟨hp₁, hp₂⟩

/-- The tensor product of two admissible pullback squares is a pullback square. -/
theorem isPullback_tensorHom (D : ExactDirectSum P) {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : C}
    {i₁ : A₁ ⟶ B₁} {p₁ : A₁ ⟶ C₁} {q₁ : B₁ ⟶ D₁} {j₁ : C₁ ⟶ D₁}
    {i₂ : A₂ ⟶ B₂} {p₂ : A₂ ⟶ C₂} {q₂ : B₂ ⟶ D₂} {j₂ : C₂ ⟶ D₂}
    (hi₁ : P.admissibleMonos i₁) (hj₁ : P.admissibleMonos j₁)
    (hp₁ : P.admissibleEpis p₁) (hq₁ : P.admissibleEpis q₁)
    (hi₂ : P.admissibleMonos i₂) (hj₂ : P.admissibleMonos j₂)
    (hp₂ : P.admissibleEpis p₂) (hq₂ : P.admissibleEpis q₂)
    (hpb₁ : IsPullback i₁ p₁ q₁ j₁) (hpb₂ : IsPullback i₂ p₂ q₂ j₂) :
    IsPullback (i₁ ⊗ₘ i₂) (p₁ ⊗ₘ p₂) (q₁ ⊗ₘ q₂) (j₁ ⊗ₘ j₂) :=
  D.tensorExact.map_isPullback (A := (A₁, A₂)) (B := (B₁, B₂)) (C' := (C₁, C₂)) (D' := (D₁, D₂))
    (i₁ := (i₁, i₂)) (p₁ := (p₁, p₂)) (p₂ := (q₁, q₂)) (i₂ := (j₁, j₂))
    ⟨hi₁, hi₂⟩ ⟨hj₁, hj₂⟩ ⟨hp₁, hp₂⟩ ⟨hq₁, hq₂⟩ (IsPullback.prod hpb₁ hpb₂)

/-- The tensor product of two admissible pushout squares is a pushout square. -/
theorem isPushout_tensorHom (D : ExactDirectSum P) {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : C}
    {i₁ : A₁ ⟶ B₁} {p₁ : A₁ ⟶ C₁} {q₁ : B₁ ⟶ D₁} {j₁ : C₁ ⟶ D₁}
    {i₂ : A₂ ⟶ B₂} {p₂ : A₂ ⟶ C₂} {q₂ : B₂ ⟶ D₂} {j₂ : C₂ ⟶ D₂}
    (hi₁ : P.admissibleMonos i₁) (hj₁ : P.admissibleMonos j₁)
    (hp₁ : P.admissibleEpis p₁) (hq₁ : P.admissibleEpis q₁)
    (hi₂ : P.admissibleMonos i₂) (hj₂ : P.admissibleMonos j₂)
    (hp₂ : P.admissibleEpis p₂) (hq₂ : P.admissibleEpis q₂)
    (hpo₁ : IsPushout i₁ p₁ q₁ j₁) (hpo₂ : IsPushout i₂ p₂ q₂ j₂) :
    IsPushout (i₁ ⊗ₘ i₂) (p₁ ⊗ₘ p₂) (q₁ ⊗ₘ q₂) (j₁ ⊗ₘ j₂) :=
  D.tensorExact.map_isPushout (A := (A₁, A₂)) (B := (B₁, B₂)) (C' := (C₁, C₂)) (D' := (D₁, D₂))
    (i₁ := (i₁, i₂)) (p₁ := (p₁, p₂)) (p₂ := (q₁, q₂)) (i₂ := (j₁, j₂))
    ⟨hi₁, hi₂⟩ ⟨hj₁, hj₂⟩ ⟨hp₁, hp₂⟩ ⟨hq₁, hq₂⟩ (IsPushout.prod hpo₁ hpo₂)

/-- The tensor product of two admissible extensions is an admissible extension. -/
def mapAdmissibleExtension (D : ExactDirectSum P) {A₁ B₁ C₁ A₂ B₂ C₂ : C}
    (ext₁ : AdmissibleExtension P A₁ B₁ C₁) (ext₂ : AdmissibleExtension P A₂ B₂ C₂) :
    AdmissibleExtension P (A₁ ⊗ A₂) (B₁ ⊗ B₂) (C₁ ⊗ C₂) :=
  D.tensorExact.mapAdmissibleExtension (ext₁.prod ext₂)

/-- The `hom` morphism of `mapAdmissibleExtension` is `ext₁.hom ⊗ₘ ext₂.hom`. -/
@[simp] theorem mapAdmissibleExtension_hom (D : ExactDirectSum P) {A₁ B₁ C₁ A₂ B₂ C₂ : C}
    (ext₁ : AdmissibleExtension P A₁ B₁ C₁) (ext₂ : AdmissibleExtension P A₂ B₂ C₂) :
    (D.mapAdmissibleExtension ext₁ ext₂).hom = ext₁.hom ⊗ₘ ext₂.hom := rfl

/-- The `epi` morphism of `mapAdmissibleExtension` is `ext₁.epi ⊗ₘ ext₂.epi`. -/
@[simp] theorem mapAdmissibleExtension_epi (D : ExactDirectSum P) {A₁ B₁ C₁ A₂ B₂ C₂ : C}
    (ext₁ : AdmissibleExtension P A₁ B₁ C₁) (ext₂ : AdmissibleExtension P A₂ B₂ C₂) :
    (D.mapAdmissibleExtension ext₁ ext₂).epi = ext₁.epi ⊗ₘ ext₂.epi := rfl

/-- The tensor product of two zero morphisms is zero. -/
theorem zero_tensorHom_zero (D : ExactDirectSum P) (X₁ Y₁ X₂ Y₂ : C) :
    (0 : X₁ ⟶ Y₁) ⊗ₘ (0 : X₂ ⟶ Y₂) = 0 :=
  D.tensorExact.toFunctor.map_zero (X₁, X₂) (Y₁, Y₂)

/-! #### Canonical injections and projections -/

/-- Canonical left injection `A ⟶ A ⊗ B`. -/
def inl (_ : ExactDirectSum P) (A B : C) : A ⟶ A ⊗ B := (ρ_ A).inv ≫ (𝟙 A ⊗ₘ (0 : 𝟙_ C ⟶ B))

/-- Canonical right injection `B ⟶ A ⊗ B`. -/
def inr (_ : ExactDirectSum P) (A B : C) : B ⟶ A ⊗ B := (λ_ B).inv ≫ ((0 : 𝟙_ C ⟶ A) ⊗ₘ 𝟙 B)

/-- Canonical first projection `A ⊗ B ⟶ A`. -/
def fst (_ : ExactDirectSum P) (A B : C) : A ⊗ B ⟶ A := (𝟙 A ⊗ₘ (0 : B ⟶ 𝟙_ C)) ≫ (ρ_ A).hom

/-- Canonical second projection `A ⊗ B ⟶ B`. -/
def snd (_ : ExactDirectSum P) (A B : C) : A ⊗ B ⟶ B := ((0 : A ⟶ 𝟙_ C) ⊗ₘ 𝟙 B) ≫ (λ_ B).hom

/-- Unfolding lemma for `ExactDirectSum.inl`. -/
theorem inl_def (D : ExactDirectSum P) (A B : C) :
    D.inl A B = (ρ_ A).inv ≫ (𝟙 A ⊗ₘ (0 : 𝟙_ C ⟶ B)) := rfl

/-- Unfolding lemma for `ExactDirectSum.inr`. -/
theorem inr_def (D : ExactDirectSum P) (A B : C) :
    D.inr A B = (λ_ B).inv ≫ ((0 : 𝟙_ C ⟶ A) ⊗ₘ 𝟙 B) := rfl

/-- Unfolding lemma for `ExactDirectSum.fst`. -/
theorem fst_def (D : ExactDirectSum P) (A B : C) :
    D.fst A B = (𝟙 A ⊗ₘ (0 : B ⟶ 𝟙_ C)) ≫ (ρ_ A).hom := rfl

/-- Unfolding lemma for `ExactDirectSum.snd`. -/
theorem snd_def (D : ExactDirectSum P) (A B : C) :
    D.snd A B = ((0 : A ⟶ 𝟙_ C) ⊗ₘ 𝟙 B) ≫ (λ_ B).hom := rfl

/-- The canonical left injection `inl A B` is an admissible monomorphism. -/
theorem admissibleMonos_inl (D : ExactDirectSum P) (A B : C) : P.admissibleMonos (D.inl A B) :=
  P.comp_mono.comp_mem _ _ (P.iso_mono _ (MorphismProperty.isomorphisms.infer_property _))
    (D.admissibleMonos_tensorHom (P.id_mem_admissibleMonos A) (P.zero_to_mem D.isZero_unit))

/-- The canonical right injection `inr A B` is an admissible monomorphism. -/
theorem admissibleMonos_inr (D : ExactDirectSum P) (A B : C) : P.admissibleMonos (D.inr A B) :=
  P.comp_mono.comp_mem _ _ (P.iso_mono _ (MorphismProperty.isomorphisms.infer_property _))
    (D.admissibleMonos_tensorHom (P.zero_to_mem D.isZero_unit) (P.id_mem_admissibleMonos B))

/-- The canonical first projection `fst A B` is an admissible epimorphism. -/
theorem admissibleEpis_fst (D : ExactDirectSum P) (A B : C) : P.admissibleEpis (D.fst A B) :=
  P.comp_epi.comp_mem _ _
    (D.admissibleEpis_tensorHom (P.id_mem_admissibleEpis A) (P.to_zero_mem D.isZero_unit))
    (P.iso_epi _ (MorphismProperty.isomorphisms.infer_property _))

/-- The canonical second projection `snd A B` is an admissible epimorphism. -/
theorem admissibleEpis_snd (D : ExactDirectSum P) (A B : C) : P.admissibleEpis (D.snd A B) :=
  P.comp_epi.comp_mem _ _
    (D.admissibleEpis_tensorHom (P.to_zero_mem D.isZero_unit) (P.id_mem_admissibleEpis B))
    (P.iso_epi _ (MorphismProperty.isomorphisms.infer_property _))

/-- Composing `inl A B` with `fst A B` gives `𝟙 A`. -/
@[reassoc (attr := simp)] theorem inl_fst (D : ExactDirectSum P) (A B : C) :
    D.inl A B ≫ D.fst A B = 𝟙 A := by
  rw [inl_def, fst_def, Category.assoc, ← Category.assoc (𝟙 A ⊗ₘ _), tensorHom_comp_tensorHom,
    Category.id_comp, zero_comp, D.isZero_unit.eq_of_src (0 : 𝟙_ C ⟶ 𝟙_ C) (𝟙 (𝟙_ C)),
    id_tensorHom_id, Category.id_comp, Iso.inv_hom_id]

/-- Composing `inr A B` with `snd A B` gives `𝟙 B`. -/
@[reassoc (attr := simp)] theorem inr_snd (D : ExactDirectSum P) (A B : C) :
    D.inr A B ≫ D.snd A B = 𝟙 B := by
  rw [inr_def, snd_def, Category.assoc, ← Category.assoc ((0 : 𝟙_ C ⟶ A) ⊗ₘ 𝟙 B),
    tensorHom_comp_tensorHom, Category.id_comp, zero_comp,
    D.isZero_unit.eq_of_src (0 : 𝟙_ C ⟶ 𝟙_ C) (𝟙 (𝟙_ C)), id_tensorHom_id, Category.id_comp,
    Iso.inv_hom_id]

/-- Composing `inl A B` with `snd A B` gives `0`. -/
@[reassoc (attr := simp)] theorem inl_snd (D : ExactDirectSum P) (A B : C) :
    D.inl A B ≫ D.snd A B = 0 := by
  rw [inl_def, snd_def, Category.assoc, ← Category.assoc (𝟙 A ⊗ₘ _), tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id, D.zero_tensorHom_zero, zero_comp, comp_zero]

/-- Composing `inr A B` with `fst A B` gives `0`. -/
@[reassoc (attr := simp)] theorem inr_fst (D : ExactDirectSum P) (A B : C) :
    D.inr A B ≫ D.fst A B = 0 := by
  rw [inr_def, fst_def, Category.assoc, ← Category.assoc ((0 : 𝟙_ C ⟶ A) ⊗ₘ 𝟙 B),
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, D.zero_tensorHom_zero,
    zero_comp, comp_zero]

/-- Naturality of the canonical left injection `inl`. -/
@[reassoc] theorem inl_naturality (D : ExactDirectSum P) {A₁ A₂ B₁ B₂ : C}
    (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) : D.inl A₁ B₁ ≫ (f ⊗ₘ g) = f ≫ D.inl A₂ B₂ := by
  rw [inl_def, inl_def, Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, zero_comp,
    show f ⊗ₘ (0 : 𝟙_ C ⟶ B₂) = (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (𝟙 A₂ ⊗ₘ (0 : 𝟙_ C ⟶ B₂)) by
      rw [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp],
    ← Category.assoc, tensorHom_id, rightUnitor_inv_naturality_assoc, Category.assoc]

/-- Naturality of the canonical right injection `inr`. -/
@[reassoc] theorem inr_naturality (D : ExactDirectSum P) {A₁ A₂ B₁ B₂ : C}
    (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) : D.inr A₁ B₁ ≫ (f ⊗ₘ g) = g ≫ D.inr A₂ B₂ := by
  rw [inr_def, inr_def, Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, zero_comp,
    show (0 : 𝟙_ C ⟶ A₂) ⊗ₘ g = (𝟙 (𝟙_ C) ⊗ₘ g) ≫ ((0 : 𝟙_ C ⟶ A₂) ⊗ₘ 𝟙 B₂) by
      rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id],
    ← Category.assoc, id_tensorHom, leftUnitor_inv_naturality_assoc, Category.assoc]

/-- Naturality of the canonical first projection `fst`. -/
@[reassoc] theorem fst_naturality (D : ExactDirectSum P) {A₁ A₂ B₁ B₂ : C}
    (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) : (f ⊗ₘ g) ≫ D.fst A₂ B₂ = D.fst A₁ B₁ ≫ f := by
  rw [fst_def, fst_def, ← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, comp_zero,
    show f ⊗ₘ (0 : B₁ ⟶ 𝟙_ C) = (𝟙 A₁ ⊗ₘ (0 : B₁ ⟶ 𝟙_ C)) ≫ (f ⊗ₘ 𝟙 (𝟙_ C)) by
      rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id],
    Category.assoc, tensorHom_id, rightUnitor_naturality, Category.assoc]

/-- Naturality of the canonical second projection `snd`. -/
@[reassoc] theorem snd_naturality (D : ExactDirectSum P) {A₁ A₂ B₁ B₂ : C}
    (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) : (f ⊗ₘ g) ≫ D.snd A₂ B₂ = D.snd A₁ B₁ ≫ g := by
  rw [snd_def, snd_def, ← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, comp_zero,
    show (0 : A₁ ⟶ 𝟙_ C) ⊗ₘ g = ((0 : A₁ ⟶ 𝟙_ C) ⊗ₘ 𝟙 B₁) ≫ (𝟙 (𝟙_ C) ⊗ₘ g) by
      rw [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp],
    Category.assoc, id_tensorHom, leftUnitor_naturality, Category.assoc]

/-- Compatibility of `inl` with the symmetric braiding. -/
@[reassoc (attr := simp)] theorem inl_braiding_hom (D : ExactDirectSum P) (A B : C) :
    D.inl A B ≫ (β_ A B).hom = D.inr B A := by
  rw [inl_def, inr_def, Category.assoc, braiding_naturality, braiding_tensorUnit_right,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- Compatibility of `inr` with the symmetric braiding. -/
@[reassoc (attr := simp)] theorem inr_braiding_hom (D : ExactDirectSum P) (A B : C) :
    D.inr A B ≫ (β_ A B).hom = D.inl B A := by
  rw [inr_def, inl_def, Category.assoc, braiding_naturality, braiding_tensorUnit_left,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- Compatibility of `fst` with the symmetric braiding. -/
@[reassoc (attr := simp)] theorem braiding_hom_fst (D : ExactDirectSum P) (A B : C) :
    (β_ A B).hom ≫ D.fst B A = D.snd A B := by
  rw [fst_def, snd_def, ← braiding_naturality_assoc, braiding_tensorUnit_left,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Compatibility of `snd` with the symmetric braiding. -/
@[reassoc (attr := simp)] theorem braiding_hom_snd (D : ExactDirectSum P) (A B : C) :
    (β_ A B).hom ≫ D.snd B A = D.fst A B := by
  rw [snd_def, fst_def, ← braiding_naturality_assoc, braiding_tensorUnit_right,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Two morphisms out of `A ⊗ B` are equal if they agree after precomposition with `inl A B`
and `inr A B`. -/
theorem hom_ext_inl_inr (D : ExactDirectSum P) {A B E : C} {f g : A ⊗ B ⟶ E}
    (h₁ : D.inl A B ≫ f = D.inl A B ≫ g) (h₂ : D.inr A B ≫ f = D.inr A B ≫ g) : f = g :=
  D.hom_ext_of_inl_inr h₁ h₂

/-- Two morphisms into `A ⊗ B` are equal if they agree after postcomposition with `fst A B`
and `snd A B`. -/
theorem hom_ext_fst_snd (D : ExactDirectSum P) {E A B : C} {f g : E ⟶ A ⊗ B}
    (h₁ : f ≫ D.fst A B = g ≫ D.fst A B) (h₂ : f ≫ D.snd A B = g ≫ D.snd A B) : f = g :=
  D.hom_ext_of_fst_snd h₁ h₂

/-! #### Admissible extensions, Grothendieck group, and splitting -/

/-- For any objects `A, B : C`, the sequence `A ↪ A ⊗ B ↠ B` formed by `inl A B` and `snd A B`
is an admissible extension. -/
def admissibleExtensionInlSnd (D : ExactDirectSum P) (A B : C) :
    AdmissibleExtension P A (A ⊗ B) B where
  hom := D.inl A B; epi := D.snd A B
  admMono := D.admissibleMonos_inl A B; admEpi := D.admissibleEpis_snd A B
  isPullback := by
    refine IsPullback.of_isLimit' ⟨by simp⟩
      (PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ D.fst A B) ?_
        (fun s => (isZero_zero C).eq_of_tgt _ _)
        (fun s m hm _ => by rw [← Category.comp_id m, ← D.inl_fst A B, ← Category.assoc, hm]))
    intro s; have hs : s.fst ≫ D.snd A B = 0 := by simpa using s.condition
    apply D.hom_ext_fst_snd <;> simp [hs]

/-- The `hom` morphism of `admissibleExtensionInlSnd` is `D.inl A B`. -/
@[simp] theorem admissibleExtensionInlSnd_hom (D : ExactDirectSum P) (A B : C) :
    (D.admissibleExtensionInlSnd A B).hom = D.inl A B := rfl

/-- The `epi` morphism of `admissibleExtensionInlSnd` is `D.snd A B`. -/
@[simp] theorem admissibleExtensionInlSnd_epi (D : ExactDirectSum P) (A B : C) :
    (D.admissibleExtensionInlSnd A B).epi = D.snd A B := rfl

/-- For any objects `A, B : C`, the sequence `B ↪ A ⊗ B ↠ A` formed by `inr A B` and `fst A B`
is an admissible extension. -/
def admissibleExtensionInrFst (D : ExactDirectSum P) (A B : C) :
    AdmissibleExtension P B (A ⊗ B) A where
  hom := D.inr A B; epi := D.fst A B
  admMono := D.admissibleMonos_inr A B; admEpi := D.admissibleEpis_fst A B
  isPullback := by
    refine IsPullback.of_isLimit' ⟨by simp⟩
      (PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ D.snd A B) ?_
        (fun s => (isZero_zero C).eq_of_tgt _ _)
        (fun s m hm _ => by rw [← Category.comp_id m, ← D.inr_snd A B, ← Category.assoc, hm]))
    intro s; have hs : s.fst ≫ D.fst A B = 0 := by simpa using s.condition
    apply D.hom_ext_fst_snd <;> simp [hs]

/-- The `hom` morphism of `admissibleExtensionInrFst` is `D.inr A B`. -/
@[simp] theorem admissibleExtensionInrFst_hom (D : ExactDirectSum P) (A B : C) :
    (D.admissibleExtensionInrFst A B).hom = D.inr A B := rfl

/-- The `epi` morphism of `admissibleExtensionInrFst` is `D.fst A B`. -/
@[simp] theorem admissibleExtensionInrFst_epi (D : ExactDirectSum P) (A B : C) :
    (D.admissibleExtensionInrFst A B).epi = D.fst A B := rfl

private def liftInl (D : ExactDirectSum P) {X A B : C} (k : X ⟶ A ⊗ B)
    (hk : k ≫ D.snd A B = 0) : X ⟶ A :=
  (D.admissibleExtensionInlSnd A B).isPullback.lift k 0 (by simp [hk])

@[reassoc (attr := simp)] private theorem liftInl_inl (D : ExactDirectSum P) {X A B : C}
    (k : X ⟶ A ⊗ B) (hk : k ≫ D.snd A B = 0) : D.liftInl k hk ≫ D.inl A B = k :=
  (D.admissibleExtensionInlSnd A B).isPullback.lift_fst k 0 (by simp [hk])

private def liftInr (D : ExactDirectSum P) {X A B : C} (k : X ⟶ A ⊗ B)
    (hk : k ≫ D.fst A B = 0) : X ⟶ B :=
  (D.admissibleExtensionInrFst A B).isPullback.lift k 0 (by simp [hk])

@[reassoc (attr := simp)] private theorem liftInr_inr (D : ExactDirectSum P) {X A B : C}
    (k : X ⟶ A ⊗ B) (hk : k ≫ D.fst A B = 0) : D.liftInr k hk ≫ D.inr A B = k :=
  (D.admissibleExtensionInrFst A B).isPullback.lift_fst k 0 (by simp [hk])

/-- In the Grothendieck group `GrothendieckGroup P`, `[A ⊗ B] = [A] + [B]`. -/
theorem grothendieckGroup_of_tensor (D : ExactDirectSum P) (A B : C) :
    GrothendieckGroup.of P (A ⊗ B) = GrothendieckGroup.of P A + GrothendieckGroup.of P B :=
  GrothendieckGroup.of_extension P (D.admissibleExtensionInlSnd A B)

/-- The canonical splitting isomorphism `A ⊗ C' ≅ B` induced by a section `s : C' ⟶ B` of an
admissible extension `A ↪ B ↠ C'`. -/
def isoTensorOfSection (D : ExactDirectSum P) {A B C' : C}
    (ext : AdmissibleExtension P A B C') (s : C' ⟶ B) (hs : s ≫ ext.epi = 𝟙 C') : A ⊗ C' ≅ B :=
  (D.exists_iso_of_section ext s hs).choose

/-- Composing `inl A C'` with `(isoTensorOfSection D ext s hs).hom` gives `ext.hom`. -/
@[reassoc (attr := simp)] theorem inl_isoTensorOfSection_hom (D : ExactDirectSum P)
    {A B C' : C} (ext : AdmissibleExtension P A B C') (s : C' ⟶ B) (hs : s ≫ ext.epi = 𝟙 C') :
    D.inl A C' ≫ (D.isoTensorOfSection ext s hs).hom = ext.hom :=
  (D.exists_iso_of_section ext s hs).choose_spec.1

/-- Composing `inr A C'` with `(isoTensorOfSection D ext s hs).hom` gives `s`. -/
@[reassoc (attr := simp)] theorem inr_isoTensorOfSection_hom (D : ExactDirectSum P)
    {A B C' : C} (ext : AdmissibleExtension P A B C') (s : C' ⟶ B) (hs : s ≫ ext.epi = 𝟙 C') :
    D.inr A C' ≫ (D.isoTensorOfSection ext s hs).hom = s :=
  (D.exists_iso_of_section ext s hs).choose_spec.2

/-- Uniqueness of the splitting isomorphism induced by a section `s : C' ⟶ B`. -/
theorem isoTensorOfSection_hom_unique (D : ExactDirectSum P) {A B C' : C}
    (ext : AdmissibleExtension P A B C') (s : C' ⟶ B) (hs : s ≫ ext.epi = 𝟙 C')
    {φ : A ⊗ C' ⟶ B} (h₁ : D.inl A C' ≫ φ = ext.hom) (h₂ : D.inr A C' ≫ φ = s) :
    φ = (D.isoTensorOfSection ext s hs).hom :=
  D.hom_ext_inl_inr (by simp [h₁]) (by simp [h₂])

/-- The canonical splitting isomorphism `B ≅ A ⊗ C'` induced by a retraction `r : B ⟶ A` of an
admissible extension `A ↪ B ↠ C'`. -/
def isoTensorOfRetraction (D : ExactDirectSum P) {A B C' : C}
    (ext : AdmissibleExtension P A B C') (r : B ⟶ A) (hr : ext.hom ≫ r = 𝟙 A) : B ≅ A ⊗ C' :=
  (D.exists_iso_of_retraction ext r hr).choose

/-- Composing `(isoTensorOfRetraction D ext r hr).hom` with `fst A C'` gives `r`. -/
@[reassoc (attr := simp)] theorem isoTensorOfRetraction_hom_fst (D : ExactDirectSum P)
    {A B C' : C} (ext : AdmissibleExtension P A B C') (r : B ⟶ A) (hr : ext.hom ≫ r = 𝟙 A) :
    (D.isoTensorOfRetraction ext r hr).hom ≫ D.fst A C' = r :=
  (D.exists_iso_of_retraction ext r hr).choose_spec.1

/-- Composing `(isoTensorOfRetraction D ext r hr).hom` with `snd A C'` gives `ext.epi`. -/
@[reassoc (attr := simp)] theorem isoTensorOfRetraction_hom_snd (D : ExactDirectSum P)
    {A B C' : C} (ext : AdmissibleExtension P A B C') (r : B ⟶ A) (hr : ext.hom ≫ r = 𝟙 A) :
    (D.isoTensorOfRetraction ext r hr).hom ≫ D.snd A C' = ext.epi :=
  (D.exists_iso_of_retraction ext r hr).choose_spec.2

/-- Uniqueness of the splitting isomorphism induced by a retraction `r : B ⟶ A`. -/
theorem isoTensorOfRetraction_hom_unique (D : ExactDirectSum P) {A B C' : C}
    (ext : AdmissibleExtension P A B C') (r : B ⟶ A) (hr : ext.hom ≫ r = 𝟙 A)
    {ψ : B ⟶ A ⊗ C'} (h₁ : ψ ≫ D.fst A C' = r) (h₂ : ψ ≫ D.snd A C' = ext.epi) :
    ψ = (D.isoTensorOfRetraction ext r hr).hom :=
  D.hom_ext_fst_snd (by simp [h₁]) (by simp [h₂])

/-! #### Pullback characterization and quotient compatibility -/

/-- Given a tensor-product decomposition `f.hom ≫ (i₁ ⊗ₘ i₂) = i` of a morphism into `S ⊗ T`
with `i₂` an admissible monomorphism, `W₁` is the pullback of `i` along `inl S T`. -/
theorem isPullback_inl_of_decomp (D : ExactDirectSum P) {W W₁ W₂ S T : C}
    {i : W ⟶ S ⊗ T} {i₁ : W₁ ⟶ S} {i₂ : W₂ ⟶ T}
    (hi₂ : P.admissibleMonos i₂) (f : W ≅ W₁ ⊗ W₂) (hf : f.hom ≫ (i₁ ⊗ₘ i₂) = i) :
    IsPullback (D.inl W₁ W₂ ≫ f.inv) i₁ i (D.inl S T) := by
  have hi₂_mono : Mono i₂ := P.mono_of_admissible hi₂
  have hinl_ST : Mono (D.inl S T) := P.mono_of_admissible (D.admissibleMonos_inl S T)
  have hinl_W : Mono (D.inl W₁ W₂) := P.mono_of_admissible (D.admissibleMonos_inl W₁ W₂)
  refine IsPullback.of_isLimit'
    ⟨by rw [Category.assoc, ← hf, Iso.inv_hom_id_assoc, D.inl_naturality]⟩ ?_
  have hsnd : ∀ {X : C} {u : X ⟶ W} {v : X ⟶ S},
      u ≫ i = v ≫ D.inl S T → (u ≫ f.hom) ≫ D.snd W₁ W₂ = 0 := fun huv => by
    rw [← cancel_mono i₂, zero_comp, Category.assoc, ← D.snd_naturality i₁ i₂, Category.assoc,
      show f.hom ≫ (i₁ ⊗ₘ i₂) ≫ D.snd S T = i ≫ D.snd S T by rw [← Category.assoc, hf],
      ← Category.assoc, huv, Category.assoc, D.inl_snd, comp_zero]
  refine PullbackCone.IsLimit.mk _ (fun s => D.liftInl (s.fst ≫ f.hom) (hsnd s.condition))
    (fun s => by simp)
    (fun s => by rw [← cancel_mono (D.inl S T), Category.assoc, ← D.inl_naturality i₁ i₂,
      D.liftInl_inl_assoc, Category.assoc, hf, s.condition])
    (fun s m hm _ => by rw [← cancel_mono (D.inl W₁ W₂ ≫ f.inv), hm, ← Category.assoc,
      D.liftInl_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id])

/-- Given a tensor-product decomposition `f.hom ≫ (i₁ ⊗ₘ i₂) = i` of a morphism into `S ⊗ T`
with `i₁` an admissible monomorphism, `W₂` is the pullback of `i` along `inr S T`. -/
theorem isPullback_inr_of_decomp (D : ExactDirectSum P) {W W₁ W₂ S T : C}
    {i : W ⟶ S ⊗ T} {i₁ : W₁ ⟶ S} {i₂ : W₂ ⟶ T}
    (hi₁ : P.admissibleMonos i₁) (f : W ≅ W₁ ⊗ W₂) (hf : f.hom ≫ (i₁ ⊗ₘ i₂) = i) :
    IsPullback (D.inr W₁ W₂ ≫ f.inv) i₂ i (D.inr S T) := by
  have hi₁_mono : Mono i₁ := P.mono_of_admissible hi₁
  have hinr_ST : Mono (D.inr S T) := P.mono_of_admissible (D.admissibleMonos_inr S T)
  have hinr_W : Mono (D.inr W₁ W₂) := P.mono_of_admissible (D.admissibleMonos_inr W₁ W₂)
  refine IsPullback.of_isLimit'
    ⟨by rw [Category.assoc, ← hf, Iso.inv_hom_id_assoc, D.inr_naturality]⟩ ?_
  have hfst : ∀ {X : C} {u : X ⟶ W} {v : X ⟶ T},
      u ≫ i = v ≫ D.inr S T → (u ≫ f.hom) ≫ D.fst W₁ W₂ = 0 := fun huv => by
    rw [← cancel_mono i₁, zero_comp, Category.assoc, ← D.fst_naturality i₁ i₂, Category.assoc,
      show f.hom ≫ (i₁ ⊗ₘ i₂) ≫ D.fst S T = i ≫ D.fst S T by rw [← Category.assoc, hf],
      ← Category.assoc, huv, Category.assoc, D.inr_fst, comp_zero]
  refine PullbackCone.IsLimit.mk _ (fun s => D.liftInr (s.fst ≫ f.hom) (hfst s.condition))
    (fun s => by simp)
    (fun s => by rw [← cancel_mono (D.inr S T), Category.assoc, ← D.inr_naturality i₁ i₂,
      D.liftInr_inr_assoc, Category.assoc, hf, s.condition])
    (fun s m hm _ => by rw [← cancel_mono (D.inr W₁ W₂ ≫ f.inv), hm, ← Category.assoc,
      D.liftInr_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id])

/-- The admissible extension `W ↪ S ⊗ T ↠ Q₁ ⊗ Q₂` induced by an isomorphism
`f : W ≅ W₁ ⊗ W₂` and componentwise admissible extensions `W₁ ↪ S ↠ Q₁` and `W₂ ↪ T ↠ Q₂`. -/
def quotientTensorExt (D : ExactDirectSum P) {W W₁ W₂ S T Q₁ Q₂ : C}
    (f : W ≅ W₁ ⊗ W₂) (e₁ : AdmissibleExtension P W₁ S Q₁)
    (e₂ : AdmissibleExtension P W₂ T Q₂) : AdmissibleExtension P W (S ⊗ T) (Q₁ ⊗ Q₂) where
  hom := f.hom ≫ (e₁.hom ⊗ₘ e₂.hom); epi := e₁.epi ⊗ₘ e₂.epi
  admMono := P.comp_mono.comp_mem _ _
    (P.iso_mono _ (MorphismProperty.isomorphisms.infer_property _))
    (D.admissibleMonos_tensorHom e₁.admMono e₂.admMono)
  admEpi := D.admissibleEpis_tensorHom e₁.admEpi e₂.admEpi
  isPullback := (D.mapAdmissibleExtension e₁ e₂).isPullback.of_iso f.symm (Iso.refl (S ⊗ T))
    (Iso.refl (0 : C)) (Iso.refl (Q₁ ⊗ Q₂)) (by simp) (by simp) (by simp) (by simp)

/-- Given a tensor-product decomposition `f.hom ≫ (e₁.hom ⊗ₘ e₂.hom) = eW.hom` of an admissible
extension `W ↪ S ⊗ T ↠ Q` together with admissible extensions `W₁ ↪ S ↠ Q₁` and `W₂ ↪ T ↠ Q₂`,
constructs the canonical quotient isomorphism `Q ≅ Q₁ ⊗ Q₂`. -/
def quotientTensorIso (D : ExactDirectSum P) {W W₁ W₂ S T Q Q₁ Q₂ : C}
    (f : W ≅ W₁ ⊗ W₂) (eW : AdmissibleExtension P W (S ⊗ T) Q)
    (e₁ : AdmissibleExtension P W₁ S Q₁) (e₂ : AdmissibleExtension P W₂ T Q₂)
    (hf : f.hom ≫ (e₁.hom ⊗ₘ e₂.hom) = eW.hom) : Q ≅ Q₁ ⊗ Q₂ :=
  AdmissibleExtension.quotIso eW (D.quotientTensorExt f e₁ e₂) hf.symm

/-- The quotient isomorphism `quotientTensorIso` intertwines `eW.epi` with `e₁.epi ⊗ₘ e₂.epi`. -/
@[reassoc (attr := simp)] theorem epi_quotientTensorIso_hom (D : ExactDirectSum P)
    {W W₁ W₂ S T Q Q₁ Q₂ : C} (f : W ≅ W₁ ⊗ W₂) (eW : AdmissibleExtension P W (S ⊗ T) Q)
    (e₁ : AdmissibleExtension P W₁ S Q₁) (e₂ : AdmissibleExtension P W₂ T Q₂)
    (hf : f.hom ≫ (e₁.hom ⊗ₘ e₂.hom) = eW.hom) :
    eW.epi ≫ (D.quotientTensorIso f eW e₁ e₂ hf).hom = e₁.epi ⊗ₘ e₂.epi :=
  AdmissibleExtension.epi_quotIso_hom eW (D.quotientTensorExt f e₁ e₂) hf.symm

/-- The inverse of `quotientTensorIso` intertwines `e₁.epi ⊗ₘ e₂.epi` with `eW.epi`. -/
@[reassoc (attr := simp)] theorem epi_quotientTensorIso_inv (D : ExactDirectSum P)
    {W W₁ W₂ S T Q Q₁ Q₂ : C} (f : W ≅ W₁ ⊗ W₂) (eW : AdmissibleExtension P W (S ⊗ T) Q)
    (e₁ : AdmissibleExtension P W₁ S Q₁) (e₂ : AdmissibleExtension P W₂ T Q₂)
    (hf : f.hom ≫ (e₁.hom ⊗ₘ e₂.hom) = eW.hom) :
    (e₁.epi ⊗ₘ e₂.epi) ≫ (D.quotientTensorIso f eW e₁ e₂ hf).inv = eW.epi := by
  rw [Iso.comp_inv_eq, epi_quotientTensorIso_hom]

/-- If `W ≅ W₁ ⊗ W₂` with `W₁` a zero object and `i₂ : W₂ ⟶ B` an isomorphism, then `W ≅ B`. -/
def tensorComplementIso (D : ExactDirectSum P) {W W₁ W₂ B : C}
    (f : W ≅ W₁ ⊗ W₂) (hW₁ : IsZero W₁) (i₂ : W₂ ⟶ B) [IsIso i₂] : W ≅ B :=
  f ≪≫ (hW₁.iso D.isZero_unit ⊗ᵢ asIso i₂) ≪≫ λ_ B

/-- If `W ↪ A ⊗ B ↠ Q` is an admissible extension and `W` decomposes via `f : W ≅ W₁ ⊗ W₂` and
`f.hom ≫ (i₁ ⊗ₘ i₂) = eW.hom` with `W₁` a zero object and `i₂ : W₂ ⟶ B` an isomorphism, then
`Q ≅ A`. -/
def quotientTensorComplementIso (D : ExactDirectSum P) {W W₁ W₂ A B Q : C}
    {i₁ : W₁ ⟶ A} {i₂ : W₂ ⟶ B} (f : W ≅ W₁ ⊗ W₂) (eW : AdmissibleExtension P W (A ⊗ B) Q)
    (hf : f.hom ≫ (i₁ ⊗ₘ i₂) = eW.hom) (hW₁ : IsZero W₁) [IsIso i₂] : Q ≅ A :=
  let e₁ : AdmissibleExtension P W₁ A A := {
    hom := i₁, epi := 𝟙 A
    admMono := by rw [hW₁.eq_of_src i₁ 0]; exact P.zero_to_mem hW₁
    admEpi := P.id_mem_admissibleEpis A
    isPullback := @IsPullback.of_vert_isIso _ _ _ _ _ _ i₁ (0 : W₁ ⟶ (0 : C)) (𝟙 A)
      (0 : (0 : C) ⟶ A) (hW₁.isIso (isZero_zero C) _) inferInstance
      ⟨by rw [hW₁.eq_of_src i₁ 0, zero_comp, comp_zero]⟩
  }
  let e₂ : AdmissibleExtension P W₂ B (0 : C) := {
    hom := i₂, epi := 0
    admMono := P.iso_mono _ (MorphismProperty.isomorphisms.infer_property i₂)
    admEpi := P.to_zero_mem' B
    isPullback := @IsPullback.of_horiz_isIso _ _ _ _ _ _ i₂ (0 : W₂ ⟶ (0 : C))
      (0 : B ⟶ (0 : C)) (0 : (0 : C) ⟶ (0 : C)) inferInstance
      ((isZero_zero C).isIso (isZero_zero C) _) ⟨by simp⟩
  }
  D.quotientTensorIso f eW e₁ e₂ hf ≪≫ (Iso.refl A ⊗ᵢ (isZero_zero C).iso D.isZero_unit) ≪≫ ρ_ A

end

end ExactDirectSum

/-! ### Combinatorial proto-exact categories -/

/-- A combinatorial proto-exact category is a proto-exact category equipped with an exact direct
sum in which every admissible monomorphism into `S ⊗ T` splits as a tensor product of admissible
monomorphisms into `S` and `T`, and dually every admissible epimorphism out of `S ⊗ T` splits
as a tensor product of admissible epimorphisms out of `S` and `T`. -/
structure IsCombinatorial {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
    [MonoidalCategory C] [SymmetricCategory C] (P : ProtoExactStructure C) extends
    ExactDirectSum P where
  /-- Every admissible monomorphism into `S ⊗ T` decomposes as a tensor product of admissible
  monomorphisms into `S` and `T` up to isomorphism. -/
  exists_mono_decomp : ∀ {W S T : C} (i : W ⟶ S ⊗ T), P.admissibleMonos i →
    ∃ (W₁ W₂ : C) (i₁ : W₁ ⟶ S) (i₂ : W₂ ⟶ T) (f : W ≅ W₁ ⊗ W₂),
      P.admissibleMonos i₁ ∧ P.admissibleMonos i₂ ∧ f.hom ≫ (i₁ ⊗ₘ i₂) = i
  /-- Every admissible epimorphism out of `S ⊗ T` decomposes as a tensor product of admissible
  epimorphisms out of `S` and `T` up to isomorphism. -/
  exists_epi_decomp : ∀ {S T Q : C} (p : S ⊗ T ⟶ Q), P.admissibleEpis p →
    ∃ (Q₁ Q₂ : C) (p₁ : S ⟶ Q₁) (p₂ : T ⟶ Q₂) (g : Q₁ ⊗ Q₂ ≅ Q),
      P.admissibleEpis p₁ ∧ P.admissibleEpis p₂ ∧ (p₁ ⊗ₘ p₂) ≫ g.hom = p

namespace IsCombinatorial

section

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  [MonoidalCategory C] [SymmetricCategory C] {P : ProtoExactStructure C}

/-- Two combinatorial structures on the same proto-exact category are equal. -/
@[ext] theorem ext {H₁ H₂ : IsCombinatorial P} : H₁ = H₂ := by
  rcases H₁ with ⟨D₁, _, _⟩; rcases H₂ with ⟨D₂, _, _⟩
  obtain rfl : D₁ = D₂ := ExactDirectSum.ext; rfl

/-- Pullback characterization of the left factor in a monomorphism decomposition into `S ⊗ T`. -/
theorem isPullback_inl (H : IsCombinatorial P) {W W₁ W₂ S T : C}
    {i : W ⟶ S ⊗ T} {i₁ : W₁ ⟶ S} {i₂ : W₂ ⟶ T}
    (hi₂ : P.admissibleMonos i₂) (f : W ≅ W₁ ⊗ W₂) (hf : f.hom ≫ (i₁ ⊗ₘ i₂) = i) :
    IsPullback (H.inl W₁ W₂ ≫ f.inv) i₁ i (H.inl S T) :=
  H.toExactDirectSum.isPullback_inl_of_decomp hi₂ f hf

/-- Pullback characterization of the right factor in a monomorphism decomposition into `S ⊗ T`. -/
theorem isPullback_inr (H : IsCombinatorial P) {W W₁ W₂ S T : C}
    {i : W ⟶ S ⊗ T} {i₁ : W₁ ⟶ S} {i₂ : W₂ ⟶ T}
    (hi₁ : P.admissibleMonos i₁) (f : W ≅ W₁ ⊗ W₂) (hf : f.hom ≫ (i₁ ⊗ₘ i₂) = i) :
    IsPullback (H.inr W₁ W₂ ≫ f.inv) i₂ i (H.inr S T) :=
  H.toExactDirectSum.isPullback_inr_of_decomp hi₁ f hf

private theorem mk_tensor_le_mk_tensor_iff (D : ExactDirectSum P)
    {A₁ B₁ A₂ B₂ S T : C} {u₁ : A₁ ⟶ S} {v₁ : B₁ ⟶ T} {u₂ : A₂ ⟶ S} {v₂ : B₂ ⟶ T}
    (hu₁ : P.admissibleMonos u₁) (hv₁ : P.admissibleMonos v₁)
    (hu₂ : P.admissibleMonos u₂) (hv₂ : P.admissibleMonos v₂) :
    AdmissibleSubobject.mk (u₁ ⊗ₘ v₁) (D.admissibleMonos_tensorHom hu₁ hv₁) ≤
      AdmissibleSubobject.mk (u₂ ⊗ₘ v₂) (D.admissibleMonos_tensorHom hu₂ hv₂) ↔
    AdmissibleSubobject.mk u₁ hu₁ ≤ AdmissibleSubobject.mk u₂ hu₂ ∧
      AdmissibleSubobject.mk v₁ hv₁ ≤ AdmissibleSubobject.mk v₂ hv₂ := by
  have hu₁_mono : Mono u₁ := P.mono_of_admissible hu₁
  have hv₁_mono : Mono v₁ := P.mono_of_admissible hv₁
  have hu₂_mono : Mono u₂ := P.mono_of_admissible hu₂
  have hv₂_mono : Mono v₂ := P.mono_of_admissible hv₂
  have hp_mono : Mono (u₁ ⊗ₘ v₁) := P.mono_of_admissible (D.admissibleMonos_tensorHom hu₁ hv₁)
  have hq_mono : Mono (u₂ ⊗ₘ v₂) := P.mono_of_admissible (D.admissibleMonos_tensorHom hu₂ hv₂)
  change Subobject.mk (u₁ ⊗ₘ v₁) ≤ Subobject.mk (u₂ ⊗ₘ v₂) ↔
    Subobject.mk u₁ ≤ Subobject.mk u₂ ∧ Subobject.mk v₁ ≤ Subobject.mk v₂
  constructor
  · intro hle
    let h' := Subobject.ofMkLEMk (u₁ ⊗ₘ v₁) (u₂ ⊗ₘ v₂) hle
    have hh' : h' ≫ (u₂ ⊗ₘ v₂) = u₁ ⊗ₘ v₁ := Subobject.ofMkLEMk_comp hle
    constructor
    · have hinl_ST : Mono (D.inl S T) := P.mono_of_admissible (D.admissibleMonos_inl S T)
      have hsnd : (D.inl A₁ B₁ ≫ h') ≫ D.snd A₂ B₂ = 0 := by
        rw [← cancel_mono v₂, zero_comp, Category.assoc, ← D.snd_naturality u₂ v₂,
          ← Category.assoc (D.inl _ _ ≫ h'), Category.assoc (D.inl _ _), hh',
          D.inl_naturality, Category.assoc, D.inl_snd, comp_zero]
      exact Subobject.mk_le_mk_of_comm (D.liftInl (D.inl A₁ B₁ ≫ h') hsnd) (by
        rw [← cancel_mono (D.inl S T), Category.assoc, ← D.inl_naturality u₂ v₂,
          D.liftInl_inl_assoc, Category.assoc, hh', D.inl_naturality])
    · have hinr_ST : Mono (D.inr S T) := P.mono_of_admissible (D.admissibleMonos_inr S T)
      have hfst : (D.inr A₁ B₁ ≫ h') ≫ D.fst A₂ B₂ = 0 := by
        rw [← cancel_mono u₂, zero_comp, Category.assoc, ← D.fst_naturality u₂ v₂,
          ← Category.assoc (D.inr _ _ ≫ h'), Category.assoc (D.inr _ _), hh',
          D.inr_naturality, Category.assoc, D.inr_fst, comp_zero]
      exact Subobject.mk_le_mk_of_comm (D.liftInr (D.inr A₁ B₁ ≫ h') hfst) (by
        rw [← cancel_mono (D.inr S T), Category.assoc, ← D.inr_naturality u₂ v₂,
          D.liftInr_inr_assoc, Category.assoc, hh', D.inr_naturality])
  · rintro ⟨hp₁, hp₂⟩
    exact Subobject.mk_le_mk_of_comm
      (Subobject.ofMkLEMk u₁ u₂ hp₁ ⊗ₘ Subobject.ofMkLEMk v₁ v₂ hp₂)
      (by rw [tensorHom_comp_tensorHom, Subobject.ofMkLEMk_comp, Subobject.ofMkLEMk_comp])

/-- The order embedding `AdmissibleSubobject P S × AdmissibleSubobject P T ↪o
AdmissibleSubobject P (S ⊗ T)` sending `(U, V)` to `U ⊗ V`. -/
def admissibleSubobjectProdOrderEmbedding (D : ExactDirectSum P) (S T : C) :
    AdmissibleSubobject P S × AdmissibleSubobject P T ↪o AdmissibleSubobject P (S ⊗ T) :=
  OrderEmbedding.ofMapLEIff
    (fun p => AdmissibleSubobject.mk (p.1.arrow ⊗ₘ p.2.arrow)
      (D.admissibleMonos_tensorHom p.1.admissibleMono p.2.admissibleMono))
    (fun p q => by
      rw [mk_tensor_le_mk_tensor_iff D p.1.admissibleMono p.2.admissibleMono
        q.1.admissibleMono q.2.admissibleMono, AdmissibleSubobject.mk_arrow_eq,
        AdmissibleSubobject.mk_arrow_eq, AdmissibleSubobject.mk_arrow_eq,
        AdmissibleSubobject.mk_arrow_eq]; rfl)

/-- The tensor product of admissible subobjects preserves the admissible-inclusion relation
`AdmissibleSubobject.admLe`. -/
theorem admLe_tensor (D : ExactDirectSum P) {S T : C}
    {U₁ U₂ : AdmissibleSubobject P S} {V₁ V₂ : AdmissibleSubobject P T}
    (hU : AdmissibleSubobject.admLe U₁ U₂) (hV : AdmissibleSubobject.admLe V₁ V₂) :
    AdmissibleSubobject.admLe (admissibleSubobjectProdOrderEmbedding D S T (U₁, V₁))
      (admissibleSubobjectProdOrderEmbedding D S T (U₂, V₂)) := by
  obtain ⟨f₁, hf₁, w₁⟩ := hU; obtain ⟨f₂, hf₂, w₂⟩ := hV
  exact AdmissibleSubobject.admLe_mk_mk_of_comm
    (D.admissibleMonos_tensorHom U₁.admissibleMono V₁.admissibleMono)
    (D.admissibleMonos_tensorHom U₂.admissibleMono V₂.admissibleMono)
    (f₁ ⊗ₘ f₂) (D.admissibleMonos_tensorHom hf₁ hf₂) (by rw [tensorHom_comp_tensorHom, w₁, w₂])

/-- When admissible monomorphisms satisfy left-cancellation, `admissibleSubobjectProdOrderEmbedding`
both preserves and reflects `AdmissibleSubobject.admLe`. -/
theorem admLe_tensor_iff_of_cancel (D : ExactDirectSum P)
    (hcancel : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
      P.admissibleMonos g → P.admissibleMonos (f ≫ g) → P.admissibleMonos f)
    {S T : C} {U₁ U₂ : AdmissibleSubobject P S} {V₁ V₂ : AdmissibleSubobject P T} :
    AdmissibleSubobject.admLe (admissibleSubobjectProdOrderEmbedding D S T (U₁, V₁))
        (admissibleSubobjectProdOrderEmbedding D S T (U₂, V₂)) ↔
      AdmissibleSubobject.admLe U₁ U₂ ∧ AdmissibleSubobject.admLe V₁ V₂ := by
  rw [AdmissibleSubobject.admLe_iff_le_of_cancel hcancel,
    AdmissibleSubobject.admLe_iff_le_of_cancel hcancel,
    AdmissibleSubobject.admLe_iff_le_of_cancel hcancel]
  exact (admissibleSubobjectProdOrderEmbedding D S T).le_iff_le (a := (U₁, V₁)) (b := (U₂, V₂))

/-- In a combinatorial proto-exact category, the admissible subobjects of `S ⊗ T` are order
isomorphic to `AdmissibleSubobject P S × AdmissibleSubobject P T`. -/
def admissibleSubobjectProdOrderIso (H : IsCombinatorial P) (S T : C) :
    AdmissibleSubobject P S × AdmissibleSubobject P T ≃o AdmissibleSubobject P (S ⊗ T) :=
  OrderIso.ofSurjective (admissibleSubobjectProdOrderEmbedding H.toExactDirectSum S T)
    (fun W => by
      obtain ⟨W₁, W₂, i₁, i₂, f, hi₁, hi₂, hf⟩ := H.exists_mono_decomp W.arrow W.admissibleMono
      have hi₁_mono : Mono i₁ := P.mono_of_admissible hi₁
      have hi₂_mono : Mono i₂ := P.mono_of_admissible hi₂
      have hi_mono : Mono (i₁ ⊗ₘ i₂) := P.mono_of_admissible (H.admissibleMonos_tensorHom hi₁ hi₂)
      have hit_arrow_mono : Mono ((Subobject.mk i₁).arrow ⊗ₘ (Subobject.mk i₂).arrow) :=
        P.mono_of_admissible (H.admissibleMonos_tensorHom
          (AdmissibleSubobject.mk i₁ hi₁).admissibleMono
          (AdmissibleSubobject.mk i₂ hi₂).admissibleMono)
      refine ⟨(AdmissibleSubobject.mk i₁ hi₁, AdmissibleSubobject.mk i₂ hi₂), Subtype.ext ?_⟩
      change Subobject.mk ((Subobject.mk i₁).arrow ⊗ₘ (Subobject.mk i₂).arrow) = W.1
      rw [Subobject.mk_eq_mk_of_comm _ (i₁ ⊗ₘ i₂)
        (Subobject.underlyingIso i₁ ⊗ᵢ Subobject.underlyingIso i₂) (by simp)]
      exact (Subobject.mk_eq_mk_of_comm W.arrow (i₁ ⊗ₘ i₂) f hf).symm.trans
        (Subobject.mk_arrow W.1))

/-- Evaluation of `admissibleSubobjectProdOrderIso` on `(U, V)`. -/
@[simp] theorem admissibleSubobjectProdOrderIso_apply (H : IsCombinatorial P) (S T : C)
    (U : AdmissibleSubobject P S) (V : AdmissibleSubobject P T) :
    H.admissibleSubobjectProdOrderIso S T (U, V) =
      AdmissibleSubobject.mk (U.arrow ⊗ₘ V.arrow)
        (H.admissibleMonos_tensorHom U.admissibleMono V.admissibleMono) := rfl

/-- Characterization of the inverse of `admissibleSubobjectProdOrderIso` on a decomposed
admissible subobject. -/
theorem admissibleSubobjectProdOrderIso_symm_apply (H : IsCombinatorial P)
    {W W₁ W₂ S T : C} {i : W ⟶ S ⊗ T} {i₁ : W₁ ⟶ S} {i₂ : W₂ ⟶ T}
    (hi : P.admissibleMonos i) (hi₁ : P.admissibleMonos i₁) (hi₂ : P.admissibleMonos i₂)
    (f : W ≅ W₁ ⊗ W₂) (hf : f.hom ≫ (i₁ ⊗ₘ i₂) = i) :
    (H.admissibleSubobjectProdOrderIso S T).symm (AdmissibleSubobject.mk i hi) =
      (AdmissibleSubobject.mk i₁ hi₁, AdmissibleSubobject.mk i₂ hi₂) := by
  have hi_mono : Mono i := P.mono_of_admissible hi
  have hi₁_mono : Mono i₁ := P.mono_of_admissible hi₁
  have hi₂_mono : Mono i₂ := P.mono_of_admissible hi₂
  have hit_mono : Mono (i₁ ⊗ₘ i₂) := P.mono_of_admissible (H.admissibleMonos_tensorHom hi₁ hi₂)
  have hit_arrow_mono : Mono ((Subobject.mk i₁).arrow ⊗ₘ (Subobject.mk i₂).arrow) :=
    P.mono_of_admissible (H.admissibleMonos_tensorHom
      (AdmissibleSubobject.mk i₁ hi₁).admissibleMono
      (AdmissibleSubobject.mk i₂ hi₂).admissibleMono)
  rw [OrderIso.symm_apply_eq, admissibleSubobjectProdOrderIso_apply]
  apply Subtype.ext
  change Subobject.mk i = Subobject.mk ((Subobject.mk i₁).arrow ⊗ₘ (Subobject.mk i₂).arrow)
  exact (Subobject.mk_eq_mk_of_comm i (i₁ ⊗ₘ i₂) f hf).trans
    (Subobject.mk_eq_mk_of_comm _ (i₁ ⊗ₘ i₂)
      (Subobject.underlyingIso i₁ ⊗ᵢ Subobject.underlyingIso i₂) (by simp)).symm

/-- In a combinatorial proto-exact category, `S` and `T` are admissibly cofinitary if and only if
`S ⊗ T` is admissibly cofinitary. -/
theorem isAdmissiblyCofinitary_tensor_iff (H : IsCombinatorial P) (S T : C) :
    IsAdmissiblyCofinitary P S ∧ IsAdmissiblyCofinitary P T ↔ IsAdmissiblyCofinitary P (S ⊗ T) := by
  have hS : Nonempty (AdmissibleSubobject P S) := ⟨⊥⟩
  have hT : Nonempty (AdmissibleSubobject P T) := ⟨⊥⟩
  rw [isAdmissiblyCofinitary_iff, isAdmissiblyCofinitary_iff, isAdmissiblyCofinitary_iff,
    ← Prod.finite_iff]
  exact Equiv.finite_iff (H.admissibleSubobjectProdOrderIso S T).toEquiv

/-- In a combinatorial proto-exact category, `S ⊗ T` is admissibly cofinitary if and only if
both `S` and `T` are admissibly cofinitary. -/
theorem isAdmissiblyCofinitary_tensor (H : IsCombinatorial P) (S T : C) :
    IsAdmissiblyCofinitary P (S ⊗ T) ↔ IsAdmissiblyCofinitary P S ∧ IsAdmissiblyCofinitary P T :=
  (H.isAdmissiblyCofinitary_tensor_iff S T).symm

/-- Every admissible extension `W ↪ S ⊗ T ↠ Q` in a combinatorial proto-exact category splits
into componentwise admissible extensions `W₁ ↪ S ↠ Q₁` and `W₂ ↪ T ↠ Q₂` with `Q ≅ Q₁ ⊗ Q₂`. -/
theorem exists_quotientTensorIso (H : IsCombinatorial P) {W S T Q : C}
    (eW : AdmissibleExtension P W (S ⊗ T) Q) :
    ∃ (W₁ W₂ Q₁ Q₂ : C) (e₁ : AdmissibleExtension P W₁ S Q₁)
      (e₂ : AdmissibleExtension P W₂ T Q₂) (f : W ≅ W₁ ⊗ W₂)
      (_hf : f.hom ≫ (e₁.hom ⊗ₘ e₂.hom) = eW.hom), Nonempty (Q ≅ Q₁ ⊗ Q₂) := by
  obtain ⟨W₁, W₂, i₁, i₂, f, hi₁, hi₂, hf⟩ := H.exists_mono_decomp eW.hom eW.admMono
  obtain ⟨Q₁, e₁, rfl⟩ := AdmissibleExtension.exists_of_admissibleMono hi₁
  obtain ⟨Q₂, e₂, rfl⟩ := AdmissibleExtension.exists_of_admissibleMono hi₂
  exact ⟨W₁, W₂, Q₁, Q₂, e₁, e₂, f, hf, ⟨H.quotientTensorIso f eW e₁ e₂ hf⟩⟩

end

end IsCombinatorial

export ExactDirectSum
  (admissibleExtensionInlSnd admissibleExtensionInrFst grothendieckGroup_of_tensor
    isoTensorOfSection isoTensorOfRetraction quotientTensorIso
    tensorComplementIso quotientTensorComplementIso)

export IsCombinatorial
  (admissibleSubobjectProdOrderIso isAdmissiblyCofinitary_tensor_iff
    isAdmissiblyCofinitary_tensor)

end

end ProtoExact

end CategoryTheory
