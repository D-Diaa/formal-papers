module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

/-!
# Valuative Section Extension and Rational-Point Specialization

For a scheme morphism $f : \mathcal{X} \to \mathrm{Spec}(R)$ over a commutative ring $R$, every
integral section $\sigma : \mathrm{Spec}(R) \to \mathcal{X}$ restricts along any commutative
$R$-algebra $K$ to $\sigma_K : \mathrm{Spec}(K) \to \mathcal{X}_K$ and, when $R$ is local with
residue field $k$, to $\sigma_k : \mathrm{Spec}(k) \to \mathcal{X}_k$, compatibly with base-change
morphisms, $R$-isomorphisms, scalar towers $R \to K \to L$, and Zariski specialization. Over a
valuation domain $R$ with fraction field $K$, separatedness makes generic section restriction
injective and properness makes it bijective onto $\mathcal{X}_K(K)$, yielding the functorial
reduction map $\mathrm{red}_R : \mathcal{X}_K(K) \to \mathcal{X}_k(k)$, compatibility with discrete
valuation ring models, and witnesses on $\mathbb{P}^1_R$ and $\mathbb{A}^1_R$.

## Main declarations

- `PaperLib.AlgebraicGeometry.genericFiberSection`,
  `PaperLib.AlgebraicGeometry.specialFiberSection`: fiber section restrictions and Zariski
  specialization
  `PaperLib.AlgebraicGeometry.specializes_genericFiberι_genericFiberSection_specialFiberSection`.
- `PaperLib.AlgebraicGeometry.genericFiberMapValuationFiber`,
  `PaperLib.AlgebraicGeometry.specialFiberMap`,
  `PaperLib.AlgebraicGeometry.genericFiberIsoOfIso`,
  `PaperLib.AlgebraicGeometry.specialFiberIsoOfIso`: fiber functoriality, tower compatibility, and
  separated uniqueness `PaperLib.AlgebraicGeometry.eq_of_comp_eq_of_specMap_comp_eq_of_isSeparated`.
- `PaperLib.AlgebraicGeometry.existsUnique_section_of_isProper`,
  `PaperLib.AlgebraicGeometry.extendGenericSection`,
  `PaperLib.AlgebraicGeometry.sectionEquivGenericFiberSection`,
  `PaperLib.AlgebraicGeometry.specializeSection`: valuative lifting, section bijection, reduction
  map, `TauCeti.Model` bridge (`PaperLib.AlgebraicGeometry.Model.genericFiberSectionEquiv`), and
  Zariski specialization.
- `PaperLib.AlgebraicGeometry.projectiveLine.zeroSection`,
  `PaperLib.AlgebraicGeometry.projectiveLine.genericFiberIso`,
  `PaperLib.AlgebraicGeometry.projectiveLine.specialFiberIso`,
  `PaperLib.AlgebraicGeometry.affineLineInvSection`: $\mathbb{P}^1_R$ and $\mathbb{A}^1_R$
  witnesses.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open scoped Polynomial PowerSeries

universe u

namespace PaperLib.AlgebraicGeometry

/-! ### Scalar-extended and special fiber sections -/

section FiberSections
variable (R K : Type u) [CommRing R] [CommRing K] [Algebra R K] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of R))

/-- Scalar-extended fiber section `Spec (.of K) ⟶ (genericFiber R K f).left` induced by an
integral section `σ : Spec (.of R) ⟶ X` of `f : X ⟶ Spec (.of R)`. -/
def genericFiberSection (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ f = 𝟙 (Spec (.of R))) :
    Spec (.of K) ⟶ (genericFiber R K f).left :=
  (isPullback_genericFiber R K f).lift (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ σ)
    (𝟙 (Spec (.of K))) (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])

/-- Explicit pullback-lift formula for `genericFiberSection`. -/
theorem genericFiberSection_def (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ f = 𝟙 (Spec (.of R))) :
    genericFiberSection R K f σ hσ =
      (isPullback_genericFiber R K f).lift (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ σ)
        (𝟙 (Spec (.of K)))
        (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp]) := (rfl)

/-- Composing `genericFiberSection` with `genericFiberι` recovers the base change of `σ`. -/
@[reassoc (attr := simp), grind =] theorem genericFiberSection_comp_genericFiberι
    (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ f = 𝟙 (Spec (.of R))) :
    genericFiberSection R K f σ hσ ≫ genericFiberι R K f =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ σ :=
  (isPullback_genericFiber R K f).lift_fst _ _ _

/-- `genericFiberSection` is a section of `(genericFiber R K f).hom`. -/
@[reassoc, grind =] theorem genericFiberSection_comp_hom (σ : Spec (.of R) ⟶ X)
    (hσ : σ ≫ f = 𝟙 (Spec (.of R))) :
    genericFiberSection R K f σ hσ ≫ (genericFiber R K f).hom = 𝟙 (Spec (.of K)) :=
  (isPullback_genericFiber R K f).lift_snd _ _ _

/-- Simp-normal form of `genericFiberSection_comp_hom` via `genericFiber_hom`. -/
@[reassoc (attr := simp), grind =] theorem genericFiberSection_comp_snd (σ : Spec (.of R) ⟶ X)
    (hσ : σ ≫ f = 𝟙 (Spec (.of R))) :
    genericFiberSection R K f σ hσ ≫
      pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K))) = 𝟙 (Spec (.of K)) := by
  rw [← genericFiber_hom, genericFiberSection_comp_hom]

/-- Universal uniqueness characterization of `genericFiberSection` by its two projections. -/
theorem eq_genericFiberSection_iff (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ f = 𝟙 (Spec (.of R)))
    (τ : Spec (.of K) ⟶ (genericFiber R K f).left) :
    τ = genericFiberSection R K f σ hσ ↔
      τ ≫ genericFiberι R K f = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ σ ∧
        τ ≫ (genericFiber R K f).hom = 𝟙 (Spec (.of K)) := by
  refine ⟨fun h ↦ h ▸ ⟨genericFiberSection_comp_genericFiberι R K f σ hσ,
    genericFiberSection_comp_hom R K f σ hσ⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  apply (isPullback_genericFiber R K f).hom_ext <;>
    simp only [h₁, h₂, genericFiberSection_comp_genericFiberι, genericFiberSection_comp_hom]
end FiberSections

section SpecialFiberSections
variable (R : Type u) [CommRing R] [IsLocalRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

/-- Special-fiber section `Spec (.of (ResidueField R)) ⟶ (specialFiber R f).left` induced by an
integral section `σ : Spec (.of R) ⟶ X` of `f : X ⟶ Spec (.of R)` over a local ring `R`. -/
def specialFiberSection (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ f = 𝟙 (Spec (.of R))) :
    Spec (.of (ResidueField R)) ⟶ (specialFiber R f).left :=
  (isPullback_specialFiber R f).lift
    (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))) ≫ σ)
    (𝟙 (Spec (.of (ResidueField R))))
    (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])

/-- Explicit pullback-lift formula for `specialFiberSection`. -/
theorem specialFiberSection_def (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ f = 𝟙 (Spec (.of R))) :
    specialFiberSection R f σ hσ =
      (isPullback_specialFiber R f).lift
        (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))) ≫ σ)
        (𝟙 (Spec (.of (ResidueField R))))
        (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp]) := (rfl)

/-- Composing `specialFiberSection` with `specialFiberι` recovers the closed-point restriction. -/
@[reassoc (attr := simp), grind =] theorem specialFiberSection_comp_specialFiberι
    (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ f = 𝟙 (Spec (.of R))) :
    specialFiberSection R f σ hσ ≫ specialFiberι R f =
      Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))) ≫ σ :=
  (isPullback_specialFiber R f).lift_fst _ _ _

/-- `specialFiberSection` is a section of `(specialFiber R f).hom`. -/
@[reassoc, grind =] theorem specialFiberSection_comp_hom (σ : Spec (.of R) ⟶ X)
    (hσ : σ ≫ f = 𝟙 (Spec (.of R))) :
    specialFiberSection R f σ hσ ≫ (specialFiber R f).hom =
      𝟙 (Spec (.of (ResidueField R))) :=
  (isPullback_specialFiber R f).lift_snd _ _ _

/-- Universal uniqueness characterization of `specialFiberSection` by its two projections. -/
theorem eq_specialFiberSection_iff (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ f = 𝟙 (Spec (.of R)))
    (τ₀ : Spec (.of (ResidueField R)) ⟶ (specialFiber R f).left) :
    τ₀ = specialFiberSection R f σ hσ ↔
      τ₀ ≫ specialFiberι R f =
          Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))) ≫ σ ∧
        τ₀ ≫ (specialFiber R f).hom = 𝟙 (Spec (.of (ResidueField R))) := by
  refine ⟨fun h ↦ h ▸ ⟨specialFiberSection_comp_specialFiberι R f σ hσ,
    specialFiberSection_comp_hom R f σ hσ⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  exact (isPullback_specialFiber R f).hom_ext
    (by rw [h₁, specialFiberSection_comp_specialFiberι])
    (by rw [h₂, specialFiberSection_comp_hom])
end SpecialFiberSections

/-- Over any local ring `R` and commutative `R`-algebra `K`, the image in `X` of any point under
`genericFiberSection` specializes in the Zariski topology to that under `specialFiberSection`. -/
theorem specializes_genericFiberι_genericFiberSection_specialFiberSection
    (R K : Type u) [CommRing R] [IsLocalRing R] [CommRing K] [Algebra R K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ f = 𝟙 (Spec (.of R)))
    (ptK : Spec (.of K)) (ptk : Spec (.of (ResidueField R))) :
    genericFiberι R K f (genericFiberSection R K f σ hσ ptK) ⤳
      specialFiberι R f (specialFiberSection R f σ hσ ptk) := by
  have hK : genericFiberι R K f (genericFiberSection R K f σ hσ ptK) =
      σ (Spec.map (CommRingCat.ofHom (algebraMap R K)) ptK) := by
    rw [← Scheme.Hom.comp_apply, genericFiberSection_comp_genericFiberι, Scheme.Hom.comp_apply]
  have hk : specialFiberι R f (specialFiberSection R f σ hσ ptk) = σ (closedPoint R) := by
    rw [← Scheme.Hom.comp_apply, specialFiberSection_comp_specialFiberι, Scheme.Hom.comp_apply,
      ResidueField.algebraMap_eq]
    exact congrArg σ (PrimeSpectrum.comap_residue R ptk)
  rw [hK, hk]
  exact (specializes_closedPoint _).map σ.continuous

/-! ### Functoriality, isomorphism transport, scalar towers, and separated uniqueness -/

section GenericFiberFunctoriality
variable (R K : Type u) [CommRing R] [CommRing K] [Algebra R K]

section Map
variable {X Y : Scheme.{u}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)}

/-- Base-change morphism `(genericFiber R K f).left ⟶ (genericFiber R K g).left` over
`Spec (.of K)` induced by an `R`-morphism `φ : X ⟶ Y` (`φ ≫ g = f`). -/
def genericFiberMapValuationFiber (φ : X ⟶ Y) (hφ : φ ≫ g = f) :
    (genericFiber R K f).left ⟶ (genericFiber R K g).left :=
  (isPullback_genericFiber R K g).lift (genericFiberι R K f ≫ φ) (genericFiber R K f).hom
    (by rw [Category.assoc, hφ, genericFiberι_toBase])

/-- Explicit pullback-lift formula for `genericFiberMapValuationFiber`. -/
theorem genericFiberMap_def (φ : X ⟶ Y) (hφ : φ ≫ g = f) :
    genericFiberMapValuationFiber R K φ hφ =
      (isPullback_genericFiber R K g).lift (genericFiberι R K f ≫ φ) (genericFiber R K f).hom
        (by rw [Category.assoc, hφ, genericFiberι_toBase]) := (rfl)

/-- `genericFiberMapValuationFiber` commutes with `genericFiberι`. -/
@[reassoc (attr := simp), grind =] theorem genericFiberMap_comp_genericFiberι (φ : X ⟶ Y)
    (hφ : φ ≫ g = f) :
    genericFiberMapValuationFiber R K φ hφ ≫ genericFiberι R K g = genericFiberι R K f ≫ φ :=
  (isPullback_genericFiber R K g).lift_fst _ _ _

/-- `genericFiberMapValuationFiber` commutes with structure morphisms over `Spec (.of K)`. -/
@[reassoc, grind =] theorem genericFiberMap_comp_hom (φ : X ⟶ Y) (hφ : φ ≫ g = f) :
    genericFiberMapValuationFiber R K φ hφ ≫ (genericFiber R K g).hom = (genericFiber R K f).hom :=
  (isPullback_genericFiber R K g).lift_snd _ _ _

/-- Simp-normal form of `genericFiberMap_comp_hom` via `genericFiber_hom`. -/
@[reassoc (attr := simp), grind =] theorem genericFiberMap_comp_snd
    (φ : X ⟶ Y) (hφ : φ ≫ g = f) :
    genericFiberMapValuationFiber R K φ hφ ≫
        pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
      pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
  rw [← genericFiber_hom, ← genericFiber_hom, genericFiberMap_comp_hom]

/-- Universal uniqueness characterization of `genericFiberMapValuationFiber`. -/
theorem eq_genericFiberMap_iff (φ : X ⟶ Y) (hφ : φ ≫ g = f)
    (ψ : (genericFiber R K f).left ⟶ (genericFiber R K g).left) :
    ψ = genericFiberMapValuationFiber R K φ hφ ↔
      ψ ≫ genericFiberι R K g = genericFiberι R K f ≫ φ ∧
        ψ ≫ (genericFiber R K g).hom = (genericFiber R K f).hom := by
  refine ⟨fun h ↦ h ▸ ⟨genericFiberMap_comp_genericFiberι R K φ hφ,
    genericFiberMap_comp_hom R K φ hφ⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  apply (isPullback_genericFiber R K g).hom_ext <;>
    simp only [h₁, h₂, genericFiberMap_comp_genericFiberι, genericFiberMap_comp_hom]

/-- Pushing `genericFiberSection` along `genericFiberMapValuationFiber` agrees with restricting
`σ ≫ φ`. -/
@[reassoc (attr := simp), grind =] theorem genericFiberSection_comp_genericFiberMap
    (φ : X ⟶ Y) (hφ : φ ≫ g = f) (σ : Spec (.of R) ⟶ X)
    (hσ : σ ≫ f = 𝟙 (Spec (.of R))) :
    genericFiberSection R K f σ hσ ≫ genericFiberMapValuationFiber R K φ hφ =
      genericFiberSection R K g (σ ≫ φ) (by rw [Category.assoc, hφ, hσ]) := by
  apply (isPullback_genericFiber R K g).hom_ext <;> simp
end Map

/-- `genericFiberMapValuationFiber` preserves identity morphisms. -/
@[simp, grind =] theorem genericFiberMap_id {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
    (h : 𝟙 X ≫ f = f) :
    genericFiberMapValuationFiber R K (𝟙 X) h = 𝟙 (genericFiber R K f).left := by
  apply (isPullback_genericFiber R K f).hom_ext <;> simp

/-- Composing two `genericFiberMapValuationFiber` morphisms collapses to the
`genericFiberMapValuationFiber` of `φ ≫ ψ`. -/
@[reassoc (attr := simp), grind =]
theorem genericFiberMap_comp {X Y Z : Scheme.{u}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)}
    {h : Z ⟶ Spec (.of R)} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (hφ : φ ≫ g = f) (hψ : ψ ≫ h = g) :
    genericFiberMapValuationFiber R K φ hφ ≫ genericFiberMapValuationFiber R K ψ hψ =
      genericFiberMapValuationFiber R K (φ ≫ ψ) (by rw [Category.assoc, hψ, hφ]) := by
  apply (isPullback_genericFiber R K h).hom_ext <;> simp

section Iso
variable {X₁ X : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of R)} {f : X ⟶ Spec (.of R)}

/-- An `R`-isomorphism `e : X₁ ≅ X` (`e.hom ≫ f = f₁`) induces a canonical scheme
isomorphism `(genericFiber R K f₁).left ≅ (genericFiber R K f).left` over `Spec (.of K)`. -/
def genericFiberIsoOfIso (e : X₁ ≅ X) (he : e.hom ≫ f = f₁) :
    (genericFiber R K f₁).left ≅ (genericFiber R K f).left where
  hom := genericFiberMapValuationFiber R K e.hom he
  inv := genericFiberMapValuationFiber R K e.inv (by rw [← he, Iso.inv_hom_id_assoc])
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- Forward morphism of `genericFiberIsoOfIso`. -/
@[simp, grind =] theorem genericFiberIsoOfIso_hom (e : X₁ ≅ X) (he : e.hom ≫ f = f₁) :
    (genericFiberIsoOfIso R K e he).hom = genericFiberMapValuationFiber R K e.hom he := (rfl)

/-- Inverse morphism of `genericFiberIsoOfIso`. -/
@[simp, grind =] theorem genericFiberIsoOfIso_inv (e : X₁ ≅ X) (he : e.hom ≫ f = f₁) :
    (genericFiberIsoOfIso R K e he).inv =
      genericFiberMapValuationFiber R K e.inv (by rw [← he, Iso.inv_hom_id_assoc]) := (rfl)

/-- `genericFiberIsoOfIso` commutes with structure morphisms over `Spec (.of K)`. -/
@[reassoc, grind =] theorem genericFiberIsoOfIso_hom_comp_hom
    (e : X₁ ≅ X) (he : e.hom ≫ f = f₁) :
    (genericFiberIsoOfIso R K e he).hom ≫ (genericFiber R K f).hom =
      (genericFiber R K f₁).hom :=
  genericFiberMap_comp_hom R K e.hom he

/-- The inverse of `genericFiberIsoOfIso` commutes with structure morphisms over `Spec (.of K)`. -/
@[reassoc, grind =] theorem genericFiberIsoOfIso_inv_comp_hom
    (e : X₁ ≅ X) (he : e.hom ≫ f = f₁) :
    (genericFiberIsoOfIso R K e he).inv ≫ (genericFiber R K f₁).hom =
      (genericFiber R K f).hom :=
  genericFiberMap_comp_hom R K e.inv (by rw [← he, Iso.inv_hom_id_assoc])
end Iso
end GenericFiberFunctoriality

section SpecialFiberFunctoriality
variable (R : Type u) [CommRing R] [IsLocalRing R]

section Map
variable {X Y : Scheme.{u}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)}

/-- Base-change morphism `(specialFiber R f).left ⟶ (specialFiber R g).left` over `Spec (.of
(ResidueField R))` induced by an `R`-morphism `φ : X ⟶ Y` (`φ ≫ g = f`). -/
def specialFiberMap (φ : X ⟶ Y) (hφ : φ ≫ g = f) :
    (specialFiber R f).left ⟶ (specialFiber R g).left :=
  (isPullback_specialFiber R g).lift (specialFiberι R f ≫ φ) (specialFiber R f).hom
    (by rw [Category.assoc, hφ, specialFiberι_toBase])

/-- Explicit pullback-lift formula for `specialFiberMap`. -/
theorem specialFiberMap_def (φ : X ⟶ Y) (hφ : φ ≫ g = f) :
    specialFiberMap R φ hφ =
      (isPullback_specialFiber R g).lift (specialFiberι R f ≫ φ) (specialFiber R f).hom
        (by rw [Category.assoc, hφ, specialFiberι_toBase]) := (rfl)

/-- `specialFiberMap` commutes with `specialFiberι`. -/
@[reassoc (attr := simp), grind =] theorem specialFiberMap_comp_specialFiberι (φ : X ⟶ Y)
    (hφ : φ ≫ g = f) :
    specialFiberMap R φ hφ ≫ specialFiberι R g = specialFiberι R f ≫ φ :=
  (isPullback_specialFiber R g).lift_fst _ _ _

/-- `specialFiberMap` commutes with structure morphisms over `Spec (.of (ResidueField R))`. -/
@[reassoc, grind =] theorem specialFiberMap_comp_hom (φ : X ⟶ Y) (hφ : φ ≫ g = f) :
    specialFiberMap R φ hφ ≫ (specialFiber R g).hom = (specialFiber R f).hom :=
  (isPullback_specialFiber R g).lift_snd _ _ _

/-- Universal uniqueness characterization of `specialFiberMap`. -/
theorem eq_specialFiberMap_iff (φ : X ⟶ Y) (hφ : φ ≫ g = f)
    (ψ : (specialFiber R f).left ⟶ (specialFiber R g).left) :
    ψ = specialFiberMap R φ hφ ↔
      ψ ≫ specialFiberι R g = specialFiberι R f ≫ φ ∧
        ψ ≫ (specialFiber R g).hom = (specialFiber R f).hom := by
  refine ⟨fun h ↦ h ▸ ⟨specialFiberMap_comp_specialFiberι R φ hφ,
    specialFiberMap_comp_hom R φ hφ⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  exact (isPullback_specialFiber R g).hom_ext
    (by rw [h₁, specialFiberMap_comp_specialFiberι]) (by rw [h₂, specialFiberMap_comp_hom])

/-- Pushing `specialFiberSection` along `specialFiberMap` agrees with restricting `σ ≫ φ`. -/
@[reassoc (attr := simp), grind =] theorem specialFiberSection_comp_specialFiberMap
    (φ : X ⟶ Y) (hφ : φ ≫ g = f) (σ : Spec (.of R) ⟶ X)
    (hσ : σ ≫ f = 𝟙 (Spec (.of R))) :
    specialFiberSection R f σ hσ ≫ specialFiberMap R φ hφ =
      specialFiberSection R g (σ ≫ φ) (by rw [Category.assoc, hφ, hσ]) := by
  refine (isPullback_specialFiber R g).hom_ext ?_ ?_
  · rw [Category.assoc, specialFiberMap_comp_specialFiberι,
      specialFiberSection_comp_specialFiberι_assoc, specialFiberSection_comp_specialFiberι]
  · rw [Category.assoc, specialFiberMap_comp_hom, specialFiberSection_comp_hom,
      specialFiberSection_comp_hom]
end Map

/-- `specialFiberMap` preserves identity morphisms. -/
@[simp, grind =] theorem specialFiberMap_id {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
    (h : 𝟙 X ≫ f = f) :
    specialFiberMap R (𝟙 X) h = 𝟙 (specialFiber R f).left := by
  exact (isPullback_specialFiber R f).hom_ext
    (by rw [specialFiberMap_comp_specialFiberι, Category.comp_id, Category.id_comp])
    (by rw [specialFiberMap_comp_hom, Category.id_comp])

/-- Composing two `specialFiberMap` morphisms collapses to the `specialFiberMap` of `φ ≫ ψ`. -/
@[reassoc (attr := simp), grind =]
theorem specialFiberMap_comp {X Y Z : Scheme.{u}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)}
    {h : Z ⟶ Spec (.of R)} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (hφ : φ ≫ g = f) (hψ : ψ ≫ h = g) :
    specialFiberMap R φ hφ ≫ specialFiberMap R ψ hψ =
      specialFiberMap R (φ ≫ ψ) (by rw [Category.assoc, hψ, hφ]) := by
  apply (isPullback_specialFiber R h).hom_ext
  · rw [Category.assoc, specialFiberMap_comp_specialFiberι,
      specialFiberMap_comp_specialFiberι_assoc, specialFiberMap_comp_specialFiberι]
  · rw [Category.assoc, specialFiberMap_comp_hom, specialFiberMap_comp_hom,
      specialFiberMap_comp_hom]

section Iso
variable {X₁ X : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of R)} {f : X ⟶ Spec (.of R)}

/-- An `R`-isomorphism `e : X₁ ≅ X` (`e.hom ≫ f = f₁`) induces a canonical scheme
isomorphism `(specialFiber R f₁).left ≅ (specialFiber R f).left` over
`Spec (.of (ResidueField R))`. -/
def specialFiberIsoOfIso (e : X₁ ≅ X) (he : e.hom ≫ f = f₁) :
    (specialFiber R f₁).left ≅ (specialFiber R f).left where
  hom := specialFiberMap R e.hom he
  inv := specialFiberMap R e.inv (by rw [← he, Iso.inv_hom_id_assoc])
  hom_inv_id := by
    rw [specialFiberMap_comp]; simp only [Iso.hom_inv_id]; exact specialFiberMap_id R _
  inv_hom_id := by
    rw [specialFiberMap_comp]; simp only [Iso.inv_hom_id]; exact specialFiberMap_id R _

/-- Forward morphism of `specialFiberIsoOfIso`. -/
@[simp, grind =] theorem specialFiberIsoOfIso_hom (e : X₁ ≅ X) (he : e.hom ≫ f = f₁) :
    (specialFiberIsoOfIso R e he).hom = specialFiberMap R e.hom he := (rfl)

/-- Inverse morphism of `specialFiberIsoOfIso`. -/
@[simp, grind =] theorem specialFiberIsoOfIso_inv (e : X₁ ≅ X) (he : e.hom ≫ f = f₁) :
    (specialFiberIsoOfIso R e he).inv =
      specialFiberMap R e.inv (by rw [← he, Iso.inv_hom_id_assoc]) := (rfl)

/-- `specialFiberIsoOfIso` commutes with structure morphisms over `Spec (.of (ResidueField R))`. -/
@[reassoc, grind =] theorem specialFiberIsoOfIso_hom_comp_hom
    (e : X₁ ≅ X) (he : e.hom ≫ f = f₁) :
    (specialFiberIsoOfIso R e he).hom ≫ (specialFiber R f).hom = (specialFiber R f₁).hom :=
  specialFiberMap_comp_hom R e.hom he

/-- Inverse `specialFiberIsoOfIso` commutes with structure morphisms over `Spec (.of (ResidueField
R))`. -/
@[reassoc, grind =] theorem specialFiberIsoOfIso_inv_comp_hom
    (e : X₁ ≅ X) (he : e.hom ≫ f = f₁) :
    (specialFiberIsoOfIso R e he).inv ≫ (specialFiber R f₁).hom = (specialFiber R f).hom :=
  specialFiberMap_comp_hom R e.inv (by rw [← he, Iso.inv_hom_id_assoc])
end Iso
end SpecialFiberFunctoriality

/-- Along any scalar tower `R → K → L` of commutative rings, `genericFiberTowerIso R K L f`
carries the iterated scalar-extended section `(σ_K)_L` to `σ_L`. -/
@[reassoc, grind =] theorem genericFiberSection_comp_genericFiberTowerIso_hom
    (R K L : Type u) [CommRing R] [CommRing K] [CommRing L] [Algebra R K] [Algebra K L]
    [Algebra R L] [IsScalarTower R K L] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ f = 𝟙 (Spec (.of R)))
    (hσK : genericFiberSection R K f σ hσ ≫ (genericFiber R K f).hom = 𝟙 (Spec (.of K))) :
    genericFiberSection K L (genericFiber R K f).hom (genericFiberSection R K f σ hσ) hσK ≫
        (genericFiberTowerIso R K L f).hom =
      genericFiberSection R L f σ hσ := by
  apply (isPullback_genericFiber R L f).hom_ext
  · rw [Category.assoc, genericFiberTowerIso_hom_genericFiberι,
      genericFiberSection_comp_genericFiberι_assoc, genericFiberSection_comp_genericFiberι,
      genericFiberSection_comp_genericFiberι, ← Spec.map_comp_assoc]
    congr 2; ext r; exact (IsScalarTower.algebraMap_apply R K L r).symm
  · have hhom : (genericFiberTowerIso R K L f).hom ≫ (genericFiber R L f).hom =
        (genericFiber K L (genericFiber R K f).hom).hom := genericFiberTowerIso_hom_hom R K L f
    rw [Category.assoc, hhom, genericFiberSection_comp_hom, genericFiberSection_comp_hom]

section SeparatedUniqueness
variable (R K : Type u) [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- Over a valuation domain `R` with fraction field `K`, two morphisms
`σ₁, σ₂ : Spec (.of R) ⟶ X` having equal compositions with a separated morphism
`f : X ⟶ Y` and equal restrictions to `Spec (.of K)` are equal. -/
theorem eq_of_comp_eq_of_specMap_comp_eq_of_isSeparated {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsSeparated f] {σ₁ σ₂ : Spec (.of R) ⟶ X} (hf : σ₁ ≫ f = σ₂ ≫ f)
    (hK : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ σ₁ =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ σ₂) : σ₁ = σ₂ := by
  let S : ValuativeCommSq f :=
    { R := R, K := K, i₁ := Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ σ₁,
      i₂ := σ₁ ≫ f, commSq := ⟨rfl⟩ }
  have : Subsingleton S.commSq.LiftStruct := IsSeparated.valuativeCriterion f S
  exact congrArg CommSq.LiftStruct.l
    (Subsingleton.elim (⟨σ₁, rfl, rfl⟩ : S.commSq.LiftStruct) ⟨σ₂, hK.symm, hf.symm⟩)

/-- For a separated `R`-scheme over a valuation domain `R` with fraction field `K`, two integral
sections have equal generic-fiber restrictions if and only if they are equal. -/
@[simp, grind =]
theorem genericFiberSection_eq_iff {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsSeparated f]
    {σ₁ σ₂ : Spec (.of R) ⟶ X} (hσ₁ : σ₁ ≫ f = 𝟙 (Spec (.of R)))
    (hσ₂ : σ₂ ≫ f = 𝟙 (Spec (.of R))) :
    genericFiberSection R K f σ₁ hσ₁ = genericFiberSection R K f σ₂ hσ₂ ↔
      σ₁ = σ₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hι := congrArg (· ≫ genericFiberι R K f) h
  simp only [genericFiberSection_comp_genericFiberι] at hι
  exact eq_of_comp_eq_of_specMap_comp_eq_of_isSeparated R K f (hσ₁.trans hσ₂.symm) hι

/-- Generic-fiber section restriction is injective from integral sections to generic-fiber sections
for any separated morphism `f : X ⟶ Spec (.of R)` over a valuation domain `R`. -/
theorem genericFiberSection_injective {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsSeparated f] :
    Function.Injective (fun σ : {σ : Spec (.of R) ⟶ X // σ ≫ f = 𝟙 (Spec (.of R))} ↦
      (⟨genericFiberSection R K f σ.1 σ.2, genericFiberSection_comp_hom R K f σ.1 σ.2⟩ :
        {τ : Spec (.of K) ⟶ (genericFiber R K f).left //
          τ ≫ (genericFiber R K f).hom = 𝟙 (Spec (.of K))})) :=
  fun σ₁ σ₂ h ↦
    Subtype.ext ((genericFiberSection_eq_iff R K f σ₁.2 σ₂.2).mp (congrArg Subtype.val h))
end SeparatedUniqueness

/-! ### Valuative section equivalence and canonical specialization map -/

section ValuativeProper
variable (R K : Type u) [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K]

private lemma valuativeCriterion_of_isProper {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] :
    ValuativeCriterion f :=
  ValuativeCriterion.iff.mpr
    ⟨(UniversallyClosed.eq_valuativeCriterion ▸ (inferInstance : UniversallyClosed f)).1,
      IsSeparated.valuativeCriterion f⟩

section SingleProper
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f]

/-- Valuative section existence and uniqueness: for a proper morphism `f : X ⟶ Spec (.of R)` over
a valuation domain `R` with fraction field `K`, every `K`-point `g : Spec (.of K) ⟶ X` lying over
`Spec (.of K) ⟶ Spec (.of R)` extends uniquely to an integral section
`σ : Spec (.of R) ⟶ X`. -/
theorem existsUnique_section_of_isProper
    (g : Spec (.of K) ⟶ X) (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R K))) :
    ∃! σ : Spec (.of R) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ σ = g ∧
        σ ≫ f = 𝟙 (Spec (.of R)) := by
  let S : ValuativeCommSq f :=
    { R := R, K := K, i₁ := g, i₂ := 𝟙 (Spec (.of R)),
      commSq := ⟨by rw [hg, Category.comp_id]⟩ }
  obtain ⟨h⟩ := valuativeCriterion_of_isProper f S
  exact ⟨h.default.l, ⟨h.default.fac_left, h.default.fac_right⟩,
    fun σ hσ ↦ congrArg CommSq.LiftStruct.l (h.uniq ⟨σ, hσ.1, hσ.2⟩)⟩

/-- Unique integral section `Spec (.of R) ⟶ X` extending a `K`-point `g : Spec (.of K) ⟶ X` of a
proper morphism `f : X ⟶ Spec (.of R)` over a valuation domain `R`. -/
def extendGenericSection
    (g : Spec (.of K) ⟶ X) (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R K))) :
    Spec (.of R) ⟶ X :=
  (existsUnique_section_of_isProper R K f g hg).choose

/-- Explicit definition of `extendGenericSection` via `existsUnique_section_of_isProper`. -/
theorem extendGenericSection_def
    (g : Spec (.of K) ⟶ X) (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R K))) :
    extendGenericSection R K f g hg = (existsUnique_section_of_isProper R K f g hg).choose := (rfl)

/-- Restricting `extendGenericSection` along `Spec (.of K) ⟶ Spec (.of R)` recovers `g`. -/
@[reassoc (attr := simp), grind =] theorem specMap_comp_extendGenericSection
    (g : Spec (.of K) ⟶ X) (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R K))) :
    Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ extendGenericSection R K f g hg = g :=
  (existsUnique_section_of_isProper R K f g hg).choose_spec.1.1

/-- `extendGenericSection` is an integral section of `f`. -/
@[reassoc (attr := simp), grind =] theorem extendGenericSection_comp_f
    (g : Spec (.of K) ⟶ X) (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R K))) :
    extendGenericSection R K f g hg ≫ f = 𝟙 (Spec (.of R)) :=
  (existsUnique_section_of_isProper R K f g hg).choose_spec.1.2

/-- Uniqueness characterization of `extendGenericSection` by its generic restriction and section
property. -/
theorem eq_extendGenericSection_iff
    (g : Spec (.of K) ⟶ X) (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (σ : Spec (.of R) ⟶ X) :
    σ = extendGenericSection R K f g hg ↔
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ σ = g ∧ σ ≫ f = 𝟙 (Spec (.of R)) :=
  ⟨fun h ↦ h ▸ ⟨specMap_comp_extendGenericSection R K f g hg,
      extendGenericSection_comp_f R K f g hg⟩,
    fun hσ ↦ (existsUnique_section_of_isProper R K f g hg).choose_spec.2 σ hσ⟩

/-- Canonical bijection `X(R) ≃ X_K(K)` between integral sections of a proper morphism
`f : X ⟶ Spec (.of R)` over a valuation domain `R` and generic-fiber `K`-rational sections. -/
def sectionEquivGenericFiberSection :
    {σ : Spec (.of R) ⟶ X // σ ≫ f = 𝟙 (Spec (.of R))} ≃
      {τ : Spec (.of K) ⟶ (genericFiber R K f).left //
        τ ≫ (genericFiber R K f).hom = 𝟙 (Spec (.of K))} where
  toFun σ :=
    ⟨genericFiberSection R K f σ.1 σ.2, genericFiberSection_comp_hom R K f σ.1 σ.2⟩
  invFun τ :=
    ⟨extendGenericSection R K f (τ.1 ≫ genericFiberι R K f)
      (by rw [Category.assoc, genericFiberι_toBase, reassoc_of% τ.2]),
      extendGenericSection_comp_f R K f _ _⟩
  left_inv σ := Subtype.ext <| by dsimp only; symm; rw [eq_extendGenericSection_iff]; exact
    ⟨(genericFiberSection_comp_genericFiberι R K f σ.1 σ.2).symm, σ.2⟩
  right_inv τ := Subtype.ext <| by dsimp only; symm; rw [eq_genericFiberSection_iff]; exact
    ⟨(specMap_comp_extendGenericSection R K f _ _).symm, τ.2⟩

/-- Forward evaluation of `sectionEquivGenericFiberSection`. -/
@[grind =] theorem sectionEquivGenericFiberSection_apply
    (σ : {σ : Spec (.of R) ⟶ X // σ ≫ f = 𝟙 (Spec (.of R))}) :
    sectionEquivGenericFiberSection R K f σ =
      ⟨genericFiberSection R K f σ.1 σ.2,
        genericFiberSection_comp_hom R K f σ.1 σ.2⟩ := (rfl)

/-- Inverse evaluation of `sectionEquivGenericFiberSection`. -/
@[grind =] theorem sectionEquivGenericFiberSection_symm_apply
    (τ : {τ : Spec (.of K) ⟶ (genericFiber R K f).left //
      τ ≫ (genericFiber R K f).hom = 𝟙 (Spec (.of K))}) :
    (sectionEquivGenericFiberSection R K f).symm τ =
      ⟨extendGenericSection R K f (τ.1 ≫ genericFiberι R K f)
        (by rw [Category.assoc, genericFiberι_toBase, reassoc_of% τ.2]),
        extendGenericSection_comp_f R K f _ _⟩ := (rfl)

/-- Canonical valuative specialization (reduction) map `red_R : X_K(K) → X_k(k)` sending a
generic-fiber section of a proper `R`-scheme `f : X ⟶ Spec (.of R)` over a valuation domain `R` to
the special-fiber restriction of its unique integral lift. -/
def specializeSection
    (τ : {τ : Spec (.of K) ⟶ (genericFiber R K f).left //
      τ ≫ (genericFiber R K f).hom = 𝟙 (Spec (.of K))}) :
    {τ₀ : Spec (.of (ResidueField R)) ⟶ (specialFiber R f).left //
      τ₀ ≫ (specialFiber R f).hom = 𝟙 (Spec (.of (ResidueField R)))} :=
  let σ := (sectionEquivGenericFiberSection R K f).symm τ
  ⟨specialFiberSection R f σ.1 σ.2, specialFiberSection_comp_hom R f σ.1 σ.2⟩

/-- Explicit formula for `specializeSection` via `(sectionEquivGenericFiberSection R K f).symm`. -/
theorem specializeSection_def
    (τ : {τ : Spec (.of K) ⟶ (genericFiber R K f).left //
      τ ≫ (genericFiber R K f).hom = 𝟙 (Spec (.of K))}) :
    specializeSection R K f τ =
      ⟨specialFiberSection R f ((sectionEquivGenericFiberSection R K f).symm τ).1
        ((sectionEquivGenericFiberSection R K f).symm τ).2,
        specialFiberSection_comp_hom R f _ _⟩ := (rfl)

/-- Valuative specialization sends the generic-fiber restriction of any integral section `σ` to its
special-fiber restriction `σ_k`. -/
@[simp, grind =]
theorem specializeSection_genericFiberSection (σ : Spec (.of R) ⟶ X)
    (hσ : σ ≫ f = 𝟙 (Spec (.of R)))
    (hτ : genericFiberSection R K f σ hσ ≫ (genericFiber R K f).hom = 𝟙 (Spec (.of K))) :
    specializeSection R K f ⟨genericFiberSection R K f σ hσ, hτ⟩ =
      ⟨specialFiberSection R f σ hσ, specialFiberSection_comp_hom R f σ hσ⟩ := by
  have hsymm :
      (sectionEquivGenericFiberSection R K f).symm
        ⟨genericFiberSection R K f σ hσ, hτ⟩ = ⟨σ, hσ⟩ :=
    (sectionEquivGenericFiberSection R K f).symm_apply_eq.mpr
      (sectionEquivGenericFiberSection_apply R K f ⟨σ, hσ⟩).symm
  apply Subtype.ext; rw [specializeSection_def]
  exact (isPullback_specialFiber R f).hom_ext
    (by rw [specialFiberSection_comp_specialFiberι, specialFiberSection_comp_specialFiberι,
      congrArg Subtype.val hsymm]) (by rw [specialFiberSection_comp_hom,
      specialFiberSection_comp_hom])

/-- Zariski topological specialization: for every generic-fiber section `τ ∈ X_K(K)` of a proper
morphism `f : X ⟶ Spec (.of R)` over a valuation domain `R`, `genericFiberι R K f (τ ptK)`
specializes in `X` to `specialFiberι R f (specializeSection R K f τ ptk)`. -/
theorem specializes_genericFiberι_specializeSection
    (τ : {τ : Spec (.of K) ⟶ (genericFiber R K f).left //
      τ ≫ (genericFiber R K f).hom = 𝟙 (Spec (.of K))})
    (ptK : Spec (.of K)) (ptk : Spec (.of (ResidueField R))) :
    genericFiberι R K f (τ.1 ptK) ⤳
      specialFiberι R f ((specializeSection R K f τ).1 ptk) := by
  obtain ⟨σ, rfl⟩ := (sectionEquivGenericFiberSection R K f).surjective τ
  rw [sectionEquivGenericFiberSection_apply, specializeSection_genericFiberSection]
  exact specializes_genericFiberι_genericFiberSection_specialFiberSection R K f σ.1 σ.2 ptK ptk
end SingleProper

section ProperNaturality
variable {X Y : Scheme.{u}} {f : X ⟶ Spec (.of R)} {g : Y ⟶ Spec (.of R)}
  [IsProper f] [IsProper g]

/-- Naturality of `extendGenericSection` along a morphism `φ : X ⟶ Y` between proper
`R`-schemes. -/
@[reassoc] theorem extendGenericSection_comp_of_isProper (φ : X ⟶ Y) (hφ : φ ≫ g = f)
    (xK : Spec (.of K) ⟶ X) (hxK : xK ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R K))) :
    extendGenericSection R K f xK hxK ≫ φ =
      extendGenericSection R K g (xK ≫ φ) (by rw [Category.assoc, hφ, hxK]) := by
  exact (eq_extendGenericSection_iff R K g _ _ _).mpr
    ⟨by rw [specMap_comp_extendGenericSection_assoc],
      by rw [Category.assoc, hφ, extendGenericSection_comp_f]⟩

/-- Naturality of valuative specialization along an `R`-morphism `φ : X ⟶ Y` between proper
`R`-schemes: `φ_k ∘ red_R(τ) = red_R(φ_K ∘ τ)`. -/
theorem specializeSection_comp_specialFiberMap (φ : X ⟶ Y) (hφ : φ ≫ g = f)
    (τ : {τ : Spec (.of K) ⟶ (genericFiber R K f).left //
      τ ≫ (genericFiber R K f).hom = 𝟙 (Spec (.of K))}) :
    (specializeSection R K f τ).1 ≫ specialFiberMap R φ hφ =
      (specializeSection R K g ⟨τ.1 ≫ genericFiberMapValuationFiber R K φ hφ,
        by rw [Category.assoc, genericFiberMap_comp_hom, τ.2]⟩).1 := by
  obtain ⟨σ, rfl⟩ := (sectionEquivGenericFiberSection R K f).surjective τ
  have hmap :
      (⟨(sectionEquivGenericFiberSection R K f σ).1 ≫ genericFiberMapValuationFiber R K φ hφ,
          by rw [Category.assoc, genericFiberMap_comp_hom,
            (sectionEquivGenericFiberSection R K f σ).2]⟩ :
        {τ' : Spec (.of K) ⟶ (genericFiber R K g).left //
          τ' ≫ (genericFiber R K g).hom = 𝟙 (Spec (.of K))}) =
      ⟨genericFiberSection R K g (σ.1 ≫ φ) (by rw [Category.assoc, hφ, σ.2]),
        genericFiberSection_comp_hom R K g (σ.1 ≫ φ) _⟩ := by
    apply Subtype.ext
    change (sectionEquivGenericFiberSection R K f σ).1 ≫ genericFiberMapValuationFiber R K φ hφ = _
    rw [sectionEquivGenericFiberSection_apply, genericFiberSection_comp_genericFiberMap]
  rw [hmap, sectionEquivGenericFiberSection_apply, specializeSection_genericFiberSection,
    specializeSection_genericFiberSection, specialFiberSection_comp_specialFiberMap]
end ProperNaturality
end ValuativeProper

namespace Model
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}

/-- On any discrete valuation ring model `M : Model R K C toK`, transporting `genericFiberSection R
K M.toBase` along `M.genericFiberIso` agrees with `M.genericSection`. -/
@[reassoc (attr := simp), grind =] theorem genericFiberSection_comp_genericFiberIso
    (M : Model R K C toK) (s : Spec (.of R) ⟶ M.total)
    (hs : s ≫ M.toBase = 𝟙 (Spec (.of R))) :
    genericFiberSection R K M.toBase s hs ≫ M.genericFiberIso.hom.left =
      M.genericSection s hs := by
  have hw : M.genericFiberIso.hom.left ≫ toK = (genericFiber R K M.toBase).hom :=
    M.genericFiberIso.hom.w
  exact M.isPullback_genericι.hom_ext
    (by rw [Category.assoc, M.genericFiberIso_hom_left_genericι,
      genericFiberSection_comp_genericFiberι, M.genericSection_genericι])
    (by rw [Category.assoc, hw, genericFiberSection_comp_hom, M.genericSection_toK])

/-- Equivalence `M_K(K) ≃ C(K)` of `K`-rational sections induced by `M.genericFiberIso`. -/
def genericFiberSectionEquiv (M : Model R K C toK) :
    {τ : Spec (.of K) ⟶ (genericFiber R K M.toBase).left //
        τ ≫ (genericFiber R K M.toBase).hom = 𝟙 (Spec (.of K))} ≃
      {p : Spec (.of K) ⟶ C // p ≫ toK = 𝟙 (Spec (.of K))} where
  toFun τ := ⟨τ.1 ≫ M.genericFiberIso.hom.left,
    by simpa using (τ.1 ≫= M.genericFiberIso.hom.w).trans τ.2⟩
  invFun p := ⟨p.1 ≫ M.genericFiberIso.inv.left,
    by simpa using (p.1 ≫= M.genericFiberIso.inv.w).trans p.2⟩
  left_inv _ := Subtype.ext (by simp); right_inv _ := Subtype.ext (by simp)

/-- Forward evaluation of `Model.genericFiberSectionEquiv`. -/
@[grind =] theorem genericFiberSectionEquiv_apply (M : Model R K C toK)
    (τ : {τ : Spec (.of K) ⟶ (genericFiber R K M.toBase).left //
      τ ≫ (genericFiber R K M.toBase).hom = 𝟙 (Spec (.of K))}) :
    (genericFiberSectionEquiv M τ).1 = τ.1 ≫ M.genericFiberIso.hom.left := (rfl)

/-- Inverse evaluation of `Model.genericFiberSectionEquiv`. -/
@[grind =] theorem genericFiberSectionEquiv_symm_apply (M : Model R K C toK)
    (p : {p : Spec (.of K) ⟶ C // p ≫ toK = 𝟙 (Spec (.of K))}) :
    (genericFiberSectionEquiv M).symm p =
      ⟨p.1 ≫ M.genericFiberIso.inv.left,
        by simpa using (p.1 ≫= M.genericFiberIso.inv.w).trans p.2⟩ := (rfl)

/-- On a proper discrete valuation ring model `M`, composing `sectionEquivGenericFiberSection` with
`genericFiberSectionEquiv M` equals `M.sectionEquiv`. -/
@[simp, grind =] theorem sectionEquivGenericFiberSection_trans_genericFiberSectionEquiv
    (M : Model R K C toK) [M.IsProper] :
    (sectionEquivGenericFiberSection R K M.toBase).trans (genericFiberSectionEquiv M) =
      M.sectionEquiv := by
  ext s : 2
  simpa only [Equiv.trans_apply, M.sectionEquiv_apply, sectionEquivGenericFiberSection_apply,
    genericFiberSectionEquiv_apply] using genericFiberSection_comp_genericFiberIso M s.1 s.2

/-- On a proper discrete valuation ring model `M`, `M.extendSection` coincides with
`extendGenericSection` applied to `p ≫ M.genericι`. -/
theorem extendSection_eq_extendGenericSection (M : Model R K C toK) [M.IsProper]
    (p : Spec (.of K) ⟶ C) (hp : p ≫ toK = 𝟙 (Spec (.of K))) :
    M.extendSection p hp =
      extendGenericSection R K M.toBase (p ≫ M.genericι)
        (by rw [Category.assoc, M.genericι_toBase, reassoc_of% hp]) := by
  exact (eq_extendGenericSection_iff R K M.toBase _ _ _).mpr
    ⟨M.specMap_extendSection p hp, M.extendSection_toBase p hp⟩
end Model

/-! ### Projective and affine line specialization witnesses -/

private lemma nontrivial_of_schemeIso {X Y : Scheme.{u}} (e : X ≅ Y) [Nontrivial Y] :
    Nontrivial X :=
  e.hom.homeomorph.toEquiv.nontrivial

namespace projectiveLine

open TauCeti.AlgebraicGeometry.projectiveLine

section GeneralRing
variable (R : Type u) [CommRing R]

/-- Zero section `[1 : 0] : Spec (.of R) ⟶ projectiveLine R`, evaluating `Polynomial.X` at `0` on
`D₊(X₀)`. -/
def zeroSection : Spec (.of R) ⟶ projectiveLine R :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id R) 0)) ≫
    polynomialChartι R 0

/-- Explicit chart-evaluation formula for `projectiveLine.zeroSection`. -/
theorem zeroSection_def :
    zeroSection R = Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id R) 0)) ≫
      polynomialChartι R 0 := (rfl)

/-- `zeroSection R` is an integral section of `projectiveLine R ↘ Spec (.of R)`. -/
@[simp, reassoc, grind =] theorem zeroSection_over :
    zeroSection R ≫ (projectiveLine R ↘ Spec (.of R)) = 𝟙 (Spec (.of R)) := by
  rw [zeroSection_def, Category.assoc, polynomialChartι_over, ← Spec.map_comp,
    ← Spec.map_id (.of R)]; congr 1; ext c; simp

/-- Every point in the image of `zeroSection R` belongs to `D₊(X₀)`. -/
theorem zeroSection_mem_range_polynomialChartι (x : Spec (.of R)) :
    zeroSection R x ∈ Set.range (polynomialChartι R 0) :=
  ⟨Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id R) 0)) x, rfl⟩

/-- `zeroSection R` and `infinitySection R` have disjoint point images on `projectiveLine R`. -/
theorem zeroSection_ne_infinitySection_apply (x y : Spec (.of R)) :
    zeroSection R x ≠ infinitySection R y :=
  fun h ↦ infinitySection_notMem_range_polynomialChartι R y
    (h ▸ zeroSection_mem_range_polynomialChartι R x)

/-- Over any nontrivial commutative ring `R`, `projectiveLine R` is nontrivial. -/
scoped instance instNontrivial [Nontrivial R] :
    Nontrivial (projectiveLine R) := by
  obtain ⟨x⟩ : Nonempty (Spec (.of R)) := inferInstanceAs (Nonempty (PrimeSpectrum R))
  exact ⟨zeroSection R x, infinitySection R x, zeroSection_ne_infinitySection_apply R x x⟩

/-- Over any nontrivial commutative ring `R`, `zeroSection R` and `infinitySection R` are distinct
morphisms. -/
theorem zeroSection_ne_infinitySection [Nontrivial R] : zeroSection R ≠ infinitySection R := by
  obtain ⟨x⟩ : Nonempty (Spec (.of R)) := inferInstanceAs (Nonempty (PrimeSpectrum R))
  exact fun h ↦ zeroSection_ne_infinitySection_apply R x x (congrArg (fun φ ↦ φ x) h)

/-- Canonical scheme isomorphism `(genericFiber R S (projectiveLine R ↘ Spec (.of R))).left ≅
projectiveLine S` for any commutative `R`-algebra `S`. -/
def genericFiberIso (S : Type u) [CommRing S] [Algebra R S] :
    (genericFiber R S (projectiveLine R ↘ Spec (.of R))).left ≅ projectiveLine S :=
  (isPullback_genericFiber R S (projectiveLine R ↘ Spec (.of R))).isoIsPullback
    (projectiveLine R) (Spec (.of S)) (isPullback_baseChangeProjection R S)

/-- Explicit pullback-comparison formula for `projectiveLine.genericFiberIso`. -/
theorem genericFiberIso_def (S : Type u) [CommRing S] [Algebra R S] :
    genericFiberIso R S = (isPullback_genericFiber R S
      (projectiveLine R ↘ Spec (.of R))).isoIsPullback (projectiveLine R) (Spec (.of S))
        (isPullback_baseChangeProjection R S) := (rfl)

/-- Composing `(genericFiberIso R S).hom` with `baseChangeProjection R S` recovers the
scalar-extended fiber projection `genericFiberι`. -/
@[reassoc (attr := simp), grind =] theorem genericFiberIso_hom_baseChangeProjection
    (S : Type u) [CommRing S] [Algebra R S] :
    (genericFiberIso R S).hom ≫ baseChangeProjection R S =
      genericFiberι R S (projectiveLine R ↘ Spec (.of R)) :=
  (isPullback_genericFiber R S _).isoIsPullback_hom_fst _ _ (isPullback_baseChangeProjection R S)

/-- `(genericFiberIso R S).hom` commutes with the structure morphisms over `Spec (.of S)`. -/
@[simp, reassoc, grind =] theorem genericFiberIso_hom_over
    (S : Type u) [CommRing S] [Algebra R S] :
    (genericFiberIso R S).hom ≫ (projectiveLine S ↘ Spec (.of S)) =
      (genericFiber R S (projectiveLine R ↘ Spec (.of R))).hom :=
  (isPullback_genericFiber R S _).isoIsPullback_hom_snd _ _ (isPullback_baseChangeProjection R S)

/-- Composing `(genericFiberIso R S).inv` with `genericFiberι` recovers
`baseChangeProjection R S`. -/
@[reassoc (attr := simp), grind =] theorem genericFiberIso_inv_genericFiberι
    (S : Type u) [CommRing S] [Algebra R S] :
    (genericFiberIso R S).inv ≫ genericFiberι R S (projectiveLine R ↘ Spec (.of R)) =
      baseChangeProjection R S :=
  (isPullback_genericFiber R S _).isoIsPullback_inv_fst _ _ (isPullback_baseChangeProjection R S)

/-- `(genericFiberIso R S).inv` commutes with the structure morphisms over `Spec (.of S)`. -/
@[reassoc, grind =] theorem genericFiberIso_inv_hom (S : Type u) [CommRing S] [Algebra R S] :
    (genericFiberIso R S).inv ≫ (genericFiber R S (projectiveLine R ↘ Spec (.of R))).hom =
      (projectiveLine S ↘ Spec (.of S)) :=
  (isPullback_genericFiber R S _).isoIsPullback_inv_snd _ _ (isPullback_baseChangeProjection R S)

/-- Simp-normal form of `genericFiberIso_inv_hom` via `genericFiber_hom`. -/
@[reassoc (attr := simp), grind =] theorem genericFiberIso_inv_snd
    (S : Type u) [CommRing S] [Algebra R S] :
    (genericFiberIso R S).inv ≫ pullback.snd (projectiveLine R ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) = (projectiveLine S ↘ Spec (.of S)) :=
  genericFiberIso_inv_hom R S

/-- Over any nontrivial commutative `R`-algebra `S`, the scalar-extended fiber of `projectiveLine R`
along `R → S` is nontrivial. -/
scoped instance instNontrivialGenericFiber (S : Type u) [CommRing S]
    [Nontrivial S] [Algebra R S] :
    Nontrivial (genericFiber R S (projectiveLine R ↘ Spec (.of R))).left :=
  nontrivial_of_schemeIso (genericFiberIso R S)

/-- Canonical scheme isomorphism `(specialFiber R (projectiveLine R ↘ Spec (.of R))).left ≅
projectiveLine (ResidueField R)` over any local ring `R`. -/
def specialFiberIso [IsLocalRing R] :
    (specialFiber R (projectiveLine R ↘ Spec (.of R))).left ≅ projectiveLine (ResidueField R) :=
  (isPullback_specialFiber R (projectiveLine R ↘ Spec (.of R))).isoIsPullback
    (projectiveLine R) (Spec (.of (ResidueField R)))
    (isPullback_baseChangeProjection R (ResidueField R))

/-- Explicit pullback-comparison formula for `projectiveLine.specialFiberIso`. -/
theorem specialFiberIso_def [IsLocalRing R] :
    specialFiberIso R = (isPullback_specialFiber R
      (projectiveLine R ↘ Spec (.of R))).isoIsPullback (projectiveLine R)
        (Spec (.of (ResidueField R))) (isPullback_baseChangeProjection R (ResidueField R)) := (rfl)

/-- Composing `(specialFiberIso R).hom` with `baseChangeProjection R (ResidueField R)` recovers
the special-fiber projection `specialFiberι`. -/
@[reassoc (attr := simp), grind =] theorem specialFiberIso_hom_baseChangeProjection
    [IsLocalRing R] : (specialFiberIso R).hom ≫ baseChangeProjection R (ResidueField R) =
      specialFiberι R (projectiveLine R ↘ Spec (.of R)) :=
  (isPullback_specialFiber R _).isoIsPullback_hom_fst _ _
    (isPullback_baseChangeProjection R (ResidueField R))

/-- `(specialFiberIso R).hom` commutes with the structure morphisms over
`Spec (.of (ResidueField R))`. -/
@[reassoc (attr := simp), grind =] theorem specialFiberIso_hom_over [IsLocalRing R] :
    (specialFiberIso R).hom ≫ (projectiveLine (ResidueField R) ↘ Spec (.of (ResidueField R))) =
      (specialFiber R (projectiveLine R ↘ Spec (.of R))).hom :=
  (isPullback_specialFiber R _).isoIsPullback_hom_snd _ _
    (isPullback_baseChangeProjection R (ResidueField R))

/-- Composing `(specialFiberIso R).inv` with `specialFiberι` recovers
`baseChangeProjection R (ResidueField R)`. -/
@[reassoc (attr := simp), grind =] theorem specialFiberIso_inv_specialFiberι [IsLocalRing R] :
    (specialFiberIso R).inv ≫ specialFiberι R (projectiveLine R ↘ Spec (.of R)) =
      baseChangeProjection R (ResidueField R) :=
  (isPullback_specialFiber R _).isoIsPullback_inv_fst _ _
    (isPullback_baseChangeProjection R (ResidueField R))

/-- `(specialFiberIso R).inv` commutes with the structure morphisms over
`Spec (.of (ResidueField R))`. -/
@[reassoc, grind =] theorem specialFiberIso_inv_hom [IsLocalRing R] :
    (specialFiberIso R).inv ≫ (specialFiber R (projectiveLine R ↘ Spec (.of R))).hom =
      (projectiveLine (ResidueField R) ↘ Spec (.of (ResidueField R))) :=
  (isPullback_specialFiber R _).isoIsPullback_inv_snd _ _
    (isPullback_baseChangeProjection R (ResidueField R))

/-- Over any local ring `R`, the special fiber of `projectiveLine R` is nontrivial. -/
scoped instance instNontrivialSpecialFiber [IsLocalRing R] :
    Nontrivial (specialFiber R (projectiveLine R ↘ Spec (.of R))).left :=
  nontrivial_of_schemeIso (specialFiberIso R)
end GeneralRing

section ValuationRingWitnesses
variable (R K : Type u) [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- On `projectiveLine R` over a valuation domain `R` with fraction field `K`, `[1 : 0]` and `[0 :
1]` restrict to distinct `K`-rational sections on the generic fiber. -/
theorem genericFiberSection_zeroSection_ne_infinitySection :
    genericFiberSection R K (projectiveLine R ↘ Spec (.of R)) (zeroSection R)
        (zeroSection_over R) ≠
      genericFiberSection R K (projectiveLine R ↘ Spec (.of R)) (infinitySection R)
        (infinitySection_over R) := by
  rw [Ne, genericFiberSection_eq_iff]; exact zeroSection_ne_infinitySection R

/-- On `projectiveLine R` over a valuation domain `R` with fraction field `K`, the generic-fiber
restrictions of `[1 : 0]` and `[0 : 1]` specialize under `specializeSection` to distinct
`k`-rational sections on the special fiber. -/
theorem specializeSection_zeroSection_ne_infinitySection :
    specializeSection R K (projectiveLine R ↘ Spec (.of R))
        ⟨genericFiberSection R K (projectiveLine R ↘ Spec (.of R)) (zeroSection R)
          (zeroSection_over R), genericFiberSection_comp_hom R K _ _ _⟩ ≠
      specializeSection R K (projectiveLine R ↘ Spec (.of R))
        ⟨genericFiberSection R K (projectiveLine R ↘ Spec (.of R)) (infinitySection R)
          (infinitySection_over R), genericFiberSection_comp_hom R K _ _ _⟩ := by
  intro h
  have hval := congrArg
    (fun τ₀ ↦ τ₀.1 ≫ specialFiberι R (projectiveLine R ↘ Spec (.of R))) h
  simp only [specializeSection_genericFiberSection, specialFiberSection_comp_specialFiberι] at hval
  obtain ⟨ptk⟩ : Nonempty (Spec (.of (ResidueField R))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (ResidueField R)))
  exact zeroSection_ne_infinitySection_apply R _ _
    (by simpa only [Scheme.Hom.comp_apply] using congrArg (fun φ ↦ φ ptk) hval)

/-- Concrete instantiation of the projective-line specialization witness over `F⟦X⟧` for any
field `F`. -/
theorem powerSeries_nontrivial_and_distinct_specializations (F : Type u) [Field F] :
    let K := FractionRing F⟦X⟧; let f := projectiveLine F⟦X⟧ ↘ Spec (.of F⟦X⟧)
    Nontrivial (projectiveLine F⟦X⟧) ∧ Nontrivial (genericFiber F⟦X⟧ K f).left ∧
      Nontrivial (specialFiber F⟦X⟧ f).left ∧
      genericFiberSection F⟦X⟧ K f (zeroSection F⟦X⟧) (zeroSection_over F⟦X⟧) ≠
        genericFiberSection F⟦X⟧ K f (infinitySection F⟦X⟧)
          (infinitySection_over F⟦X⟧) ∧
      specializeSection F⟦X⟧ K f ⟨genericFiberSection F⟦X⟧ K f (zeroSection F⟦X⟧)
          (zeroSection_over F⟦X⟧), genericFiberSection_comp_hom F⟦X⟧ K _ _ _⟩ ≠
        specializeSection F⟦X⟧ K f
          ⟨genericFiberSection F⟦X⟧ K f (infinitySection F⟦X⟧)
            (infinitySection_over F⟦X⟧),
            genericFiberSection_comp_hom F⟦X⟧ K _ _ _⟩ :=
  ⟨inferInstance, inferInstance, inferInstance,
    genericFiberSection_zeroSection_ne_infinitySection F⟦X⟧ (FractionRing F⟦X⟧),
    specializeSection_zeroSection_ne_infinitySection F⟦X⟧ (FractionRing F⟦X⟧)⟩
end ValuationRingWitnesses
end projectiveLine

section AffineLineWitnesses

section FieldFiber
variable (R K : Type u) [CommRing R] [Field K] [Algebra R K]

/-- The `K`-rational section `τ_{π⁻¹}` of the generic fiber of `Spec (.of R[X])` over
`Spec (.of R)` sending `Polynomial.X` to `(algebraMap R K π)⁻¹`. -/
def affineLineInvSection (π : R) :
    Spec (.of K) ⟶ (genericFiber R K (Spec.map (CommRingCat.ofHom (algebraMap R R[X])))).left :=
  (isPullback_genericFiber R K (Spec.map (CommRingCat.ofHom (algebraMap R R[X])))).lift
    (Spec.map (CommRingCat.ofHom
      (Polynomial.eval₂RingHom (algebraMap R K) (algebraMap R K π)⁻¹)))
    (𝟙 (Spec (.of K))) (by rw [← Spec.map_comp, Category.id_comp]; congr 1; ext r; simp)

/-- Explicit pullback-lift formula for `affineLineInvSection`. -/
theorem affineLineInvSection_def (π : R) :
    affineLineInvSection R K π =
      (isPullback_genericFiber R K (Spec.map (CommRingCat.ofHom (algebraMap R R[X])))).lift
        (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap R K)
          (algebraMap R K π)⁻¹))) (𝟙 (Spec (.of K)))
        (by rw [← Spec.map_comp, Category.id_comp]; congr 1; ext r; simp) := (rfl)

/-- First projection of `affineLineInvSection` onto `Spec (.of R[X])`. -/
@[reassoc, grind =] theorem affineLineInvSection_comp_genericFiberι (π : R) :
    affineLineInvSection R K π ≫
        genericFiberι R K (Spec.map (CommRingCat.ofHom (algebraMap R R[X]))) =
      Spec.map (CommRingCat.ofHom
        (Polynomial.eval₂RingHom (algebraMap R K) (algebraMap R K π)⁻¹)) :=
  (isPullback_genericFiber R K (Spec.map (CommRingCat.ofHom (algebraMap R R[X])))).lift_fst _ _ _

/-- Simp-normal form of `affineLineInvSection_comp_genericFiberι`. -/
@[reassoc (attr := simp), grind =] theorem affineLineInvSection_comp_fst (π : R) :
    affineLineInvSection R K π ≫
        pullback.fst (Spec.map (CommRingCat.ofHom Polynomial.C))
          (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
      Spec.map (CommRingCat.ofHom
        (Polynomial.eval₂RingHom (algebraMap R K) (algebraMap R K π)⁻¹)) := by
  simpa only [Polynomial.algebraMap_eq] using affineLineInvSection_comp_genericFiberι R K π

/-- `affineLineInvSection` is a `K`-rational section of the generic fiber of the affine line. -/
@[reassoc, grind =] theorem affineLineInvSection_comp_hom (π : R) :
    affineLineInvSection R K π ≫ (genericFiber R K
      (Spec.map (CommRingCat.ofHom (algebraMap R R[X])))).hom = 𝟙 (Spec (.of K)) :=
  (isPullback_genericFiber R K (Spec.map (CommRingCat.ofHom (algebraMap R R[X])))).lift_snd _ _ _
end FieldFiber

section ValuationAffine
variable (R K : Type u) [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- Generic-fiber section restriction on `Spec (.of R[X])` over a valuation domain `R` with fraction
field `K` is injective because the affine structure morphism is separated. -/
theorem affineLine_genericFiberSection_injective :
    Function.Injective (fun σ : {σ : Spec (.of R) ⟶ Spec (.of R[X]) //
        σ ≫ Spec.map (CommRingCat.ofHom (algebraMap R R[X])) = 𝟙 (Spec (.of R))} ↦
      genericFiberSection R K (Spec.map (CommRingCat.ofHom (algebraMap R R[X]))) σ.1 σ.2) :=
  fun _ _ h ↦ Subtype.ext ((genericFiberSection_eq_iff R K _ _ _).mp h)

/-- Over a valuation domain `R` with fraction field `K` and any nonzero `π ∈ maximalIdeal R`,
`affineLineInvSection R K π` admits no integral lift in `Spec (.of R[X])`. -/
theorem affineLineInvSection_notMem_range_genericFiberSection
    {π : R} (hπ : π ∈ maximalIdeal R) (hπ0 : π ≠ 0) :
    affineLineInvSection R K π ∉
      Set.range (fun σ : {σ : Spec (.of R) ⟶ Spec (.of R[X]) //
          σ ≫ Spec.map (CommRingCat.ofHom (algebraMap R R[X])) = 𝟙 (Spec (.of R))} ↦
        genericFiberSection R K (Spec.map (CommRingCat.ofHom (algebraMap R R[X]))) σ.1 σ.2) := by
  rintro ⟨σ, hσ⟩
  have hι := congrArg
    (· ≫ genericFiberι R K (Spec.map (CommRingCat.ofHom (algebraMap R R[X])))) hσ
  simp only [genericFiberSection_comp_genericFiberι,
    affineLineInvSection_comp_genericFiberι] at hι
  have hspec : Spec.map (Spec.preimage σ.1 ≫ CommRingCat.ofHom (algebraMap R K)) = Spec.map
      (CommRingCat.ofHom
        (Polynomial.eval₂RingHom (algebraMap R K) (algebraMap R K π)⁻¹)) := by
    rw [Spec.map_comp, Spec.map_preimage]; exact hι
  have hring := congrArg Spec.preimage hspec; rw [Spec.preimage_map, Spec.preimage_map] at hring
  let r : R := (Spec.preimage σ.1).hom Polynomial.X
  have hr : algebraMap R K r = (algebraMap R K π)⁻¹ := by
    simpa [r] using congrArg (fun φ : CommRingCat.of R[X] ⟶ .of K ↦ φ.hom Polynomial.X) hring
  have hπK : algebraMap R K π ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hπ0
  have hπr : π * r = 1 :=
    IsFractionRing.injective R K (by rw [map_mul, map_one, hr, mul_inv_cancel₀ hπK])
  exact (mem_maximalIdeal (R := R) _).mp hπ ⟨⟨π, r, hπr, mul_comm π r ▸ hπr⟩, rfl⟩
end ValuationAffine

/-- Concrete instantiation on the affine line over `F⟦X⟧` at the uniformizer
`π = PowerSeries.X` for any field `F` and fraction field `K` of `F⟦X⟧`: generic-fiber section
restriction is injective, yet `affineLineInvSection F⟦X⟧ K PowerSeries.X` lies outside the range
of integral sections. -/
theorem affineLineInvSection_powerSeries_X_notMem_range (F : Type u) [Field F]
    (K : Type u) [Field K] [Algebra F⟦X⟧ K] [IsFractionRing F⟦X⟧ K] :
    let f := Spec.map (CommRingCat.ofHom (algebraMap F⟦X⟧ F⟦X⟧[X]))
    Function.Injective (fun σ : {σ : Spec (.of F⟦X⟧) ⟶ Spec (.of F⟦X⟧[X]) //
        σ ≫ f = 𝟙 (Spec (.of F⟦X⟧))} ↦ genericFiberSection F⟦X⟧ K f σ.1 σ.2) ∧
      affineLineInvSection F⟦X⟧ K PowerSeries.X ∉
        Set.range (fun σ : {σ : Spec (.of F⟦X⟧) ⟶ Spec (.of F⟦X⟧[X]) //
          σ ≫ f = 𝟙 (Spec (.of F⟦X⟧))} ↦
            genericFiberSection F⟦X⟧ K f σ.1 σ.2) := by
  have hX_mem : (PowerSeries.X : F⟦X⟧) ∈ maximalIdeal F⟦X⟧ := by
    rw [PowerSeries.maximalIdeal_eq_span_X]; exact Ideal.subset_span (Set.mem_singleton _)
  exact ⟨affineLine_genericFiberSection_injective F⟦X⟧ K,
    affineLineInvSection_notMem_range_genericFiberSection F⟦X⟧ K hX_mem PowerSeries.X_ne_zero⟩
end AffineLineWitnesses
end PaperLib.AlgebraicGeometry
