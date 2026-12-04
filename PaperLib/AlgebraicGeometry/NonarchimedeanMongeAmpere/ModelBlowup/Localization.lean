module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.SubringGluing

import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Generic-Fiber Localization and Flatness on Proper Flat Models

Establishes that for a proper flat model `(𝒳, j)` of `X` over `Spec K°` and a pseudo-uniformizer
`ϖ ∈ K°`, the pullback `j.app 𝒰 : Γ(𝒳, 𝒰) ⟶ Γ(X, j ⁻¹ᵁ 𝒰)` on any affine open `𝒰 ⊆ 𝒳` is an
injective away-localization at the restriction of `ϖ` to `𝒰`, and `modelUniformizer 𝒳 ϖ 𝒰` is
regular on `Γ(𝒳, 𝒰)`.

## Main declarations

- `AlgebraicGeometry.modelUniformizerTop`, `modelUniformizer`, `map_modelUniformizerTop`,
  `modelUniformizer_top`, `modelUniformizer_res`: pullback of `ϖ ∈ K°` to sections on `𝒳`.
- `AlgebraicGeometry.evalNorm_pow`, `isOpenImmersion_of_isProperFlatModel`,
  `opensRange_specValuationSubringMap`, `opensRange_model_genericFiber`: basic open description of
  the generic fiber.
- `AlgebraicGeometry.app_modelUniformizer`, `evalNorm_modelUniformizer`,
  `image_preimage_model_eq_basicOpen`, `isAffineOpen_preimage_model`: affine preimages and norm
  evaluation of the model uniformizer.
- `AlgebraicGeometry.isLocalization_away_model_app`, `isSMulRegular_modelUniformizer`,
  `injective_model_app`, `exists_mul_pow_eq_model_app`: away-localization, regularity, and
  denominator clearing on affine opens of `𝒳`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

/-! ### Section 1: Generic-Fiber Localization and Flatness on a Proper Flat Model -/

section GenericFiberLocalization

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Pullback of an element `ϖ ∈ K°` to global sections of a `Spec K°`-scheme `𝒳`. -/
noncomputable def modelUniformizerTop (𝒳 : Scheme.{u})
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (ϖ : NormedField.valuationSubring K) : Γ(𝒳, ⊤) :=
  (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).appTop ((Scheme.ΓSpecIso (.of _)).inv ϖ)

/-- Restriction of `modelUniformizerTop 𝒳 ϖ` to an open `U ⊆ 𝒳`. -/
noncomputable def modelUniformizer (𝒳 : Scheme.{u})
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (ϖ : NormedField.valuationSubring K) (U : 𝒳.Opens) : Γ(𝒳, U) :=
  𝒳.presheaf.map (homOfLE le_top : U ⟶ ⊤).op (modelUniformizerTop 𝒳 ϖ)

/-- Restricting `modelUniformizerTop 𝒳 ϖ` from `⊤` to an open `U ⊆ 𝒳` yields
`modelUniformizer 𝒳 ϖ U`. -/
@[simp]
theorem map_modelUniformizerTop {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (ϖ : NormedField.valuationSubring K) (U : 𝒳.Opens) :
    𝒳.presheaf.map (homOfLE le_top : U ⟶ ⊤).op (modelUniformizerTop 𝒳 ϖ) =
      modelUniformizer 𝒳 ϖ U := by
  rfl

/-- On the global open `⊤`, `modelUniformizer 𝒳 ϖ ⊤` equals `modelUniformizerTop 𝒳 ϖ`. -/
@[simp]
theorem modelUniformizer_top {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (ϖ : NormedField.valuationSubring K) :
    modelUniformizer 𝒳 ϖ ⊤ = modelUniformizerTop 𝒳 ϖ := by
  change 𝒳.presheaf.map (𝟙 (op ⊤)) (modelUniformizerTop 𝒳 ϖ) = modelUniformizerTop 𝒳 ϖ
  simp

/-- Restricting `modelUniformizer 𝒳 ϖ V` along an inclusion `U ≤ V` yields
`modelUniformizer 𝒳 ϖ U`. -/
theorem modelUniformizer_res {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    (ϖ : NormedField.valuationSubring K) {U V : 𝒳.Opens} (hUV : U ≤ V) :
    𝒳.presheaf.map (homOfLE hUV).op (modelUniformizer 𝒳 ϖ V) = modelUniformizer 𝒳 ϖ U := by
  dsimp only [modelUniformizer]
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
  rfl

omit [IsUltrametricDist K] in
/-- Evaluation seminorms on a `Spec K`-scheme are multiplicative on natural-number powers of
sections at any Berkovich point `p` with `p.point ∈ U`. -/
theorem evalNorm_pow {X : Scheme.{u}} [X.Over (Spec (.of K))] (U : X.Opens) (f : Γ(X, U))
    (n : ℕ) {p : X.BerkovichAnalytification K} (hp : p.point ∈ U) :
    X.evalNorm K U (f ^ n) p = X.evalNorm K U f p ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, X.evalNorm_one hp]
  | succ n ih => rw [pow_succ, pow_succ, X.evalNorm_mul, ih]

/-- The generic-fiber morphism `j : X ⟶ 𝒳` of a proper flat model over `Spec K°` is an open
immersion. -/
theorem isOpenImmersion_of_isProperFlatModel {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) : IsOpenImmersion j := by
  have : IsOpenImmersion (NormedField.specValuationSubringMap K) :=
    isOpenImmersion_specValuationSubringMap K
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback h𝒳.isPullback.flip inferInstance

/-- When `K` is the away-localization of `K°` at `ϖ`, the open range of `Spec K ⟶ Spec K°` is
the basic open associated to `ϖ`. -/
theorem opensRange_specValuationSubringMap (ϖ : NormedField.valuationSubring K)
    [IsLocalization.Away ϖ K] :
    have : IsOpenImmersion (NormedField.specValuationSubringMap K) :=
      isOpenImmersion_specValuationSubringMap K
    (NormedField.specValuationSubringMap K).opensRange =
      (Spec (.of (NormedField.valuationSubring K))).basicOpen
        ((Scheme.ΓSpecIso (.of (NormedField.valuationSubring K))).inv ϖ) := by
  have : IsOpenImmersion (NormedField.specValuationSubringMap K) :=
    isOpenImmersion_specValuationSubringMap K
  ext x
  change x ∈ Set.range (NormedField.specValuationSubringMap K).base ↔ _
  rw [NormedField.specValuationSubringMap_def, basicOpen_eq_of_affine]
  change x ∈ Set.range (Spec.map (CommRingCat.ofHom
    (algebraMap (NormedField.valuationSubring K) K))).base ↔ _
  exact Set.ext_iff.mp (PrimeSpectrum.localization_away_comap_range K ϖ) x

/-- For a proper flat model `(𝒳, j)` and `ϖ ∈ K°` with `IsLocalization.Away ϖ K`, the open range
of `j : X ⟶ 𝒳` is the basic open `𝒳.basicOpen (modelUniformizerTop 𝒳 ϖ)`. -/
theorem opensRange_model_genericFiber {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (ϖ : NormedField.valuationSubring K)
    [IsLocalization.Away ϖ K] :
    have : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModel h𝒳
    j.opensRange = 𝒳.basicOpen (modelUniformizerTop 𝒳 ϖ) := by
  have : IsOpenImmersion (NormedField.specValuationSubringMap K) :=
    isOpenImmersion_specValuationSubringMap K
  have : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModel h𝒳
  have hpre : j.opensRange =
      (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) ⁻¹ᵁ
        (NormedField.specValuationSubringMap K).opensRange := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨(X ↘ Spec (.of K)) y, ?_⟩
      change ((X ↘ Spec (.of K)) ≫ NormedField.specValuationSubringMap K) y =
        (j ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))) y
      rw [h𝒳.isPullback.w]
    · rintro ⟨y, hy⟩
      obtain ⟨q, hq1, hq2⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
      refine ⟨h𝒳.isPullback.isoPullback.inv q, ?_⟩
      change (h𝒳.isPullback.isoPullback.inv ≫ j) q = x
      have hinv : h𝒳.isPullback.isoPullback.inv ≫ j =
          pullback.fst (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))
            (NormedField.specValuationSubringMap K) := by
        rw [Iso.inv_comp_eq, h𝒳.isPullback.isoPullback_hom_fst]
      rw [hinv]
      exact hq1
  change j.opensRange = 𝒳.basicOpen (modelUniformizerTop 𝒳 ϖ)
  rw [hpre, opensRange_specValuationSubringMap ϖ, Scheme.Hom.preimage_basicOpen]
  rfl

/-- On any open `U ⊆ 𝒳`, the generic-fiber pullback `j.app U (modelUniformizer 𝒳 ϖ U)` equals
the restriction of the global scalar `(ϖ : K)` to `j ⁻¹ᵁ U`. -/
theorem app_modelUniformizer {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (ϖ : NormedField.valuationSubring K) (U : 𝒳.Opens) :
    j.app U (modelUniformizer 𝒳 ϖ U) =
      X.presheaf.map (homOfLE le_top : j ⁻¹ᵁ U ⟶ ⊤).op
        ((X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv (ϖ : K))) := by
  dsimp only [modelUniformizer, modelUniformizerTop]
  have hnat := ConcreteCategory.congr_hom (j.naturality (homOfLE (le_top : U ≤ ⊤)).op)
    ((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).appTop ((Scheme.ΓSpecIso (.of _)).inv ϖ))
  rw [← ConcreteCategory.comp_apply]
  change (𝒳.presheaf.map (homOfLE le_top).op ≫ j.app U) _ = _
  rw [hnat]
  change X.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ U ≤ ⊤)).op
    ((j ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))).appTop
      ((Scheme.ΓSpecIso (.of _)).inv ϖ)) = _
  rw [h𝒳.isPullback.w, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply,
    NormedField.specValuationSubringMap_def]
  congr 1
  congr 1
  rw [← ConcreteCategory.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

/-- At every Berkovich point `p` with `p.point ∈ j ⁻¹ᵁ U`, the evaluation seminorm of
`j.app U (modelUniformizer 𝒳 ϖ U)` equals `‖(ϖ : K)‖`. -/
theorem evalNorm_modelUniformizer {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (ϖ : NormedField.valuationSubring K)
    (U : 𝒳.Opens) {p : X.BerkovichAnalytification K} (hp : p.point ∈ j ⁻¹ᵁ U) :
    X.evalNorm K (j ⁻¹ᵁ U) (j.app U (modelUniformizer 𝒳 ϖ U)) p = ‖(ϖ : K)‖ := by
  rw [app_modelUniformizer h𝒳 ϖ U, X.evalNorm_res le_top _ hp, X.evalNorm_of_mem _ trivial]
  have hev : X.evaluation ⊤ p.point trivial
      ((X ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv (ϖ : K))) =
      X.residueFieldFromBase K p.point (ϖ : K) := by
    rw [Scheme.residueFieldFromBase_eq_Γevaluation K X p.point]; rfl
  rw [hev, p.extends_norm]

/-- For a proper flat model `(𝒳, j)` and `ϖ ∈ K°` with `IsLocalization.Away ϖ K`, the image
`j ''ᵁ (j ⁻¹ᵁ U)` of the generic-fiber preimage of `U` is the basic open
`𝒳.basicOpen (modelUniformizer 𝒳 ϖ U)`. -/
theorem image_preimage_model_eq_basicOpen {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (ϖ : NormedField.valuationSubring K)
    [IsLocalization.Away ϖ K] (U : 𝒳.Opens) :
    have : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModel h𝒳
    j ''ᵁ (j ⁻¹ᵁ U) = 𝒳.basicOpen (modelUniformizer 𝒳 ϖ U) := by
  have : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModel h𝒳
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hx : j y ∈ U ⊓ 𝒳.basicOpen (modelUniformizerTop 𝒳 ϖ) := by
      refine ⟨hy, ?_⟩
      rw [← opensRange_model_genericFiber h𝒳 ϖ]
      exact ⟨y, rfl⟩
    change j y ∈ 𝒳.basicOpen (modelUniformizer 𝒳 ϖ U)
    rw [modelUniformizer, Scheme.basicOpen_res]
    exact hx
  · intro hx
    have hx' : x ∈ U ⊓ 𝒳.basicOpen (modelUniformizerTop 𝒳 ϖ) := by
      change x ∈ 𝒳.basicOpen (modelUniformizer 𝒳 ϖ U) at hx
      rwa [modelUniformizer, Scheme.basicOpen_res] at hx
    have hmem : x ∈ j.opensRange := by
      rw [opensRange_model_genericFiber h𝒳 ϖ]; exact hx'.2
    obtain ⟨y, rfl⟩ := hmem
    exact ⟨y, hx'.1, rfl⟩

/-- The generic-fiber preimage `j ⁻¹ᵁ 𝒰.1` of any affine open `𝒰` of a proper flat model
`(𝒳, j)` is affine. -/
theorem isAffineOpen_preimage_model {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (𝒰 : 𝒳.affineOpens) :
    IsAffineOpen (j ⁻¹ᵁ 𝒰.1) := by
  obtain ⟨ϖ, _, _, _⟩ := exists_pseudoUniformizer K
  have : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModel h𝒳
  rw [← j.isAffineOpen_iff_of_isOpenImmersion, image_preimage_model_eq_basicOpen h𝒳 ϖ 𝒰.1]
  exact 𝒰.2.basicOpen _

/-- For a proper flat model `(𝒳, j)` and `ϖ ∈ K°` with `IsLocalization.Away ϖ K`, the section
ring `Γ(X, j ⁻¹ᵁ 𝒰.1)` on any affine open `𝒰` is an away-localization of `Γ(𝒳, 𝒰.1)` at
`modelUniformizer 𝒳 ϖ 𝒰.1`. -/
theorem isLocalization_away_model_app {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (ϖ : NormedField.valuationSubring K)
    [IsLocalization.Away ϖ K] (𝒰 : 𝒳.affineOpens) :
    let : Algebra Γ(𝒳, 𝒰.1) Γ(X, j ⁻¹ᵁ 𝒰.1) := (j.app 𝒰.1).hom.toAlgebra
    IsLocalization.Away (modelUniformizer 𝒳 ϖ 𝒰.1) Γ(X, j ⁻¹ᵁ 𝒰.1) := by
  have : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModel h𝒳
  let : Algebra Γ(𝒳, 𝒰.1) Γ(X, j ⁻¹ᵁ 𝒰.1) := (j.app 𝒰.1).hom.toAlgebra
  let r : Γ(𝒳, 𝒰.1) := modelUniformizer 𝒳 ϖ 𝒰.1
  let hloc := 𝒰.2.isLocalization_basicOpen r
  have heq : j ''ᵁ (j ⁻¹ᵁ 𝒰.1) = 𝒳.basicOpen r :=
    image_preimage_model_eq_basicOpen h𝒳 ϖ 𝒰.1
  let e1 : Γ(𝒳, 𝒳.basicOpen r) ≅ Γ(𝒳, j ''ᵁ (j ⁻¹ᵁ 𝒰.1)) :=
    𝒳.presheaf.mapIso (eqToIso heq).op
  let e2 : Γ(𝒳, j ''ᵁ (j ⁻¹ᵁ 𝒰.1)) ≅ Γ(X, j ⁻¹ᵁ 𝒰.1) := j.appIso (j ⁻¹ᵁ 𝒰.1)
  let e : Γ(𝒳, 𝒳.basicOpen r) ≃+* Γ(X, j ⁻¹ᵁ 𝒰.1) := (e1 ≪≫ e2).commRingCatIsoToRingEquiv
  have hcomm : ∀ x : Γ(𝒳, 𝒰.1),
      e (𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le r)).op x) = j.app 𝒰.1 x := by
    intro x
    have hcomp : 𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le r)).op ≫ e1.hom ≫ e2.hom =
        j.app 𝒰.1 := by
      rw [← Category.assoc, ← Iso.eq_comp_inv]
      dsimp only [e1, e2]
      rw [j.app_appIso_inv 𝒰.1, Functor.mapIso_hom, ← Functor.map_comp]
      exact congrArg 𝒳.presheaf.map (Subsingleton.elim _ _)
    exact ConcreteCategory.congr_hom hcomp x
  let eAlg : Γ(𝒳, 𝒳.basicOpen r) ≃ₐ[Γ(𝒳, 𝒰.1)] Γ(X, j ⁻¹ᵁ 𝒰.1) :=
    AlgEquiv.ofRingEquiv (f := e) hcomm
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers r) eAlg

/-- By flatness of a proper flat model `(𝒳, j)` over `Spec K°`, for any nonzero `ϖ ∈ K°` the
section `modelUniformizer 𝒳 ϖ 𝒰.1` is regular on `Γ(𝒳, 𝒰.1)` for every affine open `𝒰`. -/
theorem isSMulRegular_modelUniformizer {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (ϖ : NormedField.valuationSubring K)
    (hϖ0 : (ϖ : K) ≠ 0) (𝒰 : 𝒳.affineOpens) :
    IsSMulRegular Γ(𝒳, 𝒰.1) (modelUniformizer 𝒳 ϖ 𝒰.1) := by
  have : Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.flat_model
  have : IsAffine 𝒰.1.toScheme := 𝒰.2
  have : Flat (𝒰.1.ι ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))) :=
    MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  let f : 𝒰.1.toScheme ⟶ Spec (.of (NormedField.valuationSubring K)) :=
    𝒰.1.ι ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))
  let : Algebra Γ(Spec (.of (NormedField.valuationSubring K)), ⊤) Γ(𝒰.1.toScheme, ⊤) :=
    f.appTop.hom.toAlgebra
  have : Module.Flat Γ(Spec (.of (NormedField.valuationSubring K)), ⊤) Γ(𝒰.1.toScheme, ⊤) :=
    Scheme.Hom.flat_appTop f
  let eR : NormedField.valuationSubring K ≃+* Γ(Spec (.of (NormedField.valuationSubring K)), ⊤) :=
    (Scheme.ΓSpecIso (.of (NormedField.valuationSubring K))).symm.commRingCatIsoToRingEquiv
  let eS : Γ(𝒰.1.toScheme, ⊤) ≃+* Γ(𝒳, 𝒰.1) := 𝒰.1.topIso.commRingCatIsoToRingEquiv
  have hregTop : IsSMulRegular Γ(𝒰.1.toScheme, ⊤)
      (f.appTop ((Scheme.ΓSpecIso (.of (NormedField.valuationSubring K))).inv ϖ)) := by
    have hϖ_ne : ϖ ≠ 0 := fun h0 ↦ hϖ0 (congrArg Subtype.val h0)
    have hregR : IsRegular (eR ϖ) := by
      have hreg0 : IsRegular ϖ := ⟨mul_right_injective₀ hϖ_ne, mul_left_injective₀ hϖ_ne⟩
      refine ⟨fun x y hxy ↦ eR.symm.injective (hreg0.left (eR.injective ?_)),
        fun x y hxy ↦ eR.symm.injective (hreg0.right (eR.injective ?_))⟩
      · simpa only [map_mul, RingEquiv.apply_symm_apply] using hxy
      · simpa only [map_mul, RingEquiv.apply_symm_apply] using hxy
    have hsm : IsSMulRegular Γ(𝒰.1.toScheme, ⊤) (eR ϖ) :=
      Module.Flat.isSMulRegular_of_isRegular hregR
    intro a b hab
    exact hsm (show eR ϖ • a = eR ϖ • b from hab)
  have hmap : eS (f.appTop ((Scheme.ΓSpecIso (.of (NormedField.valuationSubring K))).inv ϖ)) =
      modelUniformizer 𝒳 ϖ 𝒰.1 := by
    dsimp only [eS, f, modelUniformizer, modelUniformizerTop]
    rw [Scheme.Hom.comp_appTop]
    change (𝒰.1.ι.appTop ≫ 𝒰.1.topIso.hom) _ = _
    have hι : 𝒰.1.ι.appTop ≫ 𝒰.1.topIso.hom =
        𝒳.presheaf.map (homOfLE (le_top : 𝒰.1 ≤ ⊤)).op := by
      rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
      change 𝒳.presheaf.map (homOfLE (x := 𝒰.1.ι ''ᵁ ⊤) le_top).op ≫
        𝒳.presheaf.map (eqToHom 𝒰.1.ι_image_top.symm).op = _
      rw [← Functor.map_comp]
      exact congrArg 𝒳.presheaf.map (Subsingleton.elim _ _)
    rw [hι]
    rfl
  rw [← hmap]
  intro a b hab
  apply eS.symm.injective
  apply hregTop
  apply eS.injective
  simpa only [smul_eq_mul, map_mul, RingEquiv.apply_symm_apply] using hab

/-- On every affine open `𝒰` of a proper flat model `(𝒳, j)`, the generic-fiber pullback
`j.app 𝒰.1 : Γ(𝒳, 𝒰.1) ⟶ Γ(X, j ⁻¹ᵁ 𝒰.1)` is injective. -/
theorem injective_model_app {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (𝒰 : 𝒳.affineOpens) :
    Function.Injective (j.app 𝒰.1) := by
  obtain ⟨ϖ, hϖ0, _, _⟩ := exists_pseudoUniformizer K
  let : Algebra Γ(𝒳, 𝒰.1) Γ(X, j ⁻¹ᵁ 𝒰.1) := (j.app 𝒰.1).hom.toAlgebra
  have : IsLocalization.Away (modelUniformizer 𝒳 ϖ 𝒰.1) Γ(X, j ⁻¹ᵁ 𝒰.1) :=
    isLocalization_away_model_app h𝒳 ϖ 𝒰
  have hreg := isSMulRegular_modelUniformizer h𝒳 ϖ hϖ0 𝒰
  have hle : Submonoid.powers (modelUniformizer 𝒳 ϖ 𝒰.1) ≤ nonZeroDivisors Γ(𝒳, 𝒰.1) := by
    rintro _ ⟨n, rfl⟩
    rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    exact (hreg.pow n) (by simpa only [smul_eq_mul, mul_comm, mul_zero] using hx)
  exact IsLocalization.injective Γ(X, j ⁻¹ᵁ 𝒰.1) hle

/-- Denominator clearing on affine opens of a proper flat model `(𝒳, j)`: for `ϖ ∈ K°` with
`IsLocalization.Away ϖ K`, every section `f ∈ Γ(X, j ⁻¹ᵁ 𝒰.1)` becomes a pullback from
`Γ(𝒳, 𝒰.1)` after multiplying by a power of `j.app 𝒰.1 (modelUniformizer 𝒳 ϖ 𝒰.1)`. -/
theorem exists_mul_pow_eq_model_app {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] {j : X ⟶ 𝒳}
    (h𝒳 : IsProperFlatModelOver K X 𝒳 j) (ϖ : NormedField.valuationSubring K)
    [IsLocalization.Away ϖ K] (𝒰 : 𝒳.affineOpens) (f : Γ(X, j ⁻¹ᵁ 𝒰.1)) :
    ∃ (n : ℕ) (g : Γ(𝒳, 𝒰.1)),
      j.app 𝒰.1 g = j.app 𝒰.1 (modelUniformizer 𝒳 ϖ 𝒰.1) ^ n * f := by
  let : Algebra Γ(𝒳, 𝒰.1) Γ(X, j ⁻¹ᵁ 𝒰.1) := (j.app 𝒰.1).hom.toAlgebra
  have : IsLocalization.Away (modelUniformizer 𝒳 ϖ 𝒰.1) Γ(X, j ⁻¹ᵁ 𝒰.1) :=
    isLocalization_away_model_app h𝒳 ϖ 𝒰
  obtain ⟨n, g, hg⟩ := IsLocalization.Away.surj (modelUniformizer 𝒳 ϖ 𝒰.1) f
  refine ⟨n, g, ?_⟩
  change algebraMap Γ(𝒳, 𝒰.1) Γ(X, j ⁻¹ᵁ 𝒰.1) g =
    algebraMap Γ(𝒳, 𝒰.1) Γ(X, j ⁻¹ᵁ 𝒰.1) (modelUniformizer 𝒳 ϖ 𝒰.1) ^ n * f
  rw [mul_comm]
  exact hg.symm

end GenericFiberLocalization

end AlgebraicGeometry
