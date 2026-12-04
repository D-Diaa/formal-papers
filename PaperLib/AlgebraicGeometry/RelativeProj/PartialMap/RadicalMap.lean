module

public import PaperLib.AlgebraicGeometry.RelativeProj.DegreeZero.Factorization
public import PaperLib.AlgebraicGeometry.RelativeProj.PartialMap.Domain

import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.Truncation

/-!
# Radical-Irrelevant Global Morphisms and Eventual Criteria for Relative `Proj`

Whenever a morphism `φ : B ⟶ A` of `ℕ`-graded quasi-coherent `𝒪_X`-algebras satisfies the
radical-irrelevant condition `A(U)_+ ≤ √(φ_U(B(U)_+) A(U))` on every affine open `U ⊆ X`, this
module constructs the global morphism
`relativeProjMapOfIrrelevantLERadical φ hφ : Proj_X(A) ⟶ Proj_X(B)`, proves its compatibility
with `X`, `Spec_X(A_0)`, `relativeProjPartialMap`, Cartesian chart squares,
`CommMon.relativeProjMap`, identities, and composition, and establishes the eventual epimorphism
closed-immersion criterion, the eventual isomorphism criterion
(`relativeProjIsoOfEventuallyIsIso`), and the bundled `GradedQuasicoherentAlgebra` API.

## Main declarations

- `CategoryTheory.CommMon.relativeProjFunctorMapOfIrrelevantLERadical`,
  `CategoryTheory.CommMon.relativeProjMapOfIrrelevantLERadical`,
  `CategoryTheory.CommMon.relativeProjMapOfIrrelevantLERadical_def`,
  `CategoryTheory.CommMon.isPullback_relativeProjMapOfIrrelevantLERadical`,
  `CategoryTheory.CommMon.relativeProjMapOfIrrelevantLERadical_eq_relativeProjMap`,
  `CategoryTheory.CommMon.relativeProjMapOfIrrelevantLERadical_id`,
  `CategoryTheory.CommMon.relativeProjMapOfIrrelevantLERadical_comp`: radical-irrelevant global
  morphism, Cartesian chart squares, and contravariant functoriality.
- `CategoryTheory.CommMon.irrelevant_le_radical_map_of_eventually_epi`,
  `CategoryTheory.CommMon.isClosedImmersion_relativeProjMapOfIrrelevantLERadical_of_eventually_epi`,
  `CategoryTheory.CommMon.irrelevant_le_radical_map_of_eventually_isIso`,
  `CategoryTheory.CommMon.isIso_relativeProjMapOfIrrelevantLERadical_of_eventually_isIso`,
  `CategoryTheory.CommMon.relativeProjIsoOfEventuallyIsIso`: eventual epimorphism closed-immersion
  and eventual isomorphism criteria.
- `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.relativeProjMapOfIrrelevantLERadical`:
  `GradedQuasicoherentAlgebra` API.
-/

public section

open CategoryTheory Limits AlgebraicGeometry DirectSum
open TauCeti.AlgebraicGeometry

universe u

/-! ### Private Pure Graded-Ring Helpers -/

section Helpers

variable {A₁ A₂ B₁ B₂ σ₁ σ₂ τ₁ τ₂ : Type u}
  [CommRing A₁] [CommRing A₂] [CommRing B₁] [CommRing B₂]
  [SetLike σ₁ A₁] [AddSubgroupClass σ₁ A₁] [SetLike σ₂ A₂] [AddSubgroupClass σ₂ A₂]
  [SetLike τ₁ B₁] [AddSubgroupClass τ₁ B₁] [SetLike τ₂ B₂] [AddSubgroupClass τ₂ B₂]
  {𝒜₁ : ℕ → σ₁} {𝒜₂ : ℕ → σ₂} {ℬ₁ : ℕ → τ₁} {ℬ₂ : ℕ → τ₂}
  [GradedRing 𝒜₁] [GradedRing 𝒜₂] [GradedRing ℬ₁] [GradedRing ℬ₂]

private lemma proj_mapOfIrrelevantLERadical_comp_map_of_comm
    (f₁ : 𝒜₁ →+*ᵍ ℬ₁) (f₂ : 𝒜₂ →+*ᵍ ℬ₂) (rA : 𝒜₁ →+*ᵍ 𝒜₂) (rB : ℬ₁ →+*ᵍ ℬ₂)
    (hcomm : f₂.comp rA = rB.comp f₁)
    (hf₁ : HomogeneousIdeal.irrelevant ℬ₁ ≤ ((HomogeneousIdeal.irrelevant 𝒜₁).map f₁).radical)
    (hf₂ : HomogeneousIdeal.irrelevant ℬ₂ ≤ ((HomogeneousIdeal.irrelevant 𝒜₂).map f₂).radical)
    (hA : HomogeneousIdeal.irrelevant 𝒜₂ ≤ (HomogeneousIdeal.irrelevant 𝒜₁).map rA)
    (hB : HomogeneousIdeal.irrelevant ℬ₂ ≤ (HomogeneousIdeal.irrelevant ℬ₁).map rB) :
    Proj.map rB hB ≫ Proj.mapOfIrrelevantLERadical f₁ hf₁ =
      Proj.mapOfIrrelevantLERadical f₂ hf₂ ≫ Proj.map rA hA := by
  have hradA :
      HomogeneousIdeal.irrelevant 𝒜₂ ≤ ((HomogeneousIdeal.irrelevant 𝒜₁).map rA).radical :=
    hA.trans fun _ hx ↦ Ideal.le_radical hx
  have hradB :
      HomogeneousIdeal.irrelevant ℬ₂ ≤ ((HomogeneousIdeal.irrelevant ℬ₁).map rB).radical :=
    hB.trans fun _ hx ↦ Ideal.le_radical hx
  rw [← Proj.mapOfIrrelevantLERadical_eq_map rB hB, ← Proj.mapOfIrrelevantLERadical_eq_map rA hA,
    ← Proj.mapOfIrrelevantLERadical_comp f₁ rB hf₁ hradB,
    ← Proj.mapOfIrrelevantLERadical_comp rA f₂ hradA hf₂]
  exact Proj.mapOfIrrelevantLERadical_congr hcomm.symm _ _

private lemma proj_mapOfIrrelevantLERadical_toSpecCoeff {R A B : Type u}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
    (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ ((HomogeneousIdeal.irrelevant 𝒜).map f).radical)
    (hR : ∀ r : R, f (algebraMap R A r) = algebraMap R B r) :
    Proj.mapOfIrrelevantLERadical f hf ≫ Proj.toSpecCoeff 𝒜 = Proj.toSpecCoeff ℬ := by
  rw [Proj.toSpecCoeff_def, Proj.toSpecCoeff_def, ← Category.assoc,
    Proj.mapOfIrrelevantLERadical_toSpecZero, Category.assoc, ← Spec.map_comp]
  congr 1
  exact congrArg Spec.map <| CommRingCat.hom_ext <| RingHom.ext fun r ↦ Subtype.ext (hR r)

end Helpers

/-! ### 1. Radical-Irrelevant Global Morphism, Functoriality, and Eventual Epi/IsIso Criteria -/

namespace CategoryTheory.CommMon

noncomputable section RadicalMap

variable {X : Scheme.{u}} {A B C : CommMon (GradedObject ℕ X.Modules)}

private theorem chart_mapOfIrrelevantLERadical_toRelativeSpecZero (φ : B ⟶ A) (U : X.Opens)
    (hU : HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
      ((HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
        (CommMon.gradedSectionsGradedHom φ U)).radical) :
    Proj.mapOfIrrelevantLERadical (CommMon.gradedSectionsGradedHom φ U) hU ≫
        Proj.toSpecZero (B.gradedSectionsGrading U) ≫
        Spec.map (CommRingCat.ofHom (B.degreeZeroSectionsAlgEquiv U).toRingHom) =
      Proj.toSpecZero (A.gradedSectionsGrading U) ≫
        Spec.map (CommRingCat.ofHom (A.degreeZeroSectionsAlgEquiv U).toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          (CommMon.sectionsAlgHom (CommMon.degreeZeroAlgebraFunctor.map φ) U).toRingHom) := by
  let f := CommMon.gradedSectionsGradedHom φ U
  let θB := CommRingCat.ofHom (B.degreeZeroSectionsAlgEquiv U).toRingHom
  let θA := CommRingCat.ofHom (A.degreeZeroSectionsAlgEquiv U).toRingHom
  let sφ := CommRingCat.ofHom
    (CommMon.sectionsAlgHom (CommMon.degreeZeroAlgebraFunctor.map φ) U).toRingHom
  have h1 : Proj.mapOfIrrelevantLERadical f hU ≫
        (Proj.toSpecZero (B.gradedSectionsGrading U) ≫ Spec.map θB) =
      Proj.toSpecZero (A.gradedSectionsGrading U) ≫
        (Spec.map (CommRingCat.ofHom f.gradedZeroRingHom) ≫ Spec.map θB) :=
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ Spec.map θB) (Proj.mapOfIrrelevantLERadical_toSpecZero f hU)).trans
        (Category.assoc _ _ _)
  have h2 : θB ≫ CommRingCat.ofHom f.gradedZeroRingHom = sφ ≫ θA :=
    CommRingCat.hom_ext <| RingHom.ext fun x ↦
      (degreeZeroSectionsAlgEquiv_sectionsAlgHom φ U x).symm
  have h3 : Spec.map (CommRingCat.ofHom f.gradedZeroRingHom) ≫ Spec.map θB =
      Spec.map θA ≫ Spec.map sφ :=
    (Spec.map_comp _ _).symm.trans ((congrArg Spec.map h2).trans (Spec.map_comp _ _))
  exact h1.trans (congrArg (Proj.toSpecZero _ ≫ ·) h3)

private theorem mapOfIrrelevantLERadical_toSpecCoeff (φ : B ⟶ A) (U : X.Opens)
    (hU : HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
      ((HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
        (CommMon.gradedSectionsGradedHom φ U)).radical) :
    Proj.mapOfIrrelevantLERadical (CommMon.gradedSectionsGradedHom φ U) hU ≫
        Proj.toSpecCoeff (B.gradedSectionsGrading U) =
      Proj.toSpecCoeff (A.gradedSectionsGrading U) :=
  proj_mapOfIrrelevantLERadical_toSpecCoeff (CommMon.gradedSectionsGradedHom φ U) hU fun r ↦
    (CommMon.gradedSectionsGradedHom_apply φ U _).trans
      ((CommMon.gradedSectionsMap φ U).commutes r)

variable [∀ n, (A.X n).IsQuasicoherent] [∀ n, (B.X n).IsQuasicoherent]

/-- The natural transformation `A.relativeProjFunctor ⟶ B.relativeProjFunctor` whose component on
each affine open `U` is `Proj.mapOfIrrelevantLERadical φ_U`. -/
def relativeProjFunctorMapOfIrrelevantLERadical (φ : B ⟶ A)
    (hφ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        ((HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ U)).radical) :
    A.relativeProjFunctor ⟶ B.relativeProjFunctor where
  app U := Proj.mapOfIrrelevantLERadical (CommMon.gradedSectionsGradedHom φ U.toOpens)
    (hφ U.toOpens U.2)
  naturality U V i :=
    proj_mapOfIrrelevantLERadical_comp_map_of_comm
      (CommMon.gradedSectionsGradedHom φ V.toOpens)
      (CommMon.gradedSectionsGradedHom φ U.toOpens)
      (B.restrictGradedSectionsGradedHom ((Scheme.AffineZariskiSite.toOpensFunctor X).map i))
      (A.restrictGradedSectionsGradedHom ((Scheme.AffineZariskiSite.toOpensFunctor X).map i))
      (CommMon.gradedSectionsGradedHom_comp_restrictGradedSectionsGradedHom φ _)
      (hφ V.toOpens V.2) (hφ U.toOpens U.2)
      (B.irrelevant_le_map_restrictGradedSections_toOpensFunctor i)
      (A.irrelevant_le_map_restrictGradedSections_toOpensFunctor i)

/-- Component formula for `relativeProjFunctorMapOfIrrelevantLERadical`. -/
@[simp]
theorem relativeProjFunctorMapOfIrrelevantLERadical_app (φ : B ⟶ A)
    (hφ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        ((HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ U)).radical)
    (U : X.AffineZariskiSite) :
    (relativeProjFunctorMapOfIrrelevantLERadical φ hφ).app U =
      Proj.mapOfIrrelevantLERadical (CommMon.gradedSectionsGradedHom φ U.toOpens)
        (hφ U.toOpens U.2) :=
  (rfl)

private theorem relativeProjFunctorMapOfIrrelevantLERadical_app_toSpecCoeff_assoc (φ : B ⟶ A)
    (hφ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        ((HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ U)).radical)
    (U : X.AffineZariskiSite) {Y : Scheme.{u}} (g : Spec Γ(X, U.toOpens) ⟶ Y) :
    (relativeProjFunctorMapOfIrrelevantLERadical φ hφ).app U ≫
        Proj.toSpecCoeff (B.gradedSectionsGrading U.toOpens) ≫ g =
      Proj.toSpecCoeff (A.gradedSectionsGrading U.toOpens) ≫ g :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ g) (mapOfIrrelevantLERadical_toSpecCoeff φ U.toOpens (hφ U.toOpens U.2)))

/-- The **radical-irrelevant relative projective morphism**
`Proj_X^{rad}(φ) : A.relativeProj ⟶ B.relativeProj` glued from
`Proj.mapOfIrrelevantLERadical (gradedSectionsGradedHom φ U)` across affine opens `U ⊆ X`. -/
def relativeProjMapOfIrrelevantLERadical (φ : B ⟶ A)
    (hφ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        ((HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ U)).radical) :
    A.relativeProj ⟶ B.relativeProj :=
  colimMap (relativeProjFunctorMapOfIrrelevantLERadical φ hφ)

/-- Definitional expansion of `relativeProjMapOfIrrelevantLERadical` on affine charts. -/
theorem relativeProjMapOfIrrelevantLERadical_def (φ : B ⟶ A)
    (hφ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        ((HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ U)).radical) :
    relativeProjMapOfIrrelevantLERadical φ hφ =
      colimMap (G := A.relativeProjGluingData.functor) (F := B.relativeProjGluingData.functor)
        (relativeProjFunctorMapOfIrrelevantLERadical φ hφ) :=
  (rfl)

/-- `relativeProjMapOfIrrelevantLERadical φ hφ` is independent of the proof `hφ`. -/
theorem relativeProjMapOfIrrelevantLERadical_congr {φ ψ : B ⟶ A} (hfg : φ = ψ)
    (hφ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        ((HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ U)).radical)
    (hψ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        ((HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom ψ U)).radical) :
    relativeProjMapOfIrrelevantLERadical φ hφ = relativeProjMapOfIrrelevantLERadical ψ hψ := by
  subst hfg; rfl

/-- Chart compatibility for `relativeProjMapOfIrrelevantLERadical`. -/
@[reassoc]
theorem relativeProjCover_f_relativeProjMapOfIrrelevantLERadical (φ : B ⟶ A)
    (hφ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        ((HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ U)).radical)
    (U : X.AffineZariskiSite) :
    A.relativeProjCover.f U ≫ relativeProjMapOfIrrelevantLERadical φ hφ =
      (relativeProjFunctorMapOfIrrelevantLERadical φ hφ).app U ≫ B.relativeProjCover.f U :=
  ι_colimMap _ _

/-- **Base compatibility for `relativeProjMapOfIrrelevantLERadical`.** -/
@[reassoc (attr := simp)]
theorem relativeProjMapOfIrrelevantLERadical_relativeProjToBase (φ : B ⟶ A)
    (hφ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        ((HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ U)).radical) :
    relativeProjMapOfIrrelevantLERadical φ hφ ≫ B.relativeProjToBase = A.relativeProjToBase :=
  A.relativeProjCover.hom_ext _ _ fun (U : X.AffineZariskiSite) ↦ by
    have h := A.relativeProjCover_f_relativeProjToBase U
    rw [← relativeProjFunctorMapOfIrrelevantLERadical_app_toSpecCoeff_assoc φ hφ U] at h
    exact (relativeProjCover_f_relativeProjMapOfIrrelevantLERadical_assoc φ hφ U _).trans
      ((congrArg (_ ≫ ·) (B.relativeProjCover_f_relativeProjToBase U)).trans h.symm)

/-- **Degree-zero factorization compatibility** for `relativeProjMapOfIrrelevantLERadical`. -/
theorem relativeProjMapOfIrrelevantLERadical_relativeProjToRelativeSpecZero (φ : B ⟶ A)
    (hφ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        ((HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ U)).radical) :
    relativeProjMapOfIrrelevantLERadical φ hφ ≫ B.relativeProjToRelativeSpecZero =
      A.relativeProjToRelativeSpecZero ≫
        CommMon.relativeSpecMap (CommMon.degreeZeroAlgebraFunctor.map φ) := by
  refine A.relativeProjCover.hom_ext _ _ fun (U : X.AffineZariskiSite) ↦ ?_
  let pZA := Proj.toSpecZero (A.gradedSectionsGrading U.toOpens)
  let pZB := Proj.toSpecZero (B.gradedSectionsGrading U.toOpens)
  let sθA := Spec.map (CommRingCat.ofHom (A.degreeZeroSectionsAlgEquiv U.toOpens).toRingHom)
  let sθB := Spec.map (CommRingCat.ofHom (B.degreeZeroSectionsAlgEquiv U.toOpens).toRingHom)
  let sφ := Spec.map (CommRingCat.ofHom
    (CommMon.sectionsAlgHom (CommMon.degreeZeroAlgebraFunctor.map φ) U.toOpens).toRingHom)
  let ιA₀ : Spec (.of Γ(A.degreeZeroAlgebra.X, U.toOpens)) ⟶ A.degreeZeroAlgebra.relativeSpec :=
    A.degreeZeroAlgebra.relativeSpecCover.f U
  let ιB₀ : Spec (.of Γ(B.degreeZeroAlgebra.X, U.toOpens)) ⟶ B.degreeZeroAlgebra.relativeSpec :=
    B.degreeZeroAlgebra.relativeSpecCover.f U
  let gSpec : A.degreeZeroAlgebra.relativeSpec ⟶ B.degreeZeroAlgebra.relativeSpec :=
    CommMon.relativeSpecMap (A := B.degreeZeroAlgebra) (B := A.degreeZeroAlgebra)
      (CommMon.degreeZeroAlgebraFunctor.map φ)
  let pm := Proj.mapOfIrrelevantLERadical (CommMon.gradedSectionsGradedHom φ U.toOpens)
    (hφ U.toOpens U.2)
  have h1 : A.relativeProjCover.f U ≫
        (relativeProjMapOfIrrelevantLERadical φ hφ ≫ B.relativeProjToRelativeSpecZero) =
      (pm ≫ (pZB ≫ sθB)) ≫ ιB₀ :=
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ B.relativeProjToRelativeSpecZero)
        (relativeProjCover_f_relativeProjMapOfIrrelevantLERadical φ hφ U)).trans <|
        (Category.assoc _ _ _).trans <|
          (congrArg (pm ≫ ·) (B.relativeProjCover_f_relativeProjToRelativeSpecZero U)).trans <|
            (congrArg (pm ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
  have h4 : ιA₀ ≫ gSpec = sφ ≫ ιB₀ :=
    CommMon.relativeSpecCover_f_relativeSpecMap (A := B.degreeZeroAlgebra)
      (B := A.degreeZeroAlgebra) (CommMon.degreeZeroAlgebraFunctor.map φ) U
  have h5 : pZA ≫ sθA ≫ (ιA₀ ≫ gSpec) =
      A.relativeProjCover.f U ≫ (A.relativeProjToRelativeSpecZero ≫ gSpec) :=
    (congrArg (pZA ≫ ·) (Category.assoc _ _ _).symm).trans <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ gSpec)
          (A.relativeProjCover_f_relativeProjToRelativeSpecZero U).symm).trans
          (Category.assoc _ _ _)
  exact h1.trans <| (congrArg (· ≫ ιB₀)
    (chart_mapOfIrrelevantLERadical_toRelativeSpecZero φ U.toOpens (hφ U.toOpens U.2))).trans <|
      (Category.assoc _ _ _).trans <|
        (congrArg (pZA ≫ ·) (Category.assoc _ _ _)).trans <|
          (congrArg (pZA ≫ sθA ≫ ·) h4.symm).trans h5

/-- Restricting `relativeProjMapOfIrrelevantLERadical φ hφ` along `(relativeProjDomainOpen φ).ι`
recovers `relativeProjPartialMap φ`. -/
@[reassoc (attr := simp)]
theorem ι_relativeProjMapOfIrrelevantLERadical (φ : B ⟶ A)
    (hφ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        ((HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ U)).radical) :
    (relativeProjDomainOpen φ).ι ≫ relativeProjMapOfIrrelevantLERadical φ hφ =
      relativeProjPartialMap φ := by
  refine relativeProjPartialMap_unique φ _ fun U ↦ ?_
  have h1 : relativeProjDomainChart φ U ≫
        ((relativeProjDomainOpen φ).ι ≫ relativeProjMapOfIrrelevantLERadical φ hφ) =
      (Proj.domainOpen (CommMon.gradedSectionsGradedHom φ U.toOpens)).ι ≫
        (A.relativeProjCover.f U ≫ relativeProjMapOfIrrelevantLERadical φ hφ) :=
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ relativeProjMapOfIrrelevantLERadical φ hφ)
        (relativeProjDomainChart_ι φ U)).trans (Category.assoc _ _ _)
  have h2 : (Proj.domainOpen (CommMon.gradedSectionsGradedHom φ U.toOpens)).ι ≫
        (A.relativeProjCover.f U ≫ relativeProjMapOfIrrelevantLERadical φ hφ) =
      ((Proj.domainOpen (CommMon.gradedSectionsGradedHom φ U.toOpens)).ι ≫
        Proj.mapOfIrrelevantLERadical (CommMon.gradedSectionsGradedHom φ U.toOpens)
          (hφ U.toOpens U.2)) ≫ B.relativeProjCover.f U :=
    (congrArg ((Proj.domainOpen _).ι ≫ ·)
      (relativeProjCover_f_relativeProjMapOfIrrelevantLERadical φ hφ U)).trans
      (Category.assoc _ _ _).symm
  exact h1.trans (h2.trans (congrArg (· ≫ B.relativeProjCover.f U)
    (Proj.ι_mapOfIrrelevantLERadical _ (hφ U.toOpens U.2))))

/-- **Cartesian chart squares.** Over every affine open `U` of `X`, the square formed by
`relativeProjMapOfIrrelevantLERadical φ hφ`, its chart `Proj.mapOfIrrelevantLERadical φ_U`, and the
charts of `A.relativeProj` and `B.relativeProj` is a pullback square. -/
theorem isPullback_relativeProjMapOfIrrelevantLERadical (φ : B ⟶ A)
    (hφ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        ((HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ U)).radical)
    (U : X.AffineZariskiSite) :
    IsPullback (A.relativeProjCover.f U)
      ((relativeProjFunctorMapOfIrrelevantLERadical φ hφ).app U)
      (relativeProjMapOfIrrelevantLERadical φ hφ) (B.relativeProjCover.f U) := by
  refine (IsPullback.of_right ?_
    (relativeProjCover_f_relativeProjMapOfIrrelevantLERadical φ hφ U).symm
    (B.isPullback_relativeProjCover U)).flip
  have h := A.isPullback_relativeProjCover U
  rw [← relativeProjFunctorMapOfIrrelevantLERadical_app_toSpecCoeff_assoc φ hφ U,
    ← relativeProjMapOfIrrelevantLERadical_relativeProjToBase φ hφ] at h
  exact h

/-- Whenever `φ` satisfies the unradicalized irrelevant-ideal condition on affine opens,
`relativeProjMapOfIrrelevantLERadical φ` agrees with `CommMon.relativeProjMap φ`. -/
theorem relativeProjMapOfIrrelevantLERadical_eq_relativeProjMap (φ : B ⟶ A)
    (hφ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        (HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ U)) :
    relativeProjMapOfIrrelevantLERadical φ (fun U hU ↦
        (hφ U hU).trans fun _ hx ↦ Ideal.le_radical hx) =
      CommMon.relativeProjMap φ hφ := by
  refine A.relativeProjCover.hom_ext _ _ fun (U : X.AffineZariskiSite) ↦ ?_
  refine (relativeProjCover_f_relativeProjMapOfIrrelevantLERadical φ _ U).trans ?_
  refine (congrArg (· ≫ B.relativeProjCover.f U)
    ((Proj.mapOfIrrelevantLERadical_eq_map _ (hφ U.toOpens U.2)).trans
      (CommMon.relativeProjFunctorMap_app φ hφ U).symm)).trans ?_
  exact (CommMon.relativeProjCover_f_relativeProjMap φ hφ U).symm

/-- **Identity law** for `relativeProjMapOfIrrelevantLERadical`. -/
@[simp]
theorem relativeProjMapOfIrrelevantLERadical_id
    (h : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        ((HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom (𝟙 A) U)).radical) :
    relativeProjMapOfIrrelevantLERadical (𝟙 A) h = 𝟙 A.relativeProj := by
  have hfun : relativeProjFunctorMapOfIrrelevantLERadical (𝟙 A) h = 𝟙 A.relativeProjFunctor := by
    ext U
    have hid : HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U.toOpens) ≤
        ((HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U.toOpens)).map
          (GradedRingHom.id (A.gradedSectionsGrading U.toOpens))).radical := by
      rw [HomogeneousIdeal.map_id]; exact fun _ hx ↦ Ideal.le_radical hx
    exact (Proj.mapOfIrrelevantLERadical_congr (CommMon.gradedSectionsGradedHom_id U.toOpens)
      (h U.toOpens U.2) hid).trans
      (Proj.mapOfIrrelevantLERadical_id (A.gradedSectionsGrading U.toOpens) hid)
  refine A.relativeProjCover.hom_ext _ _ fun (U : X.AffineZariskiSite) ↦
    (relativeProjCover_f_relativeProjMapOfIrrelevantLERadical (𝟙 A) h U).trans ?_
  rw [hfun]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- **Contravariant composition law** for `relativeProjMapOfIrrelevantLERadical`. -/
theorem relativeProjMapOfIrrelevantLERadical_comp [∀ n, (C.X n).IsQuasicoherent]
    (φ : C ⟶ B) (ψ : B ⟶ A)
    (hφ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U) ≤
        ((HomogeneousIdeal.irrelevant (C.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ U)).radical)
    (hψ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        ((HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom ψ U)).radical)
    (hφψ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        ((HomogeneousIdeal.irrelevant (C.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom (φ ≫ ψ) U)).radical) :
    relativeProjMapOfIrrelevantLERadical (φ ≫ ψ) hφψ =
      relativeProjMapOfIrrelevantLERadical ψ hψ ≫ relativeProjMapOfIrrelevantLERadical φ hφ := by
  have hfun : relativeProjFunctorMapOfIrrelevantLERadical (φ ≫ ψ) hφψ =
      relativeProjFunctorMapOfIrrelevantLERadical ψ hψ ≫
        relativeProjFunctorMapOfIrrelevantLERadical φ hφ := by
    ext U
    exact (Proj.mapOfIrrelevantLERadical_congr (CommMon.gradedSectionsGradedHom_comp φ ψ U.toOpens)
      (hφψ U.toOpens U.2)
      (Proj.irrelevant_le_radical_map_comp (hφ U.toOpens U.2) (hψ U.toOpens U.2))).trans
      (Proj.mapOfIrrelevantLERadical_comp _ _ (hφ U.toOpens U.2) (hψ U.toOpens U.2))
  refine A.relativeProjCover.hom_ext _ _ fun (U : X.AffineZariskiSite) ↦
    (relativeProjCover_f_relativeProjMapOfIrrelevantLERadical (φ ≫ ψ) hφψ U).trans ?_
  rw [hfun, relativeProjCover_f_relativeProjMapOfIrrelevantLERadical_assoc ψ hψ U]
  exact ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·)
      (relativeProjCover_f_relativeProjMapOfIrrelevantLERadical φ hφ U).symm)).trans
      (Category.assoc _ _ _).symm

private theorem surjective_gradedAddHom_of_epi (φ : B ⟶ A) (U : X.Opens) (hU : IsAffineOpen U)
    (n : ℕ) [hφ : Epi (φ.hom.hom n)] :
    Function.Surjective ((CommMon.gradedSectionsGradedHom φ U).gradedAddHom n) := by
  rintro ⟨a, ha⟩
  obtain ⟨y, rfl⟩ := DirectSum.mem_summand.mp ha
  obtain ⟨x, rfl⟩ := @Scheme.Modules.Hom.app_surjective_of_epi_of_isAffineOpen _ (B.X n) (A.X n)
    (φ.hom.hom n) hφ inferInstance inferInstance U hU y
  refine ⟨⟨DirectSum.of _ n x, B.of_mem_gradedSectionsGrading n x⟩, Subtype.ext ?_⟩
  exact (CommMon.gradedSectionsGradedHom_apply φ U _).trans (CommMon.gradedSectionsMap_of φ U n x)

private theorem bijective_gradedAddHom_of_isIso (φ : B ⟶ A) (U : X.Opens) (hU : IsAffineOpen U)
    (n : ℕ) [hφ : IsIso (φ.hom.hom n)] :
    Function.Bijective ((CommMon.gradedSectionsGradedHom φ U).gradedAddHom n) := by
  refine ⟨fun x y hxy ↦ ?_, surjective_gradedAddHom_of_epi φ U hU n⟩
  obtain ⟨a, ha⟩ := DirectSum.mem_summand.mp x.2
  obtain ⟨b, hb⟩ := DirectSum.mem_summand.mp y.2
  have hval : CommMon.gradedSectionsMap φ U x.1 = CommMon.gradedSectionsMap φ U y.1 := by
    have hsub := congrArg Subtype.val hxy
    simpa only [GradedRingHom.gradedAddHom_apply_coe, CommMon.gradedSectionsGradedHom_apply]
      using hsub
  have happ := congrArg (fun z : ⨁ k, Γ(A.X k, U) ↦ z n) hval
  rw [CommMon.gradedSectionsMap_apply, CommMon.gradedSectionsMap_apply, ← ha, ← hb,
    DirectSum.of_eq_same, DirectSum.of_eq_same] at happ
  have hinv := congrArg (fun t ↦ ((inv (φ.hom.hom n)).app U) t) happ
  have hcancel (s : Γ(B.X n, U)) :
      ((inv (φ.hom.hom n)).app U) (((φ.hom.hom n).app U) s) = s :=
    congrArg (fun f : B.X n ⟶ B.X n ↦ (f.app U) s) (IsIso.hom_inv_id (φ.hom.hom n))
  rw [hcancel a, hcancel b] at hinv
  exact Subtype.ext (ha.symm.trans ((congrArg (DirectSum.of _ n) hinv).trans hb))

/-- An eventually epimorphic morphism `φ : B ⟶ A` of graded quasi-coherent algebras satisfies the
radical-irrelevant condition on every affine open `U ⊆ X`. -/
theorem irrelevant_le_radical_map_of_eventually_epi (φ : B ⟶ A)
    (hφ : ∃ d₀ : ℕ, ∀ n ≥ d₀, Epi (φ.hom.hom n)) :
    ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        ((HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ U)).radical := by
  obtain ⟨d₀, hd₀⟩ := hφ
  intro U hU
  exact HomogeneousIdeal.irrelevant_le_radical_map_of_eventually_surjective
    (CommMon.gradedSectionsGradedHom φ U) d₀ fun n hn ↦ by
      have : Epi (φ.hom.hom n) := hd₀ n hn
      exact surjective_gradedAddHom_of_epi φ U hU n

/-- **Eventual epimorphism criterion.** If `φ_n : B_n ⟶ A_n` is an epimorphism of `𝒪_X`-modules
for all `n ≥ d₀`, then `relativeProjMapOfIrrelevantLERadical φ` is a closed immersion over `X`. -/
theorem isClosedImmersion_relativeProjMapOfIrrelevantLERadical_of_eventually_epi (φ : B ⟶ A)
    (hφ : ∃ d₀ : ℕ, ∀ n ≥ d₀, Epi (φ.hom.hom n))
    (hrad : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        ((HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ U)).radical :=
      irrelevant_le_radical_map_of_eventually_epi φ hφ) :
    IsClosedImmersion (relativeProjMapOfIrrelevantLERadical φ hrad) := by
  obtain ⟨d₀, hd₀⟩ := hφ
  refine IsZariskiLocalAtTarget.of_openCover B.relativeProjCover fun U ↦ ?_
  have h := isPullback_relativeProjMapOfIrrelevantLERadical φ hrad U
  have hcl : IsClosedImmersion ((relativeProjFunctorMapOfIrrelevantLERadical φ hrad).app U) :=
    Proj.isClosedImmersion_mapOfIrrelevantLERadical_of_eventually_surjective
      (CommMon.gradedSectionsGradedHom φ U.toOpens) d₀
      (fun n hn ↦ by
        have : Epi (φ.hom.hom n) := hd₀ n hn
        exact surjective_gradedAddHom_of_epi φ U.toOpens U.2 n)
      (hrad U.toOpens U.2)
  exact Eq.mpr (congrArg IsClosedImmersion h.isoPullback_inv_snd.symm)
    ((MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion h.isoPullback.inv _).mpr hcl)

/-- An eventually isomorphic morphism `φ : B ⟶ A` of graded quasi-coherent algebras satisfies the
radical-irrelevant condition on every affine open `U ⊆ X`. -/
theorem irrelevant_le_radical_map_of_eventually_isIso (φ : B ⟶ A)
    (hφ : ∃ d₀ : ℕ, ∀ n ≥ d₀, IsIso (φ.hom.hom n)) :
    ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        ((HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ U)).radical :=
  irrelevant_le_radical_map_of_eventually_epi φ <|
    let ⟨d₀, hd₀⟩ := hφ; ⟨d₀, fun n hn ↦ by have : IsIso (φ.hom.hom n) := hd₀ n hn; infer_instance⟩

/-- **Eventual isomorphism criterion.** If `φ_n : B_n ⟶ A_n` is an isomorphism of `𝒪_X`-modules
for all `n ≥ d₀`, then `relativeProjMapOfIrrelevantLERadical φ` is an isomorphism of schemes over
`X`. -/
theorem isIso_relativeProjMapOfIrrelevantLERadical_of_eventually_isIso (φ : B ⟶ A)
    (hφ : ∃ d₀ : ℕ, ∀ n ≥ d₀, IsIso (φ.hom.hom n))
    (hrad : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        ((HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ U)).radical :=
      irrelevant_le_radical_map_of_eventually_isIso φ hφ) :
    IsIso (relativeProjMapOfIrrelevantLERadical φ hrad) := by
  obtain ⟨d₀, hd₀⟩ := hφ
  rw [← MorphismProperty.isomorphisms.iff]
  refine IsZariskiLocalAtTarget.of_openCover (P := MorphismProperty.isomorphisms Scheme)
    B.relativeProjCover fun U ↦ ?_
  have h := isPullback_relativeProjMapOfIrrelevantLERadical φ hrad U
  have hiso : IsIso ((relativeProjFunctorMapOfIrrelevantLERadical φ hrad).app U) :=
    Proj.isIso_mapOfIrrelevantLERadical_of_eventually_bijective
      (CommMon.gradedSectionsGradedHom φ U.toOpens) d₀
      (fun n hn ↦ by
        have : IsIso (φ.hom.hom n) := hd₀ n hn
        exact bijective_gradedAddHom_of_isIso φ U.toOpens U.2 n)
      (hrad U.toOpens U.2)
  rw [MorphismProperty.isomorphisms.iff]
  exact Eq.mpr (congrArg IsIso h.isoPullback_inv_snd.symm)
    (IsIso.comp_isIso' h.isoPullback.isIso_inv hiso)

/-- Canonical scheme isomorphism `Proj_X(A) ≅ Proj_X(B)` induced by a morphism `φ : B ⟶ A` that
is an isomorphism in all degrees `n ≥ d₀`. -/
@[expose]
def relativeProjIsoOfEventuallyIsIso (φ : B ⟶ A)
    (hφ : ∃ d₀ : ℕ, ∀ n ≥ d₀, IsIso (φ.hom.hom n)) : A.relativeProj ≅ B.relativeProj :=
  @asIso _ _ _ _
    (relativeProjMapOfIrrelevantLERadical φ (irrelevant_le_radical_map_of_eventually_isIso φ hφ))
    (isIso_relativeProjMapOfIrrelevantLERadical_of_eventually_isIso φ hφ)

/-- The forward morphism of `relativeProjIsoOfEventuallyIsIso` is
`relativeProjMapOfIrrelevantLERadical`. -/
@[simp]
theorem relativeProjIsoOfEventuallyIsIso_hom (φ : B ⟶ A)
    (hφ : ∃ d₀ : ℕ, ∀ n ≥ d₀, IsIso (φ.hom.hom n)) :
    (relativeProjIsoOfEventuallyIsIso φ hφ).hom =
      relativeProjMapOfIrrelevantLERadical φ
        (irrelevant_le_radical_map_of_eventually_isIso φ hφ) := rfl

/-- The forward morphism of `relativeProjIsoOfEventuallyIsIso` lies over `X`. -/
@[reassoc]
theorem relativeProjIsoOfEventuallyIsIso_hom_relativeProjToBase (φ : B ⟶ A)
    (hφ : ∃ d₀ : ℕ, ∀ n ≥ d₀, IsIso (φ.hom.hom n)) :
    (relativeProjIsoOfEventuallyIsIso φ hφ).hom ≫ B.relativeProjToBase = A.relativeProjToBase :=
  relativeProjMapOfIrrelevantLERadical_relativeProjToBase φ
    (irrelevant_le_radical_map_of_eventually_isIso φ hφ)

/-- The inverse morphism of `relativeProjIsoOfEventuallyIsIso` lies over `X`. -/
@[reassoc (attr := simp)]
theorem relativeProjIsoOfEventuallyIsIso_inv_relativeProjToBase (φ : B ⟶ A)
    (hφ : ∃ d₀ : ℕ, ∀ n ≥ d₀, IsIso (φ.hom.hom n)) :
    (relativeProjIsoOfEventuallyIsIso φ hφ).inv ≫ A.relativeProjToBase = B.relativeProjToBase := by
  rw [Iso.inv_comp_eq, relativeProjIsoOfEventuallyIsIso_hom_relativeProjToBase]

end RadicalMap

end CategoryTheory.CommMon

/-! ### 2. `GradedQuasicoherentAlgebra` API -/

namespace TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

noncomputable section RadicalMap

variable {X : Scheme.{u}} {A B : GradedQuasicoherentAlgebra X}

/-- The radical-irrelevant global relative projective morphism of a morphism `φ : B ⟶ A` in
`GradedQuasicoherentAlgebra X`. -/
@[expose]
def relativeProjMapOfIrrelevantLERadical (φ : B ⟶ A)
    (hφ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading U) ≤
        ((HomogeneousIdeal.irrelevant (B.obj.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ.hom U)).radical) :
    A.obj.relativeProj ⟶ B.obj.relativeProj :=
  CommMon.relativeProjMapOfIrrelevantLERadical φ.hom hφ

/-- Definitional expansion of `GradedQuasicoherentAlgebra.relativeProjMapOfIrrelevantLERadical`. -/
theorem relativeProjMapOfIrrelevantLERadical_def (φ : B ⟶ A)
    (hφ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading U) ≤
        ((HomogeneousIdeal.irrelevant (B.obj.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ.hom U)).radical) :
    relativeProjMapOfIrrelevantLERadical φ hφ =
      CommMon.relativeProjMapOfIrrelevantLERadical φ.hom hφ := rfl

/-- Base compatibility for `GradedQuasicoherentAlgebra.relativeProjMapOfIrrelevantLERadical`. -/
@[reassoc (attr := simp)]
theorem relativeProjMapOfIrrelevantLERadical_relativeProjToBase (φ : B ⟶ A)
    (hφ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading U) ≤
        ((HomogeneousIdeal.irrelevant (B.obj.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ.hom U)).radical) :
    relativeProjMapOfIrrelevantLERadical φ hφ ≫ B.obj.relativeProjToBase =
      A.obj.relativeProjToBase :=
  CommMon.relativeProjMapOfIrrelevantLERadical_relativeProjToBase φ.hom hφ

end RadicalMap

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
