module

public import PaperLib.AlgebraicGeometry.RelativeProj.DegreeZero.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.Map

/-!
# Degree-Zero Algebra Factorization and Graded Isomorphism Functoriality for Relative `Proj`

When every homogeneous component `A.X n` of an `ℕ`-graded commutative `𝒪_X`-algebra `A` is
quasi-coherent, the degree-zero projections
`Proj (⨁ n, Γ(A.X n, U)) ⟶ Spec (A.gradedSectionsGrading U 0) ≅ Spec Γ(A.X 0, U)` glue across the
small affine Zariski site of `X` into a unique scheme morphism
`A.relativeProjToRelativeSpecZero : A.relativeProj ⟶ A.degreeZeroAlgebra.relativeSpec` factoring
`A.relativeProjToBase` through `A.degreeZeroAlgebra.relativeSpecToBase`, with Cartesian affine-chart
squares and contravariant naturality along graded algebra morphisms satisfying the irrelevant-ideal
condition. In particular, every isomorphism `B ≅ A` of graded quasi-coherent `𝒪_X`-algebras
satisfies the unradicalized irrelevant-ideal condition in both directions and induces a canonical
scheme isomorphism `A.relativeProj ≅ B.relativeProj` over both `Spec_X(A_0) ≅ Spec_X(B_0)` and `X`.

## Main declarations

* `CategoryTheory.CommMon.relativeProjToRelativeSpecZero`: canonical morphism
  `Proj_X(A) ⟶ Spec_X(A_0)` uniquely characterized on affine charts
  (`CategoryTheory.CommMon.relativeProjCover_f_relativeProjToRelativeSpecZero`,
  `CategoryTheory.CommMon.relativeProjToRelativeSpecZero_unique`), factoring `relativeProjToBase`
  (`CategoryTheory.CommMon.relativeProjToRelativeSpecZero_relativeSpecToBase`), forming Cartesian
  chart squares (`CategoryTheory.CommMon.isPullback_relativeProjCover_toRelativeSpecZero`), and
  natural in `A` (`CategoryTheory.CommMon.relativeProjMap_relativeProjToRelativeSpecZero`).
* `CategoryTheory.CommMon.irrelevant_le_map_of_isIso`,
  `CategoryTheory.CommMon.relativeProjIsoOfIso`,
  `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.objIsoOfIso`,
  `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.relativeProjIsoOfIso`: scheme isomorphisms
  of relative `Proj` induced by graded algebra isomorphisms, compatible with identities, inverses,
  compositions, `relativeProjToBase`, and `relativeProjToRelativeSpecZero`.
-/

public section

open CategoryTheory Limits Opposite

universe u

/-! ### Factorization through the degree-zero relative spectrum and isomorphism functoriality -/

namespace CategoryTheory.CommMon

open _root_.AlgebraicGeometry Scheme.AffineZariskiSite

private theorem projChartToSpecZero_toSectionsPresheaf {X : Scheme.{u}}
    (A : CommMon (GradedObject ℕ X.Modules)) (U : X.AffineZariskiSite) :
    Proj.toSpecZero (A.gradedSectionsGrading U.toOpens) ≫
        Spec.map (CommRingCat.ofHom (A.degreeZeroSectionsAlgEquiv U.toOpens).toRingHom) ≫
        Spec.map (A.degreeZeroAlgebra.toSectionsPresheaf.app (op U.toOpens)) =
      Proj.toSpecCoeff (A.gradedSectionsGrading U.toOpens) := by
  let θU := CommRingCat.ofHom (A.degreeZeroSectionsAlgEquiv U.toOpens).toRingHom
  let aU : CommRingCat.of Γ(X, U.toOpens) ⟶ CommRingCat.of Γ(A.degreeZeroAlgebra.X, U.toOpens) :=
    A.degreeZeroAlgebra.toSectionsPresheaf.app (op U.toOpens)
  have hcomm : aU ≫ θU =
      CommRingCat.ofHom (algebraMap Γ(X, U.toOpens) (A.gradedSectionsGrading U.toOpens 0)) := by
    have haU : aU = CommRingCat.ofHom (algebraMap Γ(X, U.toOpens)
        Γ(A.degreeZeroAlgebra.X, U.toOpens)) :=
      A.degreeZeroAlgebra.toSectionsPresheaf_app (op U.toOpens)
    rw [haU]
    exact CommRingCat.hom_ext <| RingHom.ext fun r ↦
      (A.degreeZeroSectionsAlgEquiv U.toOpens).commutes r
  exact (congrArg (Proj.toSpecZero (A.gradedSectionsGrading U.toOpens) ≫ ·)
    ((Spec.map_comp aU θU).symm.trans (congrArg Spec.map hcomm))).trans
    (Proj.toSpecCoeff_def (A.gradedSectionsGrading U.toOpens)).symm

noncomputable section Factorization

variable {X : Scheme.{u}} (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]

/-- Over an affine open `U` of `X`, the degree-zero projection of `Proj (⨁ n, Γ(A.X n, U))`
composed with `Spec (A.degreeZeroSectionsAlgEquiv U)`. -/
private def projChartToSpecZero (U : X.AffineZariskiSite) :
    Proj (A.gradedSectionsGrading U.toOpens) ⟶
      Spec (.of Γ(A.degreeZeroAlgebra.X, U.toOpens)) :=
  Proj.toSpecZero (A.gradedSectionsGrading U.toOpens) ≫
    Spec.map (CommRingCat.ofHom (A.degreeZeroSectionsAlgEquiv U.toOpens).toRingHom)

private theorem map_projChartToSpecZero {U V : X.AffineZariskiSite} (i : U ⟶ V) :
    A.relativeProjFunctor.map i ≫ projChartToSpecZero A V =
      projChartToSpecZero A U ≫ A.degreeZeroAlgebra.relativeSpecGluingData.functor.map i := by
  let f := A.restrictGradedSectionsGradedHom ((toOpensFunctor X).map i)
  let hf := A.irrelevant_le_map_restrictGradedSections_toOpensFunctor i
  let θV := CommRingCat.ofHom (A.degreeZeroSectionsAlgEquiv V.toOpens).toRingHom
  let θU := CommRingCat.ofHom (A.degreeZeroSectionsAlgEquiv U.toOpens).toRingHom
  let r₀ := CommRingCat.ofHom (A.degreeZeroAlgebra.restrictSections ((toOpensFunctor X).map i))
  have h1 : Proj.map f hf ≫ (Proj.toSpecZero (A.gradedSectionsGrading V.toOpens) ≫ Spec.map θV) =
      Proj.toSpecZero (A.gradedSectionsGrading U.toOpens) ≫
        (Spec.map (CommRingCat.ofHom f.gradedZeroRingHom) ≫ Spec.map θV) :=
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ Spec.map θV) (Proj.map_toSpecZero f hf)).trans (Category.assoc _ _ _)
  have h2 : θV ≫ CommRingCat.ofHom f.gradedZeroRingHom = r₀ ≫ θU :=
    CommRingCat.hom_ext <| RingHom.ext fun x ↦
      (A.degreeZeroSectionsAlgEquiv_restrictSections ((toOpensFunctor X).map i) x).symm
  have h3 : Spec.map (CommRingCat.ofHom f.gradedZeroRingHom) ≫ Spec.map θV =
      Spec.map θU ≫ Spec.map r₀ :=
    (Spec.map_comp _ _).symm.trans ((congrArg Spec.map h2).trans (Spec.map_comp _ _))
  exact h1.trans ((congrArg (Proj.toSpecZero _ ≫ ·) h3).trans (Category.assoc _ _ _).symm)

/-- Natural transformation from the gluing diagram of `A.relativeProj` to the gluing diagram of
`A.degreeZeroAlgebra.relativeSpec`, given chartwise by `projChartToSpecZero`. -/
private def relativeProjToRelativeSpecZeroNatTrans :
    A.relativeProjGluingData.functor ⟶ A.degreeZeroAlgebra.relativeSpecGluingData.functor where
  app U := projChartToSpecZero A U
  naturality _ _ i := map_projChartToSpecZero A i

/-- The canonical **degree-zero factorization morphism**
`q_A : Proj_X(A) ⟶ Spec_X(A_0)` from the relative projective spectrum of `A` to the relative
spectrum of its degree-zero algebra `A_0`. -/
def relativeProjToRelativeSpecZero : A.relativeProj ⟶ A.degreeZeroAlgebra.relativeSpec :=
  colimMap (relativeProjToRelativeSpecZeroNatTrans A)

/-- On the affine chart over `U : X.AffineZariskiSite`, `relativeProjToRelativeSpecZero` restricts
to `Proj.toSpecZero` followed by `Spec (degreeZeroSectionsAlgEquiv)` and the affine chart of
`Spec_X(A_0)`. -/
@[reassoc]
theorem relativeProjCover_f_relativeProjToRelativeSpecZero (U : X.AffineZariskiSite) :
    A.relativeProjCover.f U ≫ A.relativeProjToRelativeSpecZero =
      Proj.toSpecZero (A.gradedSectionsGrading U.toOpens) ≫
        Spec.map (CommRingCat.ofHom (A.degreeZeroSectionsAlgEquiv U.toOpens).toRingHom) ≫
        A.degreeZeroAlgebra.relativeSpecCover.f U :=
  (ι_colimMap (relativeProjToRelativeSpecZeroNatTrans A) U).trans (Category.assoc _ _ _)

/-- Uniqueness of the degree-zero factorization morphism: any scheme morphism
`q : A.relativeProj ⟶ A.degreeZeroAlgebra.relativeSpec` with the prescribed affine-chart
restrictions equals `A.relativeProjToRelativeSpecZero`. -/
theorem relativeProjToRelativeSpecZero_unique
    {q : A.relativeProj ⟶ A.degreeZeroAlgebra.relativeSpec}
    (hq : ∀ U : X.AffineZariskiSite,
      A.relativeProjCover.f U ≫ q =
        Proj.toSpecZero (A.gradedSectionsGrading U.toOpens) ≫
          Spec.map (CommRingCat.ofHom (A.degreeZeroSectionsAlgEquiv U.toOpens).toRingHom) ≫
          A.degreeZeroAlgebra.relativeSpecCover.f U) :
    q = A.relativeProjToRelativeSpecZero :=
  A.relativeProjCover.hom_ext _ _ fun U ↦
    (hq U).trans (A.relativeProjCover_f_relativeProjToRelativeSpecZero U).symm

/-- **Structure-morphism factorization**: composing `A.relativeProjToRelativeSpecZero` with the
affine structure morphism `A.degreeZeroAlgebra.relativeSpecToBase` recovers `A.relativeProjToBase`.
-/
@[reassoc (attr := simp)]
theorem relativeProjToRelativeSpecZero_relativeSpecToBase :
    A.relativeProjToRelativeSpecZero ≫ A.degreeZeroAlgebra.relativeSpecToBase =
      A.relativeProjToBase :=
  A.relativeProjCover.hom_ext _ _ fun (U : X.AffineZariskiSite) ↦ by
    let pZ := Proj.toSpecZero (A.gradedSectionsGrading U.toOpens)
    let sθ := Spec.map (CommRingCat.ofHom (A.degreeZeroSectionsAlgEquiv U.toOpens).toRingHom)
    let ι₀ : Spec (.of Γ(A.degreeZeroAlgebra.X, U.toOpens)) ⟶ A.degreeZeroAlgebra.relativeSpec :=
      A.degreeZeroAlgebra.relativeSpecCover.f U
    let sa : Spec (.of Γ(A.degreeZeroAlgebra.X, U.toOpens)) ⟶ Spec (.of Γ(X, U.toOpens)) :=
      Spec.map (A.degreeZeroAlgebra.toSectionsPresheaf.app (op U.toOpens))
    have h1 : A.relativeProjCover.f U ≫
        (A.relativeProjToRelativeSpecZero ≫ A.degreeZeroAlgebra.relativeSpecToBase) =
        pZ ≫ sθ ≫ (ι₀ ≫ A.degreeZeroAlgebra.relativeSpecToBase) :=
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ A.degreeZeroAlgebra.relativeSpecToBase)
          (A.relativeProjCover_f_relativeProjToRelativeSpecZero U)).trans <|
          (Category.assoc _ _ _).trans (congrArg (pZ ≫ ·) (Category.assoc _ _ _))
    have h2 : pZ ≫ sθ ≫ (sa ≫ U.2.fromSpec) =
        (pZ ≫ sθ ≫ sa) ≫ U.2.fromSpec :=
      (congrArg (pZ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
    exact h1.trans <|
      (congrArg (pZ ≫ sθ ≫ ·)
        (A.degreeZeroAlgebra.relativeSpecCover_f_relativeSpecToBase U)).trans <|
        h2.trans <|
          (congrArg (· ≫ U.2.fromSpec) (projChartToSpecZero_toSectionsPresheaf A U)).trans
            (A.relativeProjCover_f_relativeProjToBase U).symm

/-- **Cartesian affine-chart square**: for every `U : X.AffineZariskiSite`, the chart
`Proj (⨁ n, Γ(A.X n, U))` is the fiber product of `A.relativeProjToRelativeSpecZero` with the
affine chart `Spec Γ(A_0, U) ⟶ Spec_X(A_0)`. -/
theorem isPullback_relativeProjCover_toRelativeSpecZero (U : X.AffineZariskiSite) :
    IsPullback
      (Proj.toSpecZero (A.gradedSectionsGrading U.toOpens) ≫
        Spec.map (CommRingCat.ofHom (A.degreeZeroSectionsAlgEquiv U.toOpens).toRingHom))
      (A.relativeProjCover.f U)
      (A.degreeZeroAlgebra.relativeSpecCover.f U)
      A.relativeProjToRelativeSpecZero := by
  have houter := A.isPullback_relativeProjCover U
  rw [← A.relativeProjToRelativeSpecZero_relativeSpecToBase,
    ← projChartToSpecZero_toSectionsPresheaf A U, ← Category.assoc, Category.assoc] at houter
  exact IsPullback.of_right houter
    (Category.assoc _ _ _ |>.symm.trans
      (A.relativeProjCover_f_relativeProjToRelativeSpecZero U).symm)
    (A.degreeZeroAlgebra.isPullback_relativeSpecCover U)

end Factorization

noncomputable section NaturalityAndIso

variable {X : Scheme.{u}} {A B C : CommMon (GradedObject ℕ X.Modules)}

private theorem chart_relativeProjMap_toRelativeSpecZero (φ : B ⟶ A) (U : X.Opens)
    (hU : HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
      (HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
        (CommMon.gradedSectionsGradedHom φ U)) :
    Proj.map (CommMon.gradedSectionsGradedHom φ U) hU ≫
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
  have h1 : Proj.map f hU ≫ (Proj.toSpecZero (B.gradedSectionsGrading U) ≫ Spec.map θB) =
      Proj.toSpecZero (A.gradedSectionsGrading U) ≫
        (Spec.map (CommRingCat.ofHom f.gradedZeroRingHom) ≫ Spec.map θB) :=
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ Spec.map θB) (Proj.map_toSpecZero f hU)).trans (Category.assoc _ _ _)
  have h2 : θB ≫ CommRingCat.ofHom f.gradedZeroRingHom = sφ ≫ θA :=
    CommRingCat.hom_ext <| RingHom.ext fun x ↦
      (degreeZeroSectionsAlgEquiv_sectionsAlgHom φ U x).symm
  have h3 : Spec.map (CommRingCat.ofHom f.gradedZeroRingHom) ≫ Spec.map θB =
      Spec.map θA ≫ Spec.map sφ :=
    (Spec.map_comp _ _).symm.trans ((congrArg Spec.map h2).trans (Spec.map_comp _ _))
  exact h1.trans (congrArg (Proj.toSpecZero _ ≫ ·) h3)

/-- **Naturality of the degree-zero factorization**: for any graded algebra morphism `φ : B ⟶ A`
satisfying the irrelevant-ideal condition on affine opens, `CommMon.relativeProjMap φ hφ` commutes
with `relativeProjToRelativeSpecZero` and `CommMon.relativeSpecMap` on degree zero. -/
theorem relativeProjMap_relativeProjToRelativeSpecZero
    [∀ n, (A.X n).IsQuasicoherent] [∀ n, (B.X n).IsQuasicoherent] (φ : B ⟶ A)
    (hφ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        (HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ U)) :
    CommMon.relativeProjMap φ hφ ≫ B.relativeProjToRelativeSpecZero =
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
  let pm := Proj.map (CommMon.gradedSectionsGradedHom φ U.toOpens) (hφ U.toOpens U.2)
  have h0 : A.relativeProjCover.f U ≫ CommMon.relativeProjMap φ hφ =
      pm ≫ B.relativeProjCover.f U :=
    (CommMon.relativeProjCover_f_relativeProjMap φ hφ U).trans
      (congrArg (· ≫ B.relativeProjCover.f U) (CommMon.relativeProjFunctorMap_app φ hφ U))
  have h1 : A.relativeProjCover.f U ≫
      (CommMon.relativeProjMap φ hφ ≫ B.relativeProjToRelativeSpecZero) =
      pm ≫ (pZB ≫ sθB ≫ ιB₀) :=
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ B.relativeProjToRelativeSpecZero) h0).trans <|
        (Category.assoc _ _ _).trans
          (congrArg (pm ≫ ·) (B.relativeProjCover_f_relativeProjToRelativeSpecZero U))
  have h2 : pm ≫ (pZB ≫ sθB ≫ ιB₀) = (pm ≫ (pZB ≫ sθB)) ≫ ιB₀ :=
    (congrArg (pm ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
  have h3 : (pZA ≫ sθA ≫ sφ) ≫ ιB₀ = pZA ≫ sθA ≫ (sφ ≫ ιB₀) :=
    (Category.assoc _ _ _).trans (congrArg (pZA ≫ ·) (Category.assoc _ _ _))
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
  exact h1.trans <| h2.trans <|
    (congrArg (· ≫ ιB₀)
      (chart_relativeProjMap_toRelativeSpecZero φ U.toOpens (hφ U.toOpens U.2))).trans <|
      h3.trans <| (congrArg (pZA ≫ sθA ≫ ·) h4.symm).trans h5

/-- Reassociated form of `relativeProjMap_relativeProjToRelativeSpecZero`. -/
theorem relativeProjMap_relativeProjToRelativeSpecZero_assoc
    [∀ n, (A.X n).IsQuasicoherent] [∀ n, (B.X n).IsQuasicoherent] (φ : B ⟶ A)
    (hφ : ∀ U : X.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
        (HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
          (CommMon.gradedSectionsGradedHom φ U))
    {Y : Scheme.{u}} (g : B.degreeZeroAlgebra.relativeSpec ⟶ Y) :
    CommMon.relativeProjMap φ hφ ≫ B.relativeProjToRelativeSpecZero ≫ g =
      A.relativeProjToRelativeSpecZero ≫
        CommMon.relativeSpecMap (CommMon.degreeZeroAlgebraFunctor.map φ) ≫ g :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ g) (relativeProjMap_relativeProjToRelativeSpecZero φ hφ)).trans
      (Category.assoc _ _ _))

/-- Every isomorphism `φ : B ⟶ A` of `ℕ`-graded commutative `𝒪_X`-algebras satisfies the
unradicalized irrelevant-ideal condition `A(U)_+ ≤ B(U)_+.map φ_U` on every open `U ⊆ X`. -/
theorem irrelevant_le_map_of_isIso (φ : B ⟶ A) [IsIso φ] (U : X.Opens) :
    HomogeneousIdeal.irrelevant (A.gradedSectionsGrading U) ≤
      (HomogeneousIdeal.irrelevant (B.gradedSectionsGrading U)).map
        (CommMon.gradedSectionsGradedHom φ U) := by
  refine HomogeneousIdeal.irrelevant_le_map_of_surjective _ fun a ↦ ⟨gradedSectionsMap (inv φ) U a,
    ?_⟩
  rw [gradedSectionsGradedHom_apply, ← AlgHom.comp_apply, ← gradedSectionsMap_comp,
    IsIso.inv_hom_id, gradedSectionsMap_id, AlgHom.id_apply]

/-- Canonical scheme isomorphism `Proj_X(A) ≅ Proj_X(B)` induced by an isomorphism `e : B ≅ A` of
graded quasi-coherent `𝒪_X`-algebras. -/
@[expose]
def relativeProjIsoOfIso [∀ n, (A.X n).IsQuasicoherent] [∀ n, (B.X n).IsQuasicoherent]
    (e : B ≅ A) : A.relativeProj ≅ B.relativeProj where
  hom := CommMon.relativeProjMap e.hom (fun U _ ↦ irrelevant_le_map_of_isIso e.hom U)
  inv := CommMon.relativeProjMap e.inv (fun U _ ↦ irrelevant_le_map_of_isIso e.inv U)
  hom_inv_id := by
    rw [← CommMon.relativeProjMap_comp e.inv e.hom
      (fun U _ ↦ irrelevant_le_map_of_isIso e.inv U)
      (fun U _ ↦ irrelevant_le_map_of_isIso e.hom U)
      (fun U _ ↦ irrelevant_le_map_of_isIso (e.inv ≫ e.hom) U)]
    convert CommMon.relativeProjMap_id
      (fun U _ ↦ irrelevant_le_map_of_isIso (𝟙 A) U)
    exact e.inv_hom_id
  inv_hom_id := by
    rw [← CommMon.relativeProjMap_comp e.hom e.inv
      (fun U _ ↦ irrelevant_le_map_of_isIso e.hom U)
      (fun U _ ↦ irrelevant_le_map_of_isIso e.inv U)
      (fun U _ ↦ irrelevant_le_map_of_isIso (e.hom ≫ e.inv) U)]
    convert CommMon.relativeProjMap_id
      (fun U _ ↦ irrelevant_le_map_of_isIso (𝟙 B) U)
    exact e.hom_inv_id

/-- Forward morphism of `CommMon.relativeProjIsoOfIso`. -/
theorem relativeProjIsoOfIso_hom [∀ n, (A.X n).IsQuasicoherent] [∀ n, (B.X n).IsQuasicoherent]
    (e : B ≅ A) :
    (CommMon.relativeProjIsoOfIso e).hom =
      CommMon.relativeProjMap e.hom (fun U _ ↦ irrelevant_le_map_of_isIso e.hom U) :=
  rfl

/-- Inverse morphism of `CommMon.relativeProjIsoOfIso`. -/
theorem relativeProjIsoOfIso_inv [∀ n, (A.X n).IsQuasicoherent] [∀ n, (B.X n).IsQuasicoherent]
    (e : B ≅ A) :
    (CommMon.relativeProjIsoOfIso e).inv =
      CommMon.relativeProjMap e.inv (fun U _ ↦ irrelevant_le_map_of_isIso e.inv U) :=
  rfl

/-- `CommMon.relativeProjIsoOfIso` sends `Iso.refl A` to `Iso.refl A.relativeProj`. -/
@[simp]
theorem relativeProjIsoOfIso_refl [∀ n, (A.X n).IsQuasicoherent] :
    CommMon.relativeProjIsoOfIso (Iso.refl A) = Iso.refl A.relativeProj := by
  ext
  exact CommMon.relativeProjMap_id _

/-- `CommMon.relativeProjIsoOfIso` commutes with `Iso.symm`. -/
@[simp]
theorem relativeProjIsoOfIso_symm [∀ n, (A.X n).IsQuasicoherent] [∀ n, (B.X n).IsQuasicoherent]
    (e : B ≅ A) :
    CommMon.relativeProjIsoOfIso e.symm = (CommMon.relativeProjIsoOfIso e).symm :=
  rfl

/-- `CommMon.relativeProjIsoOfIso` reverses composition of graded algebra isomorphisms. -/
@[simp]
theorem relativeProjIsoOfIso_trans [∀ n, (A.X n).IsQuasicoherent] [∀ n, (B.X n).IsQuasicoherent]
    [∀ n, (C.X n).IsQuasicoherent] (e₁ : C ≅ B) (e₂ : B ≅ A) :
    CommMon.relativeProjIsoOfIso (e₁ ≪≫ e₂) =
      CommMon.relativeProjIsoOfIso e₂ ≪≫ CommMon.relativeProjIsoOfIso e₁ := by
  ext
  exact CommMon.relativeProjMap_comp e₁.hom e₂.hom _ _ _

/-- The forward morphism of `CommMon.relativeProjIsoOfIso` commutes with `relativeProjToBase`. -/
@[reassoc (attr := simp)]
theorem relativeProjIsoOfIso_hom_relativeProjToBase [∀ n, (A.X n).IsQuasicoherent]
    [∀ n, (B.X n).IsQuasicoherent] (e : B ≅ A) :
    (CommMon.relativeProjIsoOfIso e).hom ≫ B.relativeProjToBase = A.relativeProjToBase :=
  CommMon.relativeProjMap_relativeProjToBase e.hom _

/-- The inverse morphism of `CommMon.relativeProjIsoOfIso` commutes with `relativeProjToBase`. -/
@[reassoc (attr := simp)]
theorem relativeProjIsoOfIso_inv_relativeProjToBase [∀ n, (A.X n).IsQuasicoherent]
    [∀ n, (B.X n).IsQuasicoherent] (e : B ≅ A) :
    (CommMon.relativeProjIsoOfIso e).inv ≫ A.relativeProjToBase = B.relativeProjToBase :=
  CommMon.relativeProjMap_relativeProjToBase e.inv _

/-- The forward morphism of `CommMon.relativeProjIsoOfIso` commutes with
`relativeProjToRelativeSpecZero`. -/
@[simp]
theorem relativeProjIsoOfIso_hom_relativeProjToRelativeSpecZero [∀ n, (A.X n).IsQuasicoherent]
    [∀ n, (B.X n).IsQuasicoherent] (e : B ≅ A) :
    (CommMon.relativeProjIsoOfIso e).hom ≫ B.relativeProjToRelativeSpecZero =
      A.relativeProjToRelativeSpecZero ≫
        CommMon.relativeSpecMap (CommMon.degreeZeroAlgebraFunctor.map e.hom) :=
  CommMon.relativeProjMap_relativeProjToRelativeSpecZero e.hom _

/-- Reassociated form of `relativeProjIsoOfIso_hom_relativeProjToRelativeSpecZero`. -/
@[simp]
theorem relativeProjIsoOfIso_hom_relativeProjToRelativeSpecZero_assoc
    [∀ n, (A.X n).IsQuasicoherent] [∀ n, (B.X n).IsQuasicoherent] (e : B ≅ A)
    {Y : Scheme.{u}} (g : B.degreeZeroAlgebra.relativeSpec ⟶ Y) :
    (CommMon.relativeProjIsoOfIso e).hom ≫ B.relativeProjToRelativeSpecZero ≫ g =
      A.relativeProjToRelativeSpecZero ≫
        CommMon.relativeSpecMap (CommMon.degreeZeroAlgebraFunctor.map e.hom) ≫ g :=
  CommMon.relativeProjMap_relativeProjToRelativeSpecZero_assoc e.hom _ g

/-- The inverse morphism of `CommMon.relativeProjIsoOfIso` commutes with
`relativeProjToRelativeSpecZero`. -/
@[simp]
theorem relativeProjIsoOfIso_inv_relativeProjToRelativeSpecZero [∀ n, (A.X n).IsQuasicoherent]
    [∀ n, (B.X n).IsQuasicoherent] (e : B ≅ A) :
    (CommMon.relativeProjIsoOfIso e).inv ≫ A.relativeProjToRelativeSpecZero =
      B.relativeProjToRelativeSpecZero ≫
        CommMon.relativeSpecMap (CommMon.degreeZeroAlgebraFunctor.map e.inv) :=
  CommMon.relativeProjMap_relativeProjToRelativeSpecZero e.inv _

/-- Reassociated form of `relativeProjIsoOfIso_inv_relativeProjToRelativeSpecZero`. -/
@[simp]
theorem relativeProjIsoOfIso_inv_relativeProjToRelativeSpecZero_assoc
    [∀ n, (A.X n).IsQuasicoherent] [∀ n, (B.X n).IsQuasicoherent] (e : B ≅ A)
    {Y : Scheme.{u}} (g : A.degreeZeroAlgebra.relativeSpec ⟶ Y) :
    (CommMon.relativeProjIsoOfIso e).inv ≫ A.relativeProjToRelativeSpecZero ≫ g =
      B.relativeProjToRelativeSpecZero ≫
        CommMon.relativeSpecMap (CommMon.degreeZeroAlgebraFunctor.map e.inv) ≫ g :=
  CommMon.relativeProjMap_relativeProjToRelativeSpecZero_assoc e.inv _ g

end NaturalityAndIso

end CategoryTheory.CommMon

namespace TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra

open _root_.AlgebraicGeometry

noncomputable section IsoFunctoriality

variable {X : Scheme.{u}} {A B C : GradedQuasicoherentAlgebra X}

/-- The underlying `CommMon` isomorphism extracted from an isomorphism `e : B ≅ A` in
`GradedQuasicoherentAlgebra X`. -/
@[expose]
def objIsoOfIso (e : B ≅ A) : B.obj ≅ A.obj where
  hom := e.hom.hom
  inv := e.inv.hom
  hom_inv_id := congrArg (fun f : B ⟶ B ↦ f.hom) e.hom_inv_id
  inv_hom_id := congrArg (fun f : A ⟶ A ↦ f.hom) e.inv_hom_id

/-- Forward morphism of `objIsoOfIso`. -/
@[simp]
theorem objIsoOfIso_hom (e : B ≅ A) : (objIsoOfIso e).hom = e.hom.hom :=
  rfl

/-- Inverse morphism of `objIsoOfIso`. -/
@[simp]
theorem objIsoOfIso_inv (e : B ≅ A) : (objIsoOfIso e).inv = e.inv.hom :=
  rfl

/-- Canonical scheme isomorphism `Proj_X(A) ≅ Proj_X(B)` induced by an isomorphism `e : B ≅ A` in
`GradedQuasicoherentAlgebra X`. -/
@[expose]
def relativeProjIsoOfIso (e : B ≅ A) : A.obj.relativeProj ≅ B.obj.relativeProj :=
  CommMon.relativeProjIsoOfIso (objIsoOfIso e)

/-- Forward morphism of `GradedQuasicoherentAlgebra.relativeProjIsoOfIso`. -/
theorem relativeProjIsoOfIso_hom (e : B ≅ A) :
    (relativeProjIsoOfIso e).hom =
      CommMon.relativeProjMap e.hom.hom
        (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso (objIsoOfIso e).hom U) :=
  rfl

/-- Inverse morphism of `GradedQuasicoherentAlgebra.relativeProjIsoOfIso`. -/
theorem relativeProjIsoOfIso_inv (e : B ≅ A) :
    (relativeProjIsoOfIso e).inv =
      CommMon.relativeProjMap e.inv.hom
        (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso (objIsoOfIso e).inv U) :=
  rfl

/-- `GradedQuasicoherentAlgebra.relativeProjIsoOfIso` preserves identity isomorphisms. -/
@[simp]
theorem relativeProjIsoOfIso_refl (A : GradedQuasicoherentAlgebra X) :
    relativeProjIsoOfIso (Iso.refl A) = Iso.refl A.obj.relativeProj := by
  ext
  exact CommMon.relativeProjMap_id _

/-- `GradedQuasicoherentAlgebra.relativeProjIsoOfIso` commutes with `Iso.symm`. -/
@[simp]
theorem relativeProjIsoOfIso_symm (e : B ≅ A) :
    relativeProjIsoOfIso e.symm = (relativeProjIsoOfIso e).symm :=
  rfl

/-- `GradedQuasicoherentAlgebra.relativeProjIsoOfIso` reverses composition of isomorphisms. -/
@[simp]
theorem relativeProjIsoOfIso_trans (e₁ : C ≅ B) (e₂ : B ≅ A) :
    relativeProjIsoOfIso (e₁ ≪≫ e₂) = relativeProjIsoOfIso e₂ ≪≫ relativeProjIsoOfIso e₁ := by
  ext
  exact CommMon.relativeProjMap_comp e₁.hom.hom e₂.hom.hom _ _ _

/-- The forward morphism of `GradedQuasicoherentAlgebra.relativeProjIsoOfIso` commutes with
`relativeProjToBase`. -/
@[reassoc (attr := simp)]
theorem relativeProjIsoOfIso_hom_relativeProjToBase (e : B ≅ A) :
    (relativeProjIsoOfIso e).hom ≫ B.obj.relativeProjToBase = A.obj.relativeProjToBase :=
  CommMon.relativeProjMap_relativeProjToBase e.hom.hom _

/-- The inverse morphism of `GradedQuasicoherentAlgebra.relativeProjIsoOfIso` commutes with
`relativeProjToBase`. -/
@[reassoc (attr := simp)]
theorem relativeProjIsoOfIso_inv_relativeProjToBase (e : B ≅ A) :
    (relativeProjIsoOfIso e).inv ≫ A.obj.relativeProjToBase = B.obj.relativeProjToBase :=
  CommMon.relativeProjMap_relativeProjToBase e.inv.hom _

/-- The forward morphism of `GradedQuasicoherentAlgebra.relativeProjIsoOfIso` commutes with
`relativeProjToRelativeSpecZero`. -/
@[simp]
theorem relativeProjIsoOfIso_hom_relativeProjToRelativeSpecZero (e : B ≅ A) :
    (relativeProjIsoOfIso e).hom ≫ B.obj.relativeProjToRelativeSpecZero =
      A.obj.relativeProjToRelativeSpecZero ≫
        CommMon.relativeSpecMap (CommMon.degreeZeroAlgebraFunctor.map e.hom.hom) :=
  CommMon.relativeProjMap_relativeProjToRelativeSpecZero (objIsoOfIso e).hom _

/-- Reassociated form of `relativeProjIsoOfIso_hom_relativeProjToRelativeSpecZero`. -/
@[simp]
theorem relativeProjIsoOfIso_hom_relativeProjToRelativeSpecZero_assoc (e : B ≅ A)
    {Y : Scheme.{u}} (g : B.obj.degreeZeroAlgebra.relativeSpec ⟶ Y) :
    (relativeProjIsoOfIso e).hom ≫ B.obj.relativeProjToRelativeSpecZero ≫ g =
      A.obj.relativeProjToRelativeSpecZero ≫
        CommMon.relativeSpecMap (CommMon.degreeZeroAlgebraFunctor.map e.hom.hom) ≫ g :=
  CommMon.relativeProjMap_relativeProjToRelativeSpecZero_assoc (objIsoOfIso e).hom _ g

/-- The inverse morphism of `GradedQuasicoherentAlgebra.relativeProjIsoOfIso` commutes with
`relativeProjToRelativeSpecZero`. -/
@[simp]
theorem relativeProjIsoOfIso_inv_relativeProjToRelativeSpecZero (e : B ≅ A) :
    (relativeProjIsoOfIso e).inv ≫ A.obj.relativeProjToRelativeSpecZero =
      B.obj.relativeProjToRelativeSpecZero ≫
        CommMon.relativeSpecMap (CommMon.degreeZeroAlgebraFunctor.map e.inv.hom) :=
  CommMon.relativeProjMap_relativeProjToRelativeSpecZero (objIsoOfIso e).inv _

/-- Reassociated form of `relativeProjIsoOfIso_inv_relativeProjToRelativeSpecZero`. -/
@[simp]
theorem relativeProjIsoOfIso_inv_relativeProjToRelativeSpecZero_assoc (e : B ≅ A)
    {Y : Scheme.{u}} (g : A.obj.degreeZeroAlgebra.relativeSpec ⟶ Y) :
    (relativeProjIsoOfIso e).inv ≫ A.obj.relativeProjToRelativeSpecZero ≫ g =
      B.obj.relativeProjToRelativeSpecZero ≫
        CommMon.relativeSpecMap (CommMon.degreeZeroAlgebraFunctor.map e.inv.hom) ≫ g :=
  CommMon.relativeProjMap_relativeProjToRelativeSpecZero_assoc (objIsoOfIso e).inv _ g

end IsoFunctoriality

end TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
