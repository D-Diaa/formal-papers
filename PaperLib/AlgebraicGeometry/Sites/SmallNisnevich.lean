module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Henselization
public import TauCeti.AlgebraicGeometry.Sites.Nisnevich.Basic

import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import Mathlib.CategoryTheory.Sites.Subcanonical
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Henselian
import TauCeti.AlgebraicGeometry.Sites.EtaleSepClosed
import TauCeti.AlgebraicGeometry.Sites.Nisnevich.Henselization
import TauCeti.RingTheory.Etale.AdjoinRoot
import TauCeti.RingTheory.Henselization.Map

/-!
# The Small Affine Nisnevich Subsite, Sheafification, and Henselian Points

This module develops the small affine Nisnevich site of a scheme $S$, establishes $1$-hypercover
density of the affine inclusion $\mathrm{Spec}_S : S_{\text{ét}}^{\mathrm{aff}} \hookrightarrow
S_{\text{ét}}$ for the small Nisnevich topology, constructs sheafification and the equivalence of
sheaf categories between the small affine Nisnevich site and the small Nisnevich site, introduces
Henselian fiber functors and points of $S_{\mathrm{Nis}}$ producing a small conservative family of
points, and proves that over any Henselian local ring $R$ the small Nisnevich site of
$\mathrm{Spec}(R)$ is a local site with exact global sections and vanishing higher Nisnevich
cohomology:

1. **Continuity and subcanonicality**: `(Etale.forget S).IsContinuous S.smallNisnevichTopology
   (nisnevichTopology.over S)` and `S.smallNisnevichTopology.Subcanonical`.
2. **Small affine Nisnevich site and $1$-hypercover density**:
   `AffineEtale.nisnevichTopology S` is the Grothendieck topology on `S.AffineEtale` induced along
   `AffineEtale.Spec S` from `S.smallNisnevichTopology`. Using affine Zariski open covers (which are
   Nisnevich coverings), `AffineEtale.Spec S` is cover-dense, defines a dense subsite, and satisfies
   `Functor.IsOneHypercoverDense.{u}`.
3. **Sheafification, sheaf equivalence, and Grothendieck abelian structure**:
   For concrete coefficient categories `A` in the same morphism universe with limits, colimits, and
   filtered-colimit/limit-preserving conservative forgetful functor, both
   `AffineEtale.nisnevichTopology S` and `S.smallNisnevichTopology` satisfy `HasSheafify` and
   `WEqualsLocallyBijective`, pushforward along `AffineEtale.Spec S` induces the equivalence
   `AffineEtale.nisnevichSheafEquiv : Sheaf (AffineEtale.nisnevichTopology S) A ≌
   Sheaf S.smallNisnevichTopology A`, and when `A` is Grothendieck abelian both sheaf categories are
   Grothendieck abelian.
4. **Henselian points and enough points**:
   Every morphism `h : Spec (.of H) ⟶ S` from the spectrum of a Henselian local commutative ring
   `H` defines a point `pointSmallNisnevich h` of `S.smallNisnevichTopology` with fiber functor
   `Etale.forget S ⋙ coyoneda.obj (op (Over.mk h))`. In particular, Henselizations of stalks define
   `pointSmallNisnevichAt U u`. Indexing over `S.AffineEtale` or its `u`-small model
   `SmallModel.{u} S.AffineEtale` yields conservative families of points, establishing
   `GrothendieckTopology.HasEnoughPoints.{u} S.smallNisnevichTopology`.
5. **Corepresentable stalks, local site property, and cohomology vanishing over Henselian local
   rings**:
   When `h : Spec (.of H) ⟶ S` is étale, `(pointSmallNisnevich h).fiber` is corepresentable by
   `Etale.mk h`, identifying presheaf and sheaf stalks with sections over `Etale.mk h`. For any
   Henselian local commutative ring `R`, `(Spec (.of R)).smallNisnevichTopology` is a local site,
   global sections on abelian sheaves are left adjoint to the coconstant sheaf functor (hence
   preserve epimorphisms, finite limits, and finite colimits), and `F.H (n + 1)` is a subsingleton
   for every abelian Nisnevich sheaf `F` and `n : ℕ`. Over the nontrivial field `ℚ`,
   `(Spec (.of ℚ)).smallNisnevichTopology` is a local site whereas
   `(Spec (.of ℚ)).smallEtaleTopology` is not a local site.

## Main declarations

- `AlgebraicGeometry.Scheme.instIsContinuousForgetSmallNisnevichTopologyOver`
- `AlgebraicGeometry.Scheme.instSubcanonicalSmallNisnevichTopology`
- `AlgebraicGeometry.Scheme.AffineEtale.nisnevichTopology`,
  `AlgebraicGeometry.Scheme.AffineEtale.nisnevichTopology_def`
- `AlgebraicGeometry.Scheme.AffineEtale.instIsCoverDenseSpecSmallNisnevichTopology`,
  `AlgebraicGeometry.Scheme.AffineEtale.instIsDenseSubsiteNisnevichSpec`,
  `AlgebraicGeometry.Scheme.AffineEtale.instIsOneHypercoverDenseNisnevichSpec`
- `AlgebraicGeometry.Scheme.AffineEtale.nisnevichSheafEquiv`,
  `AlgebraicGeometry.Scheme.isGrothendieckAbelian_sheaf_affineNisnevichTopology`,
  `AlgebraicGeometry.Scheme.isGrothendieckAbelian_sheaf_smallNisnevichTopology`
- `AlgebraicGeometry.Scheme.pointSmallNisnevich`,
  `AlgebraicGeometry.Scheme.pointSmallNisnevich_fiber`,
  `AlgebraicGeometry.Scheme.pointSmallNisnevichAt`,
  `AlgebraicGeometry.Scheme.pointSmallNisnevichAt_def`
- `AlgebraicGeometry.Scheme.exists_fromSpecHenselization_comp_eq_of_isOpenImmersion`,
  `AlgebraicGeometry.Scheme.isConservativeFamilyOfPoints_pointSmallNisnevichAt`,
  `AlgebraicGeometry.Scheme.isConservativeFamilyOfPoints_pointSmallNisnevichAt_smallModel`,
  `AlgebraicGeometry.Scheme.instHasEnoughPointsSmallNisnevichTopology`
- `AlgebraicGeometry.Scheme.pointSmallNisnevichFiberCorepresentableBy`,
  `AlgebraicGeometry.Scheme.mem_of_mem_smallNisnevichTopology`,
  `AlgebraicGeometry.Scheme.pointSmallNisnevichPresheafFiberIso`,
  `AlgebraicGeometry.Scheme.pointSmallNisnevichPresheafFiberNatIso`,
  `AlgebraicGeometry.Scheme.pointSmallNisnevichSheafFiberIso`
- `AlgebraicGeometry.Scheme.isLocalSite_smallNisnevichTopology`,
  `AlgebraicGeometry.Scheme.instIsLeftAdjointGammaSmallNisnevichTopology`,
  `AlgebraicGeometry.Scheme.instPreservesEpimorphismsGammaSmallNisnevichTopology`,
  `AlgebraicGeometry.Scheme.instPreservesFiniteLimitsGammaSmallNisnevichTopology`,
  `AlgebraicGeometry.Scheme.instPreservesFiniteColimitsGammaSmallNisnevichTopology`,
  `AlgebraicGeometry.Scheme.subsingleton_H_succ_smallNisnevichTopology`
- `AlgebraicGeometry.Scheme.isLocalSite_smallNisnevichTopology_rat`,
  `AlgebraicGeometry.Scheme.not_isLocalSite_smallEtaleTopology_rat`,
  `AlgebraicGeometry.Scheme.exists_nontrivial_isLocalSite_smallNisnevich_not_etale`
-/

public noncomputable section

universe w u u'

open CategoryTheory Opposite Limits IsLocalRing Polynomial TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

/-! ### Continuity and Subcanonicality of the Small Nisnevich Site -/

/-- The forgetful functor from schemes étale over `S` to `Over S` is continuous from the small
Nisnevich topology on `S.Etale` to the localized big Nisnevich topology on `Over S`. -/
instance instIsContinuousForgetSmallNisnevichTopologyOver (S : Scheme.{u}) :
    (Etale.forget S).IsContinuous S.smallNisnevichTopology (nisnevichTopology.over S) := by
  have : MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.ContainsIdentities (@Etale : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  rw [smallNisnevichTopology_eq_toGrothendieck]
  exact MorphismProperty.isContinuous_comap_forget _
    (nisnevichPrecoverage_le_etalePrecoverage.trans inf_le_right)

/-- Representable presheaves on the small Nisnevich site of a scheme `S` are sheaves. -/
instance instSubcanonicalSmallNisnevichTopology (S : Scheme.{u}) :
    S.smallNisnevichTopology.Subcanonical :=
  GrothendieckTopology.subcanonical_of_full_of_faithful (Etale.forget S) _
    (nisnevichTopology.over S)

/-! ### The Small Affine Nisnevich Site and 1-Hypercover Density -/

namespace AffineEtale

/-- The small affine Nisnevich topology on `S.AffineEtale` is the Grothendieck topology induced
along `AffineEtale.Spec S` from the small Nisnevich topology on `S.Etale`. -/
def nisnevichTopology (S : Scheme.{u}) : GrothendieckTopology S.AffineEtale :=
  (AffineEtale.Spec S).inducedTopology S.smallNisnevichTopology

/-- Definitional expansion of `AffineEtale.nisnevichTopology`. -/
theorem nisnevichTopology_def (S : Scheme.{u}) :
    nisnevichTopology S = (AffineEtale.Spec S).inducedTopology S.smallNisnevichTopology := by
  rfl

private lemma exists_affineEtale_nisnevichCover {S : Scheme.{u}} (U : S.Etale) :
    ∃ (ι : Type u) (Z : ι → S.AffineEtale) (g : ∀ i, (AffineEtale.Spec S).obj (Z i) ⟶ U),
      Sieve.ofArrows _ g ∈ S.smallNisnevichTopology U := by
  let U' : Over S := (Etale.forget S).obj U
  let 𝒰 := affineOpenCover U'.left
  have hzar : Presieve.ofArrows 𝒰.openCover.X 𝒰.openCover.f ∈ zariskiPrecoverage U'.left :=
    (ofArrows_mem_precoverage_iff (P := @IsOpenImmersion)).mpr
      ⟨𝒰.openCover.exists_eq, fun i ↦ 𝒰.openCover.map_prop i⟩
  have hnis : IsNisnevichCovering 𝒰.f := isNisnevichCovering_of_zariski hzar
  have hU : Etale U'.hom := U.prop
  let Z : 𝒰.I₀ → S.AffineEtale := fun i ↦ AffineEtale.mk (𝒰.f i ≫ U'.hom)
  let g₀ : ∀ i, (Etale.forget S).obj ((AffineEtale.Spec S).obj (Z i)) ⟶ (Etale.forget S).obj U :=
    fun i ↦ Over.homMk (𝒰.f i) rfl
  let g : ∀ i, (AffineEtale.Spec S).obj (Z i) ⟶ U := fun i ↦ (Etale.forget S).preimage (g₀ i)
  refine ⟨𝒰.I₀, Z, g, ?_⟩
  rw [ofArrows_mem_smallNisnevichTopology_iff]
  have hgle : (fun i ↦ ((Etale.forget S).map (g i)).left) = 𝒰.f := by
    funext i
    exact congrArg Over.Hom.left ((Etale.forget S).map_preimage (g₀ i))
  exact hgle ▸ hnis

/-- The inclusion `AffineEtale.Spec S : S.AffineEtale ⥤ S.Etale` is cover-dense for the small
Nisnevich topology on `S.Etale`. -/
instance instIsCoverDenseSpecSmallNisnevichTopology (S : Scheme.{u}) :
    (AffineEtale.Spec S).IsCoverDense S.smallNisnevichTopology where
  is_cover U := by
    obtain ⟨ι, Z, g, hg⟩ := exists_affineEtale_nisnevichCover U
    refine S.smallNisnevichTopology.superset_covering ?_ hg
    rintro V f ⟨W, h, _, ⟨i⟩, rfl⟩
    exact ⟨⟨Z i, h, g i, rfl⟩⟩

/-- The inclusion `AffineEtale.Spec S` exhibits `(S.AffineEtale, nisnevichTopology S)` as a dense
subsite of `(S.Etale, S.smallNisnevichTopology)`. -/
instance instIsDenseSubsiteNisnevichSpec (S : Scheme.{u}) :
    Functor.IsDenseSubsite (nisnevichTopology S) S.smallNisnevichTopology (AffineEtale.Spec S) := by
  dsimp [nisnevichTopology]
  infer_instance

/-- The inclusion `AffineEtale.Spec S` is `1`-hypercover dense from `nisnevichTopology S` to
`S.smallNisnevichTopology`. -/
instance instIsOneHypercoverDenseNisnevichSpec (S : Scheme.{u}) :
    Functor.IsOneHypercoverDense.{u} (AffineEtale.Spec S)
      (nisnevichTopology S) S.smallNisnevichTopology :=
  Functor.IsOneHypercoverDense.of_hasPullbacks exists_affineEtale_nisnevichCover

end AffineEtale

/-! ### Sheafification, Equivalence of Sheaf Categories, and Grothendieck Abelian Structure -/

section SheafPushforwardEquiv

variable {S : Scheme.{u}} {A : Type u'} [Category.{w} A] [HasLimitsOfSize.{u, u} A]

/-- Pushforward of sheaves along `AffineEtale.Spec S` from the small Nisnevich site to the small
affine Nisnevich site is an equivalence of categories whenever `A` has `u`-small limits. -/
instance instIsEquivalenceSheafPushforwardContinuousSpecNisnevich :
    ((AffineEtale.Spec S).sheafPushforwardContinuous A
      (AffineEtale.nisnevichTopology S) S.smallNisnevichTopology).IsEquivalence :=
  Functor.isEquivalence_of_isOneHypercoverDense _ _ _ _

variable (S A)

/-- The equivalence of categories between sheaves on the small affine Nisnevich site of `S` and
sheaves on the small Nisnevich site of `S`, induced by `AffineEtale.Spec S`. -/
def AffineEtale.nisnevichSheafEquiv :
    Sheaf (AffineEtale.nisnevichTopology S) A ≌ Sheaf S.smallNisnevichTopology A :=
  ((AffineEtale.Spec S).sheafPushforwardContinuous A
    (AffineEtale.nisnevichTopology S) S.smallNisnevichTopology).asEquivalence.symm

/-- The inverse functor of `AffineEtale.nisnevichSheafEquiv` is sheaf pushforward along
`AffineEtale.Spec S`. -/
@[simp, grind =]
lemma AffineEtale.nisnevichSheafEquiv_inverse :
    (AffineEtale.nisnevichSheafEquiv S A).inverse =
      (AffineEtale.Spec S).sheafPushforwardContinuous A
        (AffineEtale.nisnevichTopology S) S.smallNisnevichTopology := by
  rfl

end SheafPushforwardEquiv

section SheafEquiv

variable {S : Scheme.{u}} {A : Type u'} [Category.{u} A]
  {FA : A → A → Type*} {CD : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CD X) (CD Y)] [ConcreteCategory.{u} A FA]
  [PreservesLimits (CategoryTheory.forget A)] [HasColimits A] [HasLimits A]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]

/-- Presheaves on the small affine Nisnevich site with values in `A` admit sheafification. -/
instance instHasSheafifyAffineNisnevichTopology : HasSheafify (AffineEtale.nisnevichTopology S) A :=
  hasSheafifyEssentiallySmallSite.{u} _ _

/-- Presheaves on the small Nisnevich site of `S` with values in `A` admit sheafification. -/
instance instHasSheafifySmallNisnevichTopology : HasSheafify S.smallNisnevichTopology A :=
  Functor.IsDenseSubsite.hasSheafify_of_isEquivalence
    (AffineEtale.nisnevichTopology S) S.smallNisnevichTopology (AffineEtale.Spec S)

/-- Locally bijective morphisms of presheaves on the small affine Nisnevich site coincide with
morphisms inverted by sheafification. -/
instance instWEqualsLocallyBijectiveAffineNisnevichTopology :
    (AffineEtale.nisnevichTopology S).WEqualsLocallyBijective A :=
  .ofEssentiallySmall (AffineEtale.nisnevichTopology S)

/-- Locally bijective morphisms of presheaves on the small Nisnevich site coincide with morphisms
inverted by sheafification. -/
instance instWEqualsLocallyBijectiveSmallNisnevichTopology :
    S.smallNisnevichTopology.WEqualsLocallyBijective A :=
  .transport _ _ _
    (Functor.IsDenseSubsite.coverPreserving (AffineEtale.nisnevichTopology S) _
      (AffineEtale.Spec S))

/-- When `A` is abelian, sheaves on the small affine Nisnevich site form an abelian category. -/
instance instAbelianSheafAffineNisnevichTopology [Abelian A] :
    Abelian (Sheaf (AffineEtale.nisnevichTopology S) A) := inferInstance

/-- When `A` is abelian, sheaves on the small Nisnevich site form an abelian category. -/
instance instAbelianSheafSmallNisnevichTopology [Abelian A] :
    Abelian (Sheaf S.smallNisnevichTopology A) := inferInstance

variable (S A)

/-- When `A` is a Grothendieck abelian category, `Sheaf (AffineEtale.nisnevichTopology S) A` is a
Grothendieck abelian category. -/
instance isGrothendieckAbelian_sheaf_affineNisnevichTopology
    [Abelian A] [IsGrothendieckAbelian.{u} A] :
    IsGrothendieckAbelian.{u} (Sheaf (AffineEtale.nisnevichTopology S) A) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _

/-- When `A` is a Grothendieck abelian category, `Sheaf S.smallNisnevichTopology A` is a
Grothendieck abelian category. -/
instance isGrothendieckAbelian_sheaf_smallNisnevichTopology
    [Abelian A] [IsGrothendieckAbelian.{u} A] :
    IsGrothendieckAbelian.{u} (Sheaf S.smallNisnevichTopology A) :=
  IsGrothendieckAbelian.of_equivalence (AffineEtale.nisnevichSheafEquiv S A)

end SheafEquiv

/-! ### Henselian Points and Conservativity on the Small Nisnevich Site -/

private lemma exists_lift_of_isNisnevichCovering {X : Scheme.{u}} {ι : Type*}
    {Z : ι → Scheme.{u}} (g : ∀ i, Z i ⟶ X) (hnis : IsNisnevichCovering g)
    {H : Type u} [CommRing H] [HenselianLocalRing H] (φ : Spec (.of H) ⟶ X) :
    ∃ (i : ι) (s : Spec (.of H) ⟶ Z i), s ≫ g i = φ := by
  obtain ⟨i, y, hy, hiso⟩ := hnis.exists_isIso (φ (closedPoint H))
  have hg : Etale (g i) := hnis.etale i
  let e : X.presheaf.stalk (φ (closedPoint H)) ≅ X.presheaf.stalk (g i y) :=
    X.presheaf.stalkCongr (Inseparable.of_eq hy.symm)
  let ψ : X.presheaf.stalk (g i y) ⟶ CommRingCat.of H :=
    e.inv ≫ Scheme.stalkClosedPointTo φ
  have hψ : IsLocalHom ψ.hom := by
    have : IsLocalHom e.inv.hom := isLocalHom_of_isIso e.inv
    exact RingHom.isLocalHom_comp (Scheme.stalkClosedPointTo φ).hom e.inv.hom
  obtain ⟨s, hs⟩ := @Scheme.Hom.exists_lift_of_isIso_residueFieldMap X (Z i)
    (g i) hg y hiso H _ _ ψ hψ
  refine ⟨i, s, ?_⟩
  rw [hs]
  dsimp [ψ]
  rw [Spec.map_comp_assoc]
  have hspec : Spec.map e.inv ≫ X.fromSpecStalk (g i y) =
      X.fromSpecStalk (φ (closedPoint H)) := by
    change Spec.map (X.presheaf.stalkSpecializes (specializes_of_eq hy.symm)) ≫
        X.fromSpecStalk (g i y) =
      X.fromSpecStalk (φ (closedPoint H))
    exact X.SpecMap_stalkSpecializes_fromSpecStalk (specializes_of_eq hy.symm)
  rw [hspec, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]

section HenselianPoint

variable {S : Scheme.{u}} {H : Type u} [CommRing H] [HenselianLocalRing H]
  (h : Spec (.of H) ⟶ S)

/-- The category of elements of the Henselian fiber functor `U ↦ Hom_S(Spec H, U)` on `S.Etale` is
cofiltered. -/
instance instIsCofilteredElementsHenselianFiber :
    IsCofiltered (Etale.forget S ⋙ coyoneda.obj (op (Over.mk h))).Elements :=
  Functor.isCofiltered_elements _

private lemma initiallySmall_elements_henselianFiber :
    InitiallySmall.{u} (Etale.forget S ⋙ coyoneda.obj (op (Over.mk h))).Elements :=
  initiallySmall_of_essentiallySmall_weakly_initial_objectProperty
    (Functor.Elements.precomp (AffineEtale.Spec S)
      (Etale.forget S ⋙ coyoneda.obj (op (Over.mk h)))).essImage (fun x ↦ by
    induction x with | @mk X x
    let X' : Over S := (Etale.forget S).obj X
    obtain ⟨y, hy : y ≫ X'.hom = h, rfl⟩ := Over.homMk_surjective (f := x)
    obtain ⟨R, j, _, hj, _⟩ := exists_affine_mem_range_and_range_subset
      (X := X'.left) (x := y (closedPoint H)) (U := ⊤) trivial
    have hjopen : IsOpen (Set.range j) := IsOpenImmersion.isOpen_range j
    have hsub : Set.range y ⊆ Set.range j := by
      rintro _ ⟨q, rfl⟩
      exact ((IsLocalRing.specializes_closedPoint q).map y.continuous).mem_open hjopen hj
    let y' := IsOpenImmersion.lift j y hsub
    have hy' : y' ≫ j = y := IsOpenImmersion.lift_fac j y hsub
    have hXhom : Etale X'.hom := X.prop
    let U₀ := AffineEtale.mk (j ≫ X'.hom)
    have hw : y' ≫ ((Etale.forget S).obj ((AffineEtale.Spec S).obj U₀)).hom = h := by
      change y' ≫ j ≫ X'.hom = h
      rw [reassoc_of% hy', hy]
    let g : (AffineEtale.Spec S).obj U₀ ⟶ X :=
      (Etale.forget S).preimage (Over.homMk j rfl)
    refine ⟨_,
      ⟨Functor.elementsMk _ U₀ (Over.homMk y' hw), ⟨Iso.refl _⟩⟩,
      ⟨⟨g, ?_⟩⟩⟩
    change Over.homMk y' hw ≫ (Etale.forget S).map g = Over.homMk y hy
    rw [Functor.map_preimage]
    exact Over.OverMorphism.ext hy')

private lemma jointly_surjective_henselianFiber {X : S.Etale} (R : Sieve X)
    (hR : R ∈ S.smallNisnevichTopology X)
    (φ : (Etale.forget S ⋙ coyoneda.obj (op (Over.mk h))).obj X) :
    ∃ (Y : S.Etale) (f : Y ⟶ X) (_ : R f)
      (y : (Etale.forget S ⋙ coyoneda.obj (op (Over.mk h))).obj Y),
      (Etale.forget S ⋙ coyoneda.obj (op (Over.mk h))).map f y = φ := by
  let X' : Over S := (Etale.forget S).obj X
  obtain ⟨φ, hφ : φ ≫ X'.hom = h, rfl⟩ := Over.homMk_surjective (f := φ)
  obtain ⟨ι, Z, g, hnis, hle⟩ := mem_smallNisnevichTopology_iff.mp hR
  obtain ⟨i, s, hs⟩ := exists_lift_of_isNisnevichCovering
    (fun i ↦ ((Etale.forget S).map (g i)).left) hnis φ
  have hw : s ≫ ((Etale.forget S).obj (Z i)).hom = h := by
    rw [← Over.w ((Etale.forget S).map (g i)), ← Category.assoc, hs, hφ]
  refine ⟨Z i, g i, hle _ (Sieve.ofArrows_mk Z g i), Over.homMk s hw, ?_⟩
  exact Over.OverMorphism.ext hs

/-- A morphism `h : Spec (.of H) ⟶ S` from the spectrum of a Henselian local commutative ring `H`
defines a point of the small Nisnevich site `S.smallNisnevichTopology`, whose fiber functor sends
an étale `S`-scheme `U` to `Hom_S(Spec (.of H), U)`. -/
@[expose, simps]
def pointSmallNisnevich : GrothendieckTopology.Point.{u} S.smallNisnevichTopology where
  fiber := Etale.forget S ⋙ coyoneda.obj (op (Over.mk h))
  initiallySmall := by exact initiallySmall_elements_henselianFiber h
  jointly_surjective := by exact jointly_surjective_henselianFiber h

end HenselianPoint

/-- The Henselian point of `S.smallNisnevichTopology` attached to an object `U : S.Etale` and a
point `u` of its underlying scheme, given by the canonical morphism
`Spec 𝒪^h_{U, u} ⟶ U ⟶ S`. -/
@[expose]
def pointSmallNisnevichAt {S : Scheme.{u}} (U : S.Etale)
    (u : ((Etale.forget S).obj U).left) :
    GrothendieckTopology.Point.{u} S.smallNisnevichTopology :=
  pointSmallNisnevich (((Etale.forget S).obj U).left.fromSpecHenselization u ≫
    ((Etale.forget S).obj U).hom)

/-- Definitional expansion of `pointSmallNisnevichAt`. -/
theorem pointSmallNisnevichAt_def {S : Scheme.{u}} (U : S.Etale)
    (u : ((Etale.forget S).obj U).left) :
    pointSmallNisnevichAt U u =
      pointSmallNisnevich (((Etale.forget S).obj U).left.fromSpecHenselization u ≫
        ((Etale.forget S).obj U).hom) := by
  rfl

/-- The fiber functor of `pointSmallNisnevichAt U u` is `Etale.forget S` composed with
`coyoneda` evaluated at `Spec 𝒪^h_{U, u} ⟶ U ⟶ S`. -/
@[simp, grind =]
lemma pointSmallNisnevichAt_fiber {S : Scheme.{u}} (U : S.Etale)
    (u : ((Etale.forget S).obj U).left) :
    (pointSmallNisnevichAt U u).fiber =
      Etale.forget S ⋙ coyoneda.obj (op (Over.mk
        (((Etale.forget S).obj U).left.fromSpecHenselization u ≫
          ((Etale.forget S).obj U).hom))) := by
  rfl

/-- An open immersion `j : X ⟶ Y` induces an isomorphism of Henselized stalks
`Y.henselization (j x) ≅ X.henselization x` intertwining `fromSpecHenselization`. -/
theorem exists_fromSpecHenselization_comp_eq_of_isOpenImmersion {X Y : Scheme.{u}}
    (j : X ⟶ Y) [IsOpenImmersion j] (x : X) :
    ∃ e : Y.henselization (j x) ≅ X.henselization x,
      Spec.map e.hom ≫ Y.fromSpecHenselization (j x) = X.fromSpecHenselization x ≫ j := by
  let e₀ : Y.presheaf.stalk (j x) ≅ X.presheaf.stalk x := asIso (j.stalkMap x)
  have hmax₁ : (maximalIdeal (Y.presheaf.stalk (j x))).map e₀.hom.hom ≤
      maximalIdeal (X.presheaf.stalk x) := by
    have : IsLocalHom e₀.hom.hom := isLocalHom_of_iso e₀
    exact map_maximalIdeal_le e₀.hom.hom
  have hmax₂ : (maximalIdeal (X.presheaf.stalk x)).map e₀.inv.hom ≤
      maximalIdeal (Y.presheaf.stalk (j x)) := by
    have : IsLocalHom e₀.inv.hom := isLocalHom_of_iso e₀.symm
    exact map_maximalIdeal_le e₀.inv.hom
  let f₁ := TauCeti.Henselization.map e₀.hom.hom hmax₁
  let f₂ := TauCeti.Henselization.map e₀.inv.hom hmax₂
  have hf₂₁ : f₂.comp f₁ = RingHom.id _ := by
    rw [← TauCeti.Henselization.map_comp]
    convert TauCeti.Henselization.map_id (I := maximalIdeal (Y.presheaf.stalk (j x)))
    ext r
    exact congr($(e₀.hom_inv_id) r)
  have hf₁₂ : f₁.comp f₂ = RingHom.id _ := by
    rw [← TauCeti.Henselization.map_comp]
    convert TauCeti.Henselization.map_id (I := maximalIdeal (X.presheaf.stalk x))
    ext r
    exact congr($(e₀.inv_hom_id) r)
  let e : Y.henselization (j x) ≅ X.henselization x :=
    { hom := CommRingCat.ofHom f₁
      inv := CommRingCat.ofHom f₂
      hom_inv_id := CommRingCat.hom_ext hf₂₁
      inv_hom_id := CommRingCat.hom_ext hf₁₂ }
  refine ⟨e, ?_⟩
  rw [Y.fromSpecHenselization_def, X.fromSpecHenselization_def, Category.assoc,
    ← Scheme.SpecMap_stalkMap_fromSpecStalk j, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 2
  ext r
  exact TauCeti.Henselization.map_algebraMap e₀.hom.hom hmax₁ r

private lemma comp_eq_fromSpecHenselization_of_iso {W₀ U₀ Z₀ : Scheme.{u}}
    {w : W₀} {u : U₀} (e : W₀.henselization w ≅ U₀.henselization u)
    (t₀ : Spec (U₀.henselization u) ⟶ Z₀) (f₀ : Z₀ ⟶ W₀)
    (hfac : t₀ ≫ f₀ = Spec.map e.hom ≫ W₀.fromSpecHenselization w) :
    (Spec.map e.inv ≫ t₀) ≫ f₀ = W₀.fromSpecHenselization w := by
  rw [Category.assoc, hfac, ← Spec.map_comp_assoc, e.hom_inv_id, Spec.map_id, Category.id_comp]

private lemma exists_lift_via_openImmersion {S : Scheme.{u}} {W : S.Etale}
    {α : Type*} {Z : α → S.Etale} {f : ∀ a, Z a ⟶ W}
    (U_et : S.Etale) (j' : ((Etale.forget S).obj U_et).left ⟶ ((Etale.forget S).obj W).left)
    [IsOpenImmersion j']
    (hj' : j' ≫ ((Etale.forget S).obj W).hom = ((Etale.forget S).obj U_et).hom)
    (u' : ((Etale.forget S).obj U_et).left) {w : ((Etale.forget S).obj W).left} (hw : j' u' = w)
    (hpt : ∀ x : (pointSmallNisnevichAt U_et u').fiber.obj W,
      ∃ (Y : S.Etale) (g : Y ⟶ W) (_ : (Sieve.ofArrows Z f) g)
        (y : (pointSmallNisnevichAt U_et u').fiber.obj Y),
        (pointSmallNisnevichAt U_et u').fiber.map g y = x) :
    ∃ a, ∃ t : Spec (((Etale.forget S).obj W).left.henselization w) ⟶
        ((Etale.forget S).obj (Z a)).left,
      t ≫ ((Etale.forget S).map (f a)).left =
        ((Etale.forget S).obj W).left.fromSpecHenselization w := by
  subst hw
  obtain ⟨e, he⟩ := exists_fromSpecHenselization_comp_eq_of_isOpenImmersion j' u'
  let l : Spec (((Etale.forget S).obj U_et).left.henselization u') ⟶
      ((Etale.forget S).obj W).left :=
    Spec.map e.hom ≫ ((Etale.forget S).obj W).left.fromSpecHenselization (j' u')
  have hl : l ≫ ((Etale.forget S).obj W).hom =
      ((Etale.forget S).obj U_et).left.fromSpecHenselization u' ≫
        ((Etale.forget S).obj U_et).hom := by
    change (Spec.map e.hom ≫ ((Etale.forget S).obj W).left.fromSpecHenselization (j' u')) ≫
      ((Etale.forget S).obj W).hom = _
    rw [he, Category.assoc, hj']
  obtain ⟨V, g, ⟨T, p, _, ⟨a⟩, rfl⟩, y, hy⟩ := hpt (Over.homMk l hl)
  let y' : Over.mk (((Etale.forget S).obj U_et).left.fromSpecHenselization u' ≫
      ((Etale.forget S).obj U_et).hom) ⟶ (Etale.forget S).obj V := y
  have hfac :
      (y'.left ≫ ((Etale.forget S).map p).left) ≫ ((Etale.forget S).map (f a)).left = l := by
    have h₁ : (y' ≫ (Etale.forget S).map (p ≫ f a)).left = l :=
      congrArg Over.Hom.left hy
    rwa [Functor.map_comp, Over.comp_left, Over.comp_left] at h₁
  exact ⟨a, _, comp_eq_fromSpecHenselization_of_iso e _ _ hfac⟩

private lemma iso_inv_hom_comp_apply {X Y Z : Scheme.{u}} (φ : X ≅ Y) (j : Y ⟶ Z) (u : Y) :
    (φ.hom ≫ j) (φ.inv u) = j u := by
  have hcomp : φ.inv ≫ φ.hom ≫ j = j := by rw [φ.inv_hom_id_assoc]
  exact (Scheme.Hom.comp_apply φ.inv (φ.hom ≫ j) u).symm.trans (congrArg (fun m ↦ m u) hcomp)

private lemma exists_affineEtale_iso_openImmersion {S : Scheme.{u}} {ι : Type*}
    (F : ι → S.AffineEtale) (hF : ∀ U : S.AffineEtale, ∃ i, Nonempty (F i ≅ U))
    (W : S.Etale) (w : ((Etale.forget S).obj W).left) :
    ∃ (k : ι) (u' : ((Etale.forget S).obj ((AffineEtale.Spec S).obj (F k))).left)
      (j' : ((Etale.forget S).obj ((AffineEtale.Spec S).obj (F k))).left ⟶
        ((Etale.forget S).obj W).left),
      IsOpenImmersion j' ∧
        j' ≫ ((Etale.forget S).obj W).hom =
          ((Etale.forget S).obj ((AffineEtale.Spec S).obj (F k))).hom ∧
        j' u' = w := by
  let W' : Over S := (Etale.forget S).obj W
  obtain ⟨A, j, _, ⟨u, rfl⟩, -⟩ := exists_affine_mem_range_and_range_subset
    (X := W'.left) (x := w) (U := ⊤) trivial
  have hWhom : Etale W'.hom := W.prop
  let U : S.AffineEtale := AffineEtale.mk (j ≫ W'.hom)
  obtain ⟨k, ⟨eU⟩⟩ := hF U
  let U_et : S.Etale := (AffineEtale.Spec S).obj (F k)
  let eSpec : (Etale.forget S).obj U_et ≅ (Etale.forget S).obj ((AffineEtale.Spec S).obj U) :=
    (AffineEtale.Spec S ⋙ Etale.forget S).mapIso eU
  let φ : ((Etale.forget S).obj U_et).left ≅ Spec A :=
    (CategoryTheory.Over.forget S).mapIso eSpec
  let φ_hom : ((Etale.forget S).obj U_et).left ⟶ Spec A := φ.hom
  have : IsIso φ_hom := inferInstanceAs (IsIso φ.hom)
  let j' : ((Etale.forget S).obj U_et).left ⟶ W'.left := φ_hom ≫ j
  have hj'open : IsOpenImmersion j' := MorphismProperty.comp_mem _ φ_hom j
    (IsOpenImmersion.of_isIso φ_hom) inferInstance
  exact ⟨k, φ.inv u, j', hj'open,
    (Category.assoc φ_hom j W'.hom).trans (Over.w eSpec.hom),
    iso_inv_hom_comp_apply φ j u⟩

private lemma mem_smallNisnevichTopology_of_essSurj {S : Scheme.{u}} {ι : Type*}
    (F : ι → S.AffineEtale) (hF : ∀ U : S.AffineEtale, ∃ i, Nonempty (F i ≅ U))
    {W : S.Etale} (R : Sieve W)
    (hR : ∀ (Φ : (ObjectProperty.ofObj (fun p : Σ i : ι,
        ((Etale.forget S).obj ((AffineEtale.Spec S).obj (F i))).left ↦
      pointSmallNisnevichAt ((AffineEtale.Spec S).obj (F p.1)) p.2)).FullSubcategory)
      (x : Φ.obj.fiber.obj W),
      ∃ (Y : S.Etale) (g : Y ⟶ W) (_ : R g) (y : Φ.obj.fiber.obj Y), Φ.obj.fiber.map g y = x) :
    R ∈ S.smallNisnevichTopology W := by
  obtain ⟨α, Z, f, hRf⟩ := R.exists_eq_ofArrows
  have hcov : IsNisnevichCovering (fun a ↦ (f a).left) := by
    rw [isNisnevichCovering_iff_henselization]
    refine ⟨fun a ↦ inferInstance, fun w ↦ ?_⟩
    obtain ⟨k, u', j', hj'open, hj', hw⟩ := exists_affineEtale_iso_openImmersion F hF W w
    let p₀ : Σ i : ι, ((Etale.forget S).obj ((AffineEtale.Spec S).obj (F i))).left := ⟨k, u'⟩
    let Φ₀ : (ObjectProperty.ofObj (fun p : Σ i : ι,
        ((Etale.forget S).obj ((AffineEtale.Spec S).obj (F i))).left ↦
      pointSmallNisnevichAt ((AffineEtale.Spec S).obj (F p.1)) p.2)).FullSubcategory :=
      ⟨pointSmallNisnevichAt ((AffineEtale.Spec S).obj (F p₀.1)) p₀.2,
        ObjectProperty.ofObj_apply _ p₀⟩
    have hpt : ∀ x : (pointSmallNisnevichAt ((AffineEtale.Spec S).obj (F k)) u').fiber.obj W,
        ∃ (Y : S.Etale) (g : Y ⟶ W) (_ : (Sieve.ofArrows Z f) g)
          (y : (pointSmallNisnevichAt ((AffineEtale.Spec S).obj (F k)) u').fiber.obj Y),
          (pointSmallNisnevichAt ((AffineEtale.Spec S).obj (F k)) u').fiber.map g y = x := by
      intro x
      obtain ⟨Y, g, hg, y, hy⟩ := hR Φ₀ x
      exact ⟨Y, g, hRf ▸ hg, y, hy⟩
    exact @exists_lift_via_openImmersion S W α Z f ((AffineEtale.Spec S).obj (F k))
      j' hj'open hj' u' w hw hpt
  rw [hRf, ofArrows_mem_smallNisnevichTopology_iff]
  exact hcov

private lemma isConservative_pointSmallNisnevichAt_of_essSurj {S : Scheme.{u}} {ι : Type*}
    (F : ι → S.AffineEtale) (hF : ∀ U : S.AffineEtale, ∃ i, Nonempty (F i ≅ U)) :
    (ObjectProperty.ofObj (fun p : Σ i : ι,
        ((Etale.forget S).obj ((AffineEtale.Spec S).obj (F i))).left ↦
      pointSmallNisnevichAt ((AffineEtale.Spec S).obj (F p.1)) p.2)).IsConservativeFamilyOfPoints :=
  ObjectProperty.IsConservativeFamilyOfPoints.mk'
    (fun _ R hR ↦ mem_smallNisnevichTopology_of_essSurj F hF R hR)

/-- As `U` ranges over `S.AffineEtale` and `u` ranges over the points of `Spec R = U.left`, the
Henselian points `pointSmallNisnevichAt ((AffineEtale.Spec S).obj U) u` form a conservative family
of points of `S.smallNisnevichTopology`. -/
theorem isConservativeFamilyOfPoints_pointSmallNisnevichAt (S : Scheme.{u}) :
    (ObjectProperty.ofObj (fun p : Σ U : S.AffineEtale, ((AffineEtale.Spec S).obj U).left ↦
      pointSmallNisnevichAt ((AffineEtale.Spec S).obj p.1) p.2)).IsConservativeFamilyOfPoints :=
  isConservative_pointSmallNisnevichAt_of_essSurj id fun U ↦ ⟨U, ⟨Iso.refl U⟩⟩

/-- Indexing over a `u`-small representative skeleton `SmallModel.{u} S.AffineEtale` yields a
`u`-small conservative family of Henselian points of `S.smallNisnevichTopology`. -/
theorem isConservativeFamilyOfPoints_pointSmallNisnevichAt_smallModel (S : Scheme.{u}) :
    (ObjectProperty.ofObj (fun p : Σ U : SmallModel.{u} S.AffineEtale,
        ((AffineEtale.Spec S).obj ((equivSmallModel S.AffineEtale).inverse.obj U)).left ↦
      pointSmallNisnevichAt
        ((AffineEtale.Spec S).obj ((equivSmallModel S.AffineEtale).inverse.obj p.1))
        p.2)).IsConservativeFamilyOfPoints :=
  isConservative_pointSmallNisnevichAt_of_essSurj (equivSmallModel S.AffineEtale).inverse.obj
    fun U ↦ ⟨(equivSmallModel S.AffineEtale).functor.obj U,
      ⟨((equivSmallModel S.AffineEtale).unitIso.app U).symm⟩⟩

/-- The small Nisnevich site of any scheme `S` has enough points. -/
instance instHasEnoughPointsSmallNisnevichTopology (S : Scheme.{u}) :
    GrothendieckTopology.HasEnoughPoints.{u} S.smallNisnevichTopology where
  exists_objectProperty :=
    ⟨_, inferInstance, isConservativeFamilyOfPoints_pointSmallNisnevichAt_smallModel S⟩

/-! ### Corepresentable Henselian Fibers, Local Site Structure, and Vanishing Cohomology -/

section EtaleHenselianPoint

variable {S : Scheme.{u}} {H : Type u} [CommRing H] [HenselianLocalRing H]
  (h : Spec (.of H) ⟶ S) [Etale h]

/-- When `h : Spec (.of H) ⟶ S` is étale and `H` is a Henselian local ring, the fiber functor of
`pointSmallNisnevich h` is corepresentable by `Etale.mk h`. -/
@[expose]
def pointSmallNisnevichFiberCorepresentableBy :
    (pointSmallNisnevich h).fiber.CorepresentableBy (Etale.mk h) where
  homEquiv := (Etale.forgetFullyFaithful S).homEquiv
  homEquiv_comp _ _ := by exact (Etale.forget S).map_comp _ _

/-- The corepresenting bijection for `pointSmallNisnevich h` sends a morphism `f : Etale.mk h ⟶ X`
to its image under `Etale.forget S`. -/
@[simp, grind =]
lemma pointSmallNisnevichFiberCorepresentableBy_homEquiv_apply {X : S.Etale}
    (f : Etale.mk h ⟶ X) :
    (pointSmallNisnevichFiberCorepresentableBy h).homEquiv f = (Etale.forget S).map f := by
  rfl

/-- Mapping the inverse of the corepresenting bijection for `pointSmallNisnevich h` along
`Etale.forget S` recovers the original fiber element `x`. -/
@[simp, grind =]
lemma forget_map_pointSmallNisnevichFiberCorepresentableBy_homEquiv_symm {X : S.Etale}
    (x : (pointSmallNisnevich h).fiber.obj X) :
    (Etale.forget S).map ((pointSmallNisnevichFiberCorepresentableBy h).homEquiv.symm x) = x :=
  (pointSmallNisnevichFiberCorepresentableBy h).homEquiv.apply_symm_apply x

/-- Every Nisnevich covering sieve of an object `X : S.Etale` contains every morphism to `X` from
an étale Henselian point `Etale.mk h`. -/
theorem mem_of_mem_smallNisnevichTopology {X : S.Etale} {R : Sieve X}
    (hR : R ∈ S.smallNisnevichTopology X) (f : Etale.mk h ⟶ X) : R f := by
  let fx : (pointSmallNisnevich h).fiber.obj X := (Etale.forget S).map f
  obtain ⟨Y, g, hg, y, hy⟩ := (pointSmallNisnevich h).jointly_surjective R hR fx
  let y' : (Etale.forget S).obj (Etale.mk h) ⟶ (Etale.forget S).obj Y := y
  have : f = (Etale.forget S).preimage y' ≫ g :=
    (Etale.forget S).map_injective (by rw [Functor.map_comp, Functor.map_preimage]; exact hy.symm)
  exact this ▸ R.downward_closed hg _

variable {A : Type u'} [Category.{w} A] [HasColimitsOfSize.{u, u} A]

/-- The stalk of a presheaf `P : S.Etaleᵒᵖ ⥤ A` at an étale Henselian point `h` is canonically
isomorphic to `P.obj (op (Etale.mk h))`. -/
def pointSmallNisnevichPresheafFiberIso (P : S.Etaleᵒᵖ ⥤ A) :
    (pointSmallNisnevich h).presheafFiber.obj P ≅ P.obj (op (Etale.mk h)) :=
  (colimit.isColimit _).coconePointUniqueUpToIso
    (colimitOfDiagramTerminal (Functor.Elements.isInitialOfCorepresentableBy
      (pointSmallNisnevichFiberCorepresentableBy h)).op _)

/-- Composing the germ map `toPresheafFiber` with `pointSmallNisnevichPresheafFiberIso` equals
restriction of sections along the morphism corepresenting `x`. -/
@[reassoc (attr := simp)]
theorem toPresheafFiber_pointSmallNisnevichPresheafFiberIso_hom (P : S.Etaleᵒᵖ ⥤ A) (X : S.Etale)
    (x : (pointSmallNisnevich h).fiber.obj X) :
    (pointSmallNisnevich h).toPresheafFiber X x P ≫
        (pointSmallNisnevichPresheafFiberIso h P).hom =
      P.map ((pointSmallNisnevichFiberCorepresentableBy h).homEquiv.symm x).op :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ _

/-- The presheaf stalk functor at an étale Henselian point `h` is naturally isomorphic to
evaluation at `op (Etale.mk h)`. -/
def pointSmallNisnevichPresheafFiberNatIso :
    (pointSmallNisnevich h).presheafFiber (A := A) ≅
      (CategoryTheory.evaluation _ A).obj (op (Etale.mk h)) :=
  NatIso.ofComponents (pointSmallNisnevichPresheafFiberIso h) fun _ ↦ by ext; simp

/-- The component of `(pointSmallNisnevichPresheafFiberNatIso h).hom` at a presheaf `P` is
`(pointSmallNisnevichPresheafFiberIso h P).hom`. -/
@[simp, grind =]
lemma pointSmallNisnevichPresheafFiberNatIso_hom_app (P : S.Etaleᵒᵖ ⥤ A) :
    (pointSmallNisnevichPresheafFiberNatIso h).hom.app P =
      (pointSmallNisnevichPresheafFiberIso h P).hom := by
  rfl

/-- The component of `(pointSmallNisnevichPresheafFiberNatIso h).inv` at a presheaf `P` is
`(pointSmallNisnevichPresheafFiberIso h P).inv`. -/
@[simp, grind =]
lemma pointSmallNisnevichPresheafFiberNatIso_inv_app (P : S.Etaleᵒᵖ ⥤ A) :
    (pointSmallNisnevichPresheafFiberNatIso h).inv.app P =
      (pointSmallNisnevichPresheafFiberIso h P).inv := by
  rfl

/-- The sheaf stalk functor at an étale Henselian point `h` is naturally isomorphic to taking
sections over `op (Etale.mk h)`. -/
def pointSmallNisnevichSheafFiberIso :
    (pointSmallNisnevich h).sheafFiber (A := A) ≅
      (sheafSections S.smallNisnevichTopology A).obj (op (Etale.mk h)) :=
  Functor.isoWhiskerLeft (sheafToPresheaf _ A) (pointSmallNisnevichPresheafFiberNatIso h)

/-- The component of `(pointSmallNisnevichSheafFiberIso h).hom` at a sheaf `F` is
`(pointSmallNisnevichPresheafFiberIso h F.obj).hom`. -/
@[simp, grind =]
lemma pointSmallNisnevichSheafFiberIso_hom_app (F : Sheaf S.smallNisnevichTopology A) :
    (pointSmallNisnevichSheafFiberIso h).hom.app F =
      (pointSmallNisnevichPresheafFiberIso h F.obj).hom := by
  rfl

/-- The component of `(pointSmallNisnevichSheafFiberIso h).inv` at a sheaf `F` is
`(pointSmallNisnevichPresheafFiberIso h F.obj).inv`. -/
@[simp, grind =]
lemma pointSmallNisnevichSheafFiberIso_inv_app (F : Sheaf S.smallNisnevichTopology A) :
    (pointSmallNisnevichSheafFiberIso h).inv.app F =
      (pointSmallNisnevichPresheafFiberIso h F.obj).inv := by
  rfl

/-- Under `pointSmallNisnevichSheafFiberIso`, the germ of a section of `F` over `X` at an étale
Henselian point `h` along a lift `x` equals its restriction along `x`. -/
@[reassoc]
theorem toPresheafFiber_pointSmallNisnevichSheafFiberIso_hom_app
    (F : Sheaf S.smallNisnevichTopology A) (X : S.Etale)
    (x : (pointSmallNisnevich h).fiber.obj X) :
    (pointSmallNisnevich h).toPresheafFiber X x F.obj ≫
        (pointSmallNisnevichSheafFiberIso h).hom.app F =
      F.obj.map ((pointSmallNisnevichFiberCorepresentableBy h).homEquiv.symm x).op := by
  simp

end EtaleHenselianPoint

section HenselianLocalSite

variable (R : Type u) [CommRing R] [HenselianLocalRing R]

/-- Over a Henselian local commutative ring `R`, the small Nisnevich site of `Spec (.of R)` is a
local site: the only Nisnevich covering sieve of the terminal object is the maximal sieve `⊤`. -/
instance isLocalSite_smallNisnevichTopology :
    (Spec (.of R)).smallNisnevichTopology.IsLocalSite where
  eq_top_of_mem S hS := by
    let e := terminalIsoIsTerminal (Etale.mkIdTerminal (Spec (.of R)))
    rw [← Sieve.id_mem_iff_eq_top, ← e.hom_inv_id]
    exact S.downward_closed (mem_of_mem_smallNisnevichTopology (𝟙 (Spec (.of R))) hS e.inv) _

/-- Over a Henselian local commutative ring `R`, the global-sections functor on abelian sheaves on
`Spec (.of R)` for the small Nisnevich topology is a left adjoint (left adjoint to the coconstant
sheaf functor). -/
instance instIsLeftAdjointGammaSmallNisnevichTopology :
    (Sheaf.Γ (Spec (.of R)).smallNisnevichTopology AddCommGrpCat.{u}).IsLeftAdjoint :=
  GrothendieckTopology.IsLocalSite.Γ_isLeftAdjoint.{u}
    (Spec (.of R)).smallNisnevichTopology AddCommGrpCat.{u}

/-- Over a Henselian local commutative ring `R`, the global-sections functor on abelian sheaves on
`Spec (.of R)` for the small Nisnevich topology preserves epimorphisms. -/
instance instPreservesEpimorphismsGammaSmallNisnevichTopology :
    (Sheaf.Γ (Spec (.of R)).smallNisnevichTopology AddCommGrpCat.{u}).PreservesEpimorphisms :=
  inferInstance

/-- Over a Henselian local commutative ring `R`, the global-sections functor on abelian sheaves on
`Spec (.of R)` for the small Nisnevich topology preserves finite limits. -/
instance instPreservesFiniteLimitsGammaSmallNisnevichTopology :
    PreservesFiniteLimits (Sheaf.Γ (Spec (.of R)).smallNisnevichTopology AddCommGrpCat.{u}) :=
  inferInstance

/-- Over a Henselian local commutative ring `R`, the global-sections functor on abelian sheaves on
`Spec (.of R)` for the small Nisnevich topology preserves finite colimits. -/
instance instPreservesFiniteColimitsGammaSmallNisnevichTopology :
    PreservesFiniteColimits (Sheaf.Γ (Spec (.of R)).smallNisnevichTopology AddCommGrpCat.{u}) :=
  inferInstance

/-- Over a Henselian local commutative ring `R`, every abelian sheaf on the small Nisnevich site of
`Spec (.of R)` has vanishing cohomology in all positive degrees `n + 1`. -/
instance subsingleton_H_succ_smallNisnevichTopology
    [HasExt.{w} (Sheaf (Spec (.of R)).smallNisnevichTopology AddCommGrpCat.{u})]
    (F : Sheaf (Spec (.of R)).smallNisnevichTopology AddCommGrpCat.{u}) (n : ℕ) :
    Subsingleton (F.H (n + 1)) :=
  have : Projective
      ((constantSheaf (Spec (.of R)).smallNisnevichTopology AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift ℤ))) :=
    (constantSheafΓAdj _ _).map_projective _ inferInstance
  Abelian.Ext.subsingleton_of_projective _ F n

end HenselianLocalSite

/-! ### Nontrivial Witnesses Comparing Small Nisnevich and Small Étale Sites over `ℚ` -/

/-- Over the nontrivial field `ℚ` (which is a Henselian local ring since every field is Henselian
local), the small Nisnevich site `(Spec (.of ℚ)).smallNisnevichTopology` is a local site. -/
theorem isLocalSite_smallNisnevichTopology_rat :
    (Spec (.of ℚ)).smallNisnevichTopology.IsLocalSite :=
  inferInstance

/-- Over the nontrivial field `ℚ`, the small étale site `(Spec (.of ℚ)).smallEtaleTopology` is not
a local site: the étale covering `Spec (ℚ[X]/(X^2 + 1)) ⟶ Spec ℚ` admits no section over `ℚ`. -/
theorem not_isLocalSite_smallEtaleTopology_rat :
    ¬ (smallEtaleTopology (Spec (.of ℚ))).IsLocalSite := by
  intro hloc
  let p : ℚ[X] := X ^ 2 - C (-1)
  have hp_monic : p.Monic := monic_X_pow_sub_C (-1) (by decide)
  have hp_sep : p.Separable := separable_X_pow_sub_C (-1) (by norm_num) (by norm_num)
  have het_alg : Algebra.Etale ℚ (AdjoinRoot p) :=
    (hp_monic.etale_adjoinRoot_iff).mpr hp_sep
  let φ : CommRingCat.of ℚ ⟶ CommRingCat.of (AdjoinRoot p) :=
    CommRingCat.ofHom (algebraMap ℚ (AdjoinRoot p))
  have het_hom : RingHom.Etale φ.hom := by
    change (algebraMap ℚ (AdjoinRoot p)).Etale
    rwa [RingHom.etale_algebraMap]
  have het : Etale (Spec.map φ) := HasRingHomProperty.Spec_iff.mpr het_hom
  let F := Etale.forget (Spec (.of ℚ))
  let T₀ : (Spec (.of ℚ)).Etale := Etale.mk (Spec.map φ)
  let T₁ : (Spec (.of ℚ)).Etale := Etale.mk (𝟙 (Spec (.of ℚ)))
  let g₀ : F.obj T₀ ⟶ F.obj T₁ :=
    Over.homMk (Spec.map φ) (Category.comp_id (Spec.map φ))
  let Z : PUnit.{1} → (Spec (.of ℚ)).Etale := fun _ ↦ T₀
  let g : ∀ i, Z i ⟶ T₁ := fun _ ↦ F.preimage g₀
  have hg_left : (F.map (g .unit)).left = Spec.map φ :=
    congrArg Over.Hom.left (F.map_preimage g₀)
  have hnt : Nontrivial (AdjoinRoot p) := by
    refine AdjoinRoot.nontrivial p ?_
    rw [degree_X_pow_sub_C (by decide) (-1)]
    decide
  have hne : Nonempty (Spec (.of (AdjoinRoot p))) := PrimeSpectrum.nonempty_iff_nontrivial.mpr hnt
  have hcov : Sieve.ofArrows Z g ∈ smallEtaleTopology (Spec (.of ℚ)) T₁ := by
    rw [ofArrows_mem_smallEtaleTopology_iff]
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    have hsub : Subsingleton (Spec (.of ℚ)) := inferInstance
    exact ⟨.unit, hne.some, hsub.elim _ _⟩
  let eT := terminalIsoIsTerminal (Etale.mkIdTerminal (Spec (.of ℚ)))
  have hmem := @GrothendieckTopology.IsLocalSite.from_terminal_mem_of_mem _ _
    (smallEtaleTopology (Spec (.of ℚ))) hloc _ eT.hom _ hcov
  have hid : Sieve.ofArrows Z g (𝟙 T₁) := by
    have := (Sieve.ofArrows Z g).downward_closed hmem eT.inv
    rwa [eT.inv_hom_id] at this
  obtain ⟨W, s, _, ⟨i⟩, hs⟩ := hid
  cases i
  have hs_map : F.map s ≫ F.map (g .unit) = 𝟙 (F.obj T₁) := by
    rw [← F.map_comp, hs, F.map_id]
  have hs_left : (F.map s).left ≫ (F.map (g .unit)).left = 𝟙 (Spec (.of ℚ)) :=
    congrArg Over.Hom.left hs_map
  rw [hg_left] at hs_left
  let s_hom : Spec (.of ℚ) ⟶ Spec (.of (AdjoinRoot p)) := (F.map s).left
  let ψ : CommRingCat.of (AdjoinRoot p) ⟶ CommRingCat.of ℚ := Spec.preimage s_hom
  have hcomp : φ ≫ ψ = 𝟙 (CommRingCat.of ℚ) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_id]
    exact hs_left
  let r : ℚ := ψ.hom (AdjoinRoot.root p)
  have hr : r ^ 2 - (-1) = 0 := by
    have hroot : (AdjoinRoot.root p) ^ 2 - algebraMap ℚ (AdjoinRoot p) (-1) = 0 := by
      have := AdjoinRoot.eval₂_root p
      simpa [p] using this
    have hmap := congrArg ψ.hom hroot
    have hφψ : ψ.hom (algebraMap ℚ (AdjoinRoot p) (-1)) = -1 :=
      congr($hcomp (-1))
    simpa [r, hφψ] using hmap
  linarith [sq_nonneg r]

/-- Domain-authentic nontrivial witness separating `IsLocalSite` between the small Nisnevich and
small étale topologies on `Spec R` for a nontrivial Henselian local commutative ring `R`. -/
theorem exists_nontrivial_isLocalSite_smallNisnevich_not_etale :
    ∃ (R : Type) (_ : CommRing R), Nontrivial R ∧ HenselianLocalRing R ∧
      (Spec (.of R)).smallNisnevichTopology.IsLocalSite ∧
      ¬ (Spec (.of R)).smallEtaleTopology.IsLocalSite :=
  ⟨ℚ, inferInstance, inferInstance, inferInstance,
    isLocalSite_smallNisnevichTopology_rat, not_isLocalSite_smallEtaleTopology_rat⟩

end AlgebraicGeometry.Scheme
