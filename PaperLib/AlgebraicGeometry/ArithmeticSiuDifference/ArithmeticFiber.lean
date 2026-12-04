module

public import PaperLib.AlgebraicGeometry.ArithmeticSiuDifference.FubiniStudyMetric
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ProjectiveBaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality

import Mathlib.Analysis.Normed.Field.Basic
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.Scheme.SectionsBaseChange
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Arithmetic Fibers, Fiber Supremum Norms, Bounded Sections, and Projective Twisting Bundles

For a commutative ring `R`, a normed field `K` with `Algebra R K`, and a scheme `X` over
`Spec (.of R)`, this module introduces:

1. **Arithmetic fiber objects**: `fiberBaseChangeMor R K`, `baseChangeScheme X R K`,
   `fiberProjection X R K`, pulled-back invertible sheaves `fiberLineBundle R K L`, pulled-back
   global sections `fiberSection R K L s`, functorial morphisms `fiberMap R K f`, pullback
   identification `fiberLineBundlePullbackIso`, and automatic compactness of analytifications for
   `projectiveSpace R n` and fiber products over `Spec (.of R)`.
2. **Fiber supremum norms and bounded/small section sets**: `archSupNorm`,
   `arithBoundedSections`, `arithSmallSections`, and `h0HatBounded`, together with monotonicity,
   triangle inequality, scaling, and constant-twist identities.
3. **Projective twisting sheaves and Fubini–Study metrics**: `projTwistingSheaf R n k`,
   `projCoordSection R n i`, generation by standard coordinates
   (`projCoordSection_isGeneratingFamily`), and the canonical metric `projFubiniStudyMetric`.

## Main declarations

- `AlgebraicGeometry.fiberBaseChangeMor`, `AlgebraicGeometry.baseChangeScheme`,
  `AlgebraicGeometry.fiberProjection`, `AlgebraicGeometry.fiberLineBundle`,
  `AlgebraicGeometry.fiberSection`, `AlgebraicGeometry.fiberMap`,
  `AlgebraicGeometry.fiberLineBundlePullbackIso`, `AlgebraicGeometry.baseChangeProdIso`.
- `AlgebraicGeometry.archSupNorm`, `AlgebraicGeometry.arithBoundedSections`,
  `AlgebraicGeometry.arithSmallSections`, `AlgebraicGeometry.h0HatBounded`.
- `AlgebraicGeometry.projTwistingSheaf`, `AlgebraicGeometry.projCoordSection`,
  `AlgebraicGeometry.projCoordSection_isGeneratingFamily`,
  `AlgebraicGeometry.projCoordSection_fiber_isGeneratingFamily`,
  `AlgebraicGeometry.projFubiniStudyMetric`, `AlgebraicGeometry.projFubiniStudyMetric_norm_of_mem`,
  `AlgebraicGeometry.projFubiniStudyMetric_sum_sq`,
  `AlgebraicGeometry.projCoordSection_mem_arithSmallSections`.
-/

public section

universe u

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry

/-! ### 1. Arithmetic Fiber Base Change and Functoriality -/

section ArithmeticFiber

/-- Base-change morphism `Spec (.of K) ⟶ Spec (.of R)` induced by `algebraMap R K`. -/
@[expose] noncomputable def fiberBaseChangeMor (R K : Type u) [CommRing R] [CommRing K]
    [Algebra R K] : Spec (.of K) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R K))

/-- Base-change fiber scheme `X_K := X ×_{Spec R} Spec K`. -/
@[expose] noncomputable def baseChangeScheme (X : Scheme.{u}) (R K : Type u) [CommRing R]
    [CommRing K] [Algebra R K] [Scheme.Over X (Spec (.of R))] : Scheme.{u} :=
  Limits.pullback (X ↘ Spec (.of R)) (fiberBaseChangeMor R K)

/-- Canonical `Spec (.of K)`-structure on `baseChangeScheme X R K` via second projection. -/
noncomputable instance instOverBaseChangeScheme (X : Scheme.{u}) (R K : Type u) [CommRing R]
    [CommRing K] [Algebra R K] [Scheme.Over X (Spec (.of R))] :
    Scheme.Over (baseChangeScheme X R K) (Spec (.of K)) :=
  Scheme.instOverPullback (X ↘ Spec (.of R)) (fiberBaseChangeMor R K)

/-- Structure morphism `(baseChangeScheme X R K ↘ Spec (.of K))` is the second projection. -/
@[simp] theorem baseChangeScheme_over (X : Scheme.{u}) (R K : Type u) [CommRing R]
    [CommRing K] [Algebra R K] [Scheme.Over X (Spec (.of R))] :
    (baseChangeScheme X R K ↘ Spec (.of K)) =
      Limits.pullback.snd (X ↘ Spec (.of R)) (fiberBaseChangeMor R K) := by
  change Limits.pullback.snd _ _ ≫ (Spec (.of K) ↘ Spec (.of K)) = _
  simp [specOverSpec_over]

/-- Canonical fiber projection `X_K ⟶ X` from `baseChangeScheme X R K` to `X`. -/
@[expose] noncomputable def fiberProjection (X : Scheme.{u}) (R K : Type u) [CommRing R]
    [CommRing K] [Algebra R K] [Scheme.Over X (Spec (.of R))] :
    baseChangeScheme X R K ⟶ X :=
  Limits.pullback.fst (X ↘ Spec (.of R)) (fiberBaseChangeMor R K)

/-- Pullback of an invertible sheaf `L` on `X` to the base-change fiber `X_K`. -/
@[expose] noncomputable def fiberLineBundle (R K : Type u) [CommRing R] [CommRing K] [Algebra R K]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] (L : InvertibleSheaf X) :
    InvertibleSheaf (baseChangeScheme X R K) :=
  (InvertibleSheaf.pullback (fiberProjection X R K)).obj L

/-- Definitional unfolding of `fiberLineBundle`. -/
theorem fiberLineBundle_def (R K : Type u) [CommRing R] [CommRing K] [Algebra R K]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] (L : InvertibleSheaf X) :
    fiberLineBundle R K L = (InvertibleSheaf.pullback (fiberProjection X R K)).obj L := rfl

/-- Pullback of a global section `s : Γ(L.obj, ⊤)` to `fiberLineBundle R K L`. -/
noncomputable def fiberSection (R K : Type u) [CommRing R] [CommRing K] [Algebra R K]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    Γ((fiberLineBundle R K L).obj, ⊤) :=
  invertiblePullbackSectionLE (fiberProjection X R K) L ⊤ ⊤
    (fiberProjection X R K).preimage_top.ge s

/-- Definitional unfolding of `fiberSection`. -/
theorem fiberSection_def {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    fiberSection R K L s =
      invertiblePullbackSectionLE (fiberProjection X R K) L ⊤ ⊤
        (fiberProjection X R K).preimage_top.ge s := by rfl

/-- `fiberSection` is additive in `s`. -/
@[simp] theorem fiberSection_add {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    (L : InvertibleSheaf X) (s₁ s₂ : Γ(L.obj, ⊤)) :
    fiberSection R K L (s₁ + s₂) = fiberSection R K L s₁ + fiberSection R K L s₂ := by
  rw [fiberSection_def, fiberSection_def, fiberSection_def, invertiblePullbackSectionLE_add]; rfl

/-- `fiberSection` sends `0` to `0`. -/
@[simp] theorem fiberSection_zero {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    (L : InvertibleSheaf X) : fiberSection R K L 0 = 0 := by
  rw [fiberSection_def, invertiblePullbackSectionLE_zero]; rfl

/-- `fiberSection` sends `-s` to `-fiberSection R K L s`. -/
@[simp] theorem fiberSection_neg {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    fiberSection R K L (-s) = -fiberSection R K L s := by
  rw [fiberSection_def, fiberSection_def, invertiblePullbackSectionLE_neg]; rfl

/-- `fiberSection` is `algebraMap R K`-semilinear with respect to the `R`-scalar action. -/
theorem fiberSection_base_smul {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    (L : InvertibleSheaf X) (c : R) (s : Γ(L.obj, ⊤)) :
    fiberSection R K L (c • s) = (algebraMap R K c) • fiberSection R K L s := by
  rw [Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul
      (R := R) (X := X),
    Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul
      (R := K) (X := baseChangeScheme X R K),
    fiberSection_def, fiberSection_def]
  change invertiblePullbackSectionLE (fiberProjection X R K) L ⊤ ⊤ _ _ =
    ((baseChangeScheme X R K).baseRingToStructurePresheaf K).app (op ⊤) (algebraMap R K c) •
      invertiblePullbackSectionLE (fiberProjection X R K) L ⊤ ⊤ _ s
  rw [invertiblePullbackSectionLE_smul]
  congr 1
  have hpb : IsPullback (fiberProjection X R K) (baseChangeScheme X R K ↘ Spec (.of K))
      (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R K))) := by
    rw [baseChangeScheme_over]
    exact IsPullback.of_hasPullback (X ↘ Spec (.of R)) (fiberBaseChangeMor R K)
  have hnat := TauCeti.AlgebraicGeometry.baseRingToStructurePresheaf_app_comp_appLE_of_isPullback
    (g := fiberProjection X R K) (R := R) (R' := K) (W := ⊤) (W' := ⊤) hpb
    (fiberProjection X R K).preimage_top.ge
  simpa [Scheme.Hom.appLE, Scheme.Hom.appTop] using congrArg (· c) hnat

/-- Functorial base-change morphism `Y_K ⟶ X_K` induced by an `R`-morphism `f : Y ⟶ X`. -/
@[expose] noncomputable def fiberMap (R K : Type u) [CommRing R] [CommRing K] [Algebra R K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))]
    (f : Y ⟶ X) [Scheme.Hom.IsOver f (Spec (.of R))] :
    baseChangeScheme Y R K ⟶ baseChangeScheme X R K :=
  Limits.pullback.map (Y ↘ Spec (.of R)) (fiberBaseChangeMor R K)
    (X ↘ Spec (.of R)) (fiberBaseChangeMor R K) f (𝟙 (Spec (.of K))) (𝟙 (Spec (.of R)))
    (by simp) (by simp)

/-- `fiberMap R K f` is a morphism over `Spec (.of K)`. -/
instance instIsOverFiberMap {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    [Scheme.Over Y (Spec (.of R))] (f : Y ⟶ X) [Scheme.Hom.IsOver f (Spec (.of R))] :
    Scheme.Hom.IsOver (fiberMap R K f) (Spec (.of K)) :=
  ⟨by
    rw [baseChangeScheme_over, baseChangeScheme_over]
    dsimp only [baseChangeScheme, fiberMap, Limits.pullback.map]
    rw [Limits.pullback.lift_snd, Category.comp_id]⟩

/-- Commutativity square `fiberMap R K f ≫ fiberProjection X R K = fiberProjection Y R K ≫ f`. -/
@[reassoc] theorem fiberProjection_fiberMap (R K : Type u) [CommRing R] [CommRing K] [Algebra R K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))]
    (f : Y ⟶ X) [Scheme.Hom.IsOver f (Spec (.of R))] :
    fiberMap R K f ≫ fiberProjection X R K = fiberProjection Y R K ≫ f := by
  dsimp only [baseChangeScheme, fiberMap, fiberProjection, Limits.pullback.map]
  rw [Limits.pullback.lift_fst]

private lemma invertiblePullbackSectionLE_eq_pullbackSectionsLE {A B : Scheme.{u}}
    (φ : A ⟶ B) (L : InvertibleSheaf B) (s : Γ(L.obj, ⊤)) :
    invertiblePullbackSectionLE φ L ⊤ ⊤ φ.preimage_top.ge s =
      (eqToIso (InvertibleSheaf.pullback_obj_obj φ L)).inv.app ⊤
        (φ.pullbackSectionsLE L.obj ⊤ ⊤ φ.preimage_top.ge s) := by
  rw [invertiblePullbackSectionLE_eq_res, invertiblePullbackSection_def,
    Scheme.Hom.pullbackSectionsLE_apply]
  have hnat :=
    ((eqToIso (InvertibleSheaf.pullback_obj_obj φ L)).inv).mapPresheaf.naturality_apply
      (homOfLE φ.preimage_top.ge).op (φ.pullbackSections L.obj ⊤ s)
  exact hnat.symm

private noncomputable def invertiblePullbackCongr {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g)
    (L : InvertibleSheaf B) :
    (InvertibleSheaf.pullback f).obj L ≅ (InvertibleSheaf.pullback g).obj L :=
  ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible A)
    (eqToIso (InvertibleSheaf.pullback_obj_obj f L) ≪≫
      (Scheme.Modules.pullbackCongr h).app L.obj ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj g L).symm)

private theorem invertiblePullbackCongr_hom_app_invertiblePullbackSectionLE {A B : Scheme.{u}}
    {f g : A ⟶ B} (h : f = g) (L : InvertibleSheaf B) (s : Γ(L.obj, ⊤)) :
    (invertiblePullbackCongr h L).hom.hom.app ⊤
        (invertiblePullbackSectionLE f L ⊤ ⊤ f.preimage_top.ge s) =
      invertiblePullbackSectionLE g L ⊤ ⊤ g.preimage_top.ge s := by
  subst h
  dsimp only [invertiblePullbackCongr]
  simp only [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, Iso.trans_hom, eqToIso.hom,
    Iso.app_hom]
  simp [Scheme.Modules.pullbackCongr]

private theorem invertiblePullbackComp_inv_app_invertiblePullbackSectionLE {A B C : Scheme.{u}}
    (f : A ⟶ B) (g : B ⟶ C) (L : InvertibleSheaf C) (s : Γ(L.obj, ⊤)) :
    ((InvertibleSheaf.pullbackComp f g).inv.app L).hom.app ⊤
        (invertiblePullbackSectionLE (f ≫ g) L ⊤ ⊤ (f ≫ g).preimage_top.ge s) =
      invertiblePullbackSectionLE f ((InvertibleSheaf.pullback g).obj L) ⊤ ⊤ f.preimage_top.ge
        (invertiblePullbackSectionLE g L ⊤ ⊤ g.preimage_top.ge s) := by
  rw [InvertibleSheaf.pullbackComp_inv_app_hom]
  simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply]
  rw [invertiblePullbackSectionLE_eq_pullbackSectionsLE,
    invertiblePullbackSectionLE_eq_pullbackSectionsLE,
    invertiblePullbackSectionLE_eq_pullbackSectionsLE]
  simp only [eqToIso.inv]
  exact Scheme.Hom.pullbackSectionsLE_comp (f := f) (g := g) (M := L.obj)
    (U := ⊤) (V := ⊤) g.preimage_top.ge (W := ⊤) f.preimage_top.ge s

private theorem invertiblePullbackComp_hom_app_invertiblePullbackSectionLE {A B C : Scheme.{u}}
    (f : A ⟶ B) (g : B ⟶ C) (L : InvertibleSheaf C) (s : Γ(L.obj, ⊤)) :
    ((InvertibleSheaf.pullbackComp f g).hom.app L).hom.app ⊤
        (invertiblePullbackSectionLE f ((InvertibleSheaf.pullback g).obj L) ⊤ ⊤ f.preimage_top.ge
          (invertiblePullbackSectionLE g L ⊤ ⊤ g.preimage_top.ge s)) =
      invertiblePullbackSectionLE (f ≫ g) L ⊤ ⊤ (f ≫ g).preimage_top.ge s := by
  rw [InvertibleSheaf.pullbackComp_hom_app_hom]
  simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply]
  rw [invertiblePullbackSectionLE_eq_pullbackSectionsLE,
    invertiblePullbackSectionLE_eq_pullbackSectionsLE,
    invertiblePullbackSectionLE_eq_pullbackSectionsLE]
  simp only [eqToIso.inv]
  exact Scheme.Hom.pullbackSectionsLE_comp_hom (f := f) (g := g) (M := L.obj)
    (U := ⊤) (V := ⊤) g.preimage_top.ge (W := ⊤) f.preimage_top.ge s

/-- Canonical isomorphism between pulled-back `fiberLineBundle` and `fiberLineBundle` of the
pullback along an `R`-morphism `f : Y ⟶ X`. -/
noncomputable def fiberLineBundlePullbackIso (R K : Type u) [CommRing R] [CommRing K] [Algebra R K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))]
    (f : Y ⟶ X) [Scheme.Hom.IsOver f (Spec (.of R))] (L : InvertibleSheaf X) :
    (InvertibleSheaf.pullback (fiberMap R K f)).obj (fiberLineBundle R K L) ≅
      fiberLineBundle R K ((InvertibleSheaf.pullback f).obj L) :=
  (InvertibleSheaf.pullbackComp (fiberMap R K f) (fiberProjection X R K)).app L ≪≫
    invertiblePullbackCongr (fiberProjection_fiberMap R K f) L ≪≫
    (InvertibleSheaf.pullbackComp (fiberProjection Y R K) f).symm.app L

/-- `fiberLineBundlePullbackIso` transports pulled-back global sections to `fiberSection` of
pullbacks. -/
theorem fiberLineBundlePullbackIso_hom_app_fiberSection (R K : Type u) [CommRing R] [CommRing K]
    [Algebra R K] {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    [Scheme.Over Y (Spec (.of R))] (f : Y ⟶ X) [Scheme.Hom.IsOver f (Spec (.of R))]
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    (fiberLineBundlePullbackIso R K f L).hom.hom.app ⊤
        (invertiblePullbackSectionLE (fiberMap R K f) (fiberLineBundle R K L) ⊤ ⊤
          (fiberMap R K f).preimage_top.ge (fiberSection R K L s)) =
      fiberSection R K ((InvertibleSheaf.pullback f).obj L)
        (invertiblePullbackSectionLE f L ⊤ ⊤ f.preimage_top.ge s) := by
  dsimp only [fiberLineBundlePullbackIso]
  change ((InvertibleSheaf.pullbackComp (fiberProjection Y R K) f).inv.app L).hom.app ⊤
      ((invertiblePullbackCongr (fiberProjection_fiberMap R K f) L).hom.hom.app ⊤
        (((InvertibleSheaf.pullbackComp (fiberMap R K f)
          (fiberProjection X R K)).hom.app L).hom.app ⊤ _)) = _
  rw [fiberSection_def]
  dsimp only [fiberLineBundle]
  rw [invertiblePullbackComp_hom_app_invertiblePullbackSectionLE,
    invertiblePullbackCongr_hom_app_invertiblePullbackSectionLE,
    invertiblePullbackComp_inv_app_invertiblePullbackSectionLE, fiberSection_def]

private noncomputable def baseChangeProdHom (X Y : Scheme.{u}) (R K : Type u) [CommRing R]
    [CommRing K] [Algebra R K] [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))] :
    baseChangeScheme (Limits.pullback (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))) R K ⟶
      Limits.pullback (baseChangeScheme X R K ↘ Spec (.of K))
        (baseChangeScheme Y R K ↘ Spec (.of K)) :=
  Limits.pullback.lift
    (fiberMap R K (Limits.pullback.fst (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))))
    (fiberMap R K (Limits.pullback.snd (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))))
    (by
      rw [baseChangeScheme_over, baseChangeScheme_over]
      dsimp only [baseChangeScheme, fiberMap, Limits.pullback.map]
      rw [Limits.pullback.lift_snd, Limits.pullback.lift_snd])

private noncomputable def baseChangeProdInv (X Y : Scheme.{u}) (R K : Type u) [CommRing R]
    [CommRing K] [Algebra R K] [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))] :
    Limits.pullback (baseChangeScheme X R K ↘ Spec (.of K))
        (baseChangeScheme Y R K ↘ Spec (.of K)) ⟶
      baseChangeScheme (Limits.pullback (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))) R K :=
  Limits.pullback.lift
    (Limits.pullback.lift
      (Limits.pullback.fst _ _ ≫ fiberProjection X R K)
      (Limits.pullback.snd _ _ ≫ fiberProjection Y R K)
      (by
        rw [Category.assoc, Category.assoc]
        have h₁ : fiberProjection X R K ≫ (X ↘ Spec (.of R)) =
            (baseChangeScheme X R K ↘ Spec (.of K)) ≫ fiberBaseChangeMor R K := by
          rw [baseChangeScheme_over]; exact Limits.pullback.condition
        have h₂ : fiberProjection Y R K ≫ (Y ↘ Spec (.of R)) =
            (baseChangeScheme Y R K ↘ Spec (.of K)) ≫ fiberBaseChangeMor R K := by
          rw [baseChangeScheme_over]; exact Limits.pullback.condition
        rw [h₁, h₂, ← Category.assoc, ← Category.assoc, Limits.pullback.condition]))
    (Limits.pullback.snd _ _ ≫ (baseChangeScheme Y R K ↘ Spec (.of K)))
    (by
      change _ ≫ Limits.pullback.snd (X ↘ Spec (.of R)) (Y ↘ Spec (.of R)) ≫
        (Y ↘ Spec (.of R)) = _
      rw [← Category.assoc, Limits.pullback.lift_snd, Category.assoc]
      have h₂ : fiberProjection Y R K ≫ (Y ↘ Spec (.of R)) =
          (baseChangeScheme Y R K ↘ Spec (.of K)) ≫ fiberBaseChangeMor R K := by
        rw [baseChangeScheme_over]; exact Limits.pullback.condition
      rw [h₂, Category.assoc])

private lemma baseChangeProdHom_fst (X Y : Scheme.{u}) (R K : Type u) [CommRing R]
    [CommRing K] [Algebra R K] [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))] :
    baseChangeProdHom X Y R K ≫ Limits.pullback.fst _ _ =
      fiberMap R K (Limits.pullback.fst (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))) :=
  Limits.pullback.lift_fst _ _ _

private lemma baseChangeProdHom_snd (X Y : Scheme.{u}) (R K : Type u) [CommRing R]
    [CommRing K] [Algebra R K] [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))] :
    baseChangeProdHom X Y R K ≫ Limits.pullback.snd _ _ =
      fiberMap R K (Limits.pullback.snd (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))) :=
  Limits.pullback.lift_snd _ _ _

private lemma baseChangeProdInv_fst_fst (X Y : Scheme.{u}) (R K : Type u) [CommRing R]
    [CommRing K] [Algebra R K] [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))] :
    baseChangeProdInv X Y R K ≫
        fiberProjection (Limits.pullback (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))) R K ≫
        Limits.pullback.fst (X ↘ Spec (.of R)) (Y ↘ Spec (.of R)) =
      Limits.pullback.fst _ _ ≫ fiberProjection X R K := by
  exact (Limits.pullback.lift_fst_assoc _ _ _ _).trans (Limits.pullback.lift_fst _ _ _)

private lemma baseChangeProdInv_fst_snd (X Y : Scheme.{u}) (R K : Type u) [CommRing R]
    [CommRing K] [Algebra R K] [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))] :
    baseChangeProdInv X Y R K ≫
        fiberProjection (Limits.pullback (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))) R K ≫
        Limits.pullback.snd (X ↘ Spec (.of R)) (Y ↘ Spec (.of R)) =
      Limits.pullback.snd _ _ ≫ fiberProjection Y R K := by
  exact (Limits.pullback.lift_fst_assoc _ _ _ _).trans (Limits.pullback.lift_snd _ _ _)

private lemma baseChangeProdInv_snd (X Y : Scheme.{u}) (R K : Type u) [CommRing R]
    [CommRing K] [Algebra R K] [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))] :
    baseChangeProdInv X Y R K ≫
        Limits.pullback.snd (Limits.pullback (X ↘ Spec (.of R)) (Y ↘ Spec (.of R)) ↘ Spec (.of R))
          (fiberBaseChangeMor R K) =
      Limits.pullback.snd _ _ ≫ (baseChangeScheme Y R K ↘ Spec (.of K)) := by
  exact Limits.pullback.lift_snd _ _ _

private lemma fiberMap_snd {X Y : Scheme.{u}} {R K : Type u} [CommRing R]
    [CommRing K] [Algebra R K] [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))]
    (f : Y ⟶ X) [Scheme.Hom.IsOver f (Spec (.of R))] :
    fiberMap R K f ≫ Limits.pullback.snd (X ↘ Spec (.of R)) (fiberBaseChangeMor R K) =
      Limits.pullback.snd (Y ↘ Spec (.of R)) (fiberBaseChangeMor R K) := by
  have h := CategoryTheory.comp_over (fiberMap R K f) (Spec (.of K))
  simpa only [baseChangeScheme_over] using h

/-- Canonical base-change isomorphism for fiber products `(X ×_R Y)_K ≅ X_K ×_K Y_K`. -/
noncomputable def baseChangeProdIso (X Y : Scheme.{u}) (R K : Type u) [CommRing R]
    [CommRing K] [Algebra R K] [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))] :
    baseChangeScheme (Limits.pullback (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))) R K ≅
      Limits.pullback (baseChangeScheme X R K ↘ Spec (.of K))
        (baseChangeScheme Y R K ↘ Spec (.of K)) :=
  { hom := baseChangeProdHom X Y R K
    inv := baseChangeProdInv X Y R K
    hom_inv_id := by
      apply Limits.pullback.hom_ext
      · apply Limits.pullback.hom_ext
        · change (baseChangeProdHom X Y R K ≫ baseChangeProdInv X Y R K) ≫
              fiberProjection (Limits.pullback (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))) R K ≫
              Limits.pullback.fst (X ↘ Spec (.of R)) (Y ↘ Spec (.of R)) =
            𝟙 _ ≫ fiberProjection (Limits.pullback (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))) R K ≫
              Limits.pullback.fst (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))
          simp only [Category.assoc, Category.id_comp]
          rw [baseChangeProdInv_fst_fst, ← Category.assoc, baseChangeProdHom_fst,
            fiberProjection_fiberMap]
        · change (baseChangeProdHom X Y R K ≫ baseChangeProdInv X Y R K) ≫
              fiberProjection (Limits.pullback (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))) R K ≫
              Limits.pullback.snd (X ↘ Spec (.of R)) (Y ↘ Spec (.of R)) =
            𝟙 _ ≫ fiberProjection (Limits.pullback (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))) R K ≫
              Limits.pullback.snd (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))
          simp only [Category.assoc, Category.id_comp]
          rw [baseChangeProdInv_fst_snd, ← Category.assoc, baseChangeProdHom_snd,
            fiberProjection_fiberMap]
      · exact (Category.assoc _ _ _).trans <|
          (congrArg (baseChangeProdHom X Y R K ≫ ·) (baseChangeProdInv_snd X Y R K)).trans <|
          (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ (baseChangeScheme Y R K ↘ Spec (.of K)))
            (baseChangeProdHom_snd X Y R K)).trans <|
          (CategoryTheory.comp_over _ (Spec (.of K))).trans <|
          (baseChangeScheme_over _ R K).trans (Category.id_comp _).symm
    inv_hom_id := by
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, baseChangeProdHom_fst, Category.id_comp]
        apply Limits.pullback.hom_ext
        · change (baseChangeProdInv X Y R K ≫
              fiberMap R K (Limits.pullback.fst (X ↘ Spec (.of R)) (Y ↘ Spec (.of R)))) ≫
              fiberProjection X R K =
            Limits.pullback.fst _ _ ≫ fiberProjection X R K
          rw [Category.assoc, fiberProjection_fiberMap, baseChangeProdInv_fst_fst]
        · exact (Category.assoc _ _ _).trans <|
            (congrArg (baseChangeProdInv X Y R K ≫ ·) (fiberMap_snd _)).trans <|
            (baseChangeProdInv_snd X Y R K).trans <|
            (Limits.pullback.condition (f := baseChangeScheme X R K ↘ Spec (.of K))
              (g := baseChangeScheme Y R K ↘ Spec (.of K))).symm.trans <|
            (congrArg (Limits.pullback.fst _ _ ≫ ·) (baseChangeScheme_over X R K))
      · rw [Category.assoc, baseChangeProdHom_snd, Category.id_comp]
        apply Limits.pullback.hom_ext
        · change (baseChangeProdInv X Y R K ≫
              fiberMap R K (Limits.pullback.snd (X ↘ Spec (.of R)) (Y ↘ Spec (.of R)))) ≫
              fiberProjection Y R K =
            Limits.pullback.snd _ _ ≫ fiberProjection Y R K
          rw [Category.assoc, fiberProjection_fiberMap, baseChangeProdInv_fst_snd]
        · exact (Category.assoc _ _ _).trans <|
            (congrArg (baseChangeProdInv X Y R K ≫ ·) (fiberMap_snd _)).trans <|
            (baseChangeProdInv_snd X Y R K).trans <|
            (congrArg (Limits.pullback.snd _ _ ≫ ·) (baseChangeScheme_over Y R K)) }

/-- First projection of `baseChangeProdIso`. -/
@[simp] theorem baseChangeProdIso_hom_fst (X Y : Scheme.{u}) (R K : Type u) [CommRing R]
    [CommRing K] [Algebra R K] [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))] :
    (baseChangeProdIso X Y R K).hom ≫ Limits.pullback.fst _ _ =
      fiberMap R K (Limits.pullback.fst (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))) := by
  exact baseChangeProdHom_fst X Y R K

/-- Second projection of `baseChangeProdIso`. -/
@[simp] theorem baseChangeProdIso_hom_snd (X Y : Scheme.{u}) (R K : Type u) [CommRing R]
    [CommRing K] [Algebra R K] [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))] :
    (baseChangeProdIso X Y R K).hom ≫ Limits.pullback.snd _ _ =
      fiberMap R K (Limits.pullback.snd (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))) := by
  exact baseChangeProdHom_snd X Y R K

/-- `baseChangeProdIso` is a morphism over `Spec (.of K)`. -/
instance instIsOverBaseChangeProdIsoHom (X Y : Scheme.{u}) (R K : Type u) [CommRing R] [CommRing K]
    [Algebra R K] [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))] :
    Scheme.Hom.IsOver (baseChangeProdIso X Y R K).hom (Spec (.of K)) :=
  ⟨by
    change (baseChangeProdIso X Y R K).hom ≫ Limits.pullback.snd _ _ ≫
      (baseChangeScheme Y R K ↘ Spec (.of K)) = _
    rw [← Category.assoc, baseChangeProdIso_hom_snd]
    exact CategoryTheory.comp_over _ (Spec (.of K))⟩

end ArithmeticFiber

section Compactness

/-- Compactness of `(baseChangeScheme (projectiveSpace R n) R K).Analytification K` over proper
nontrivially normed fields `K`. -/
instance instCompactSpaceBaseChangeProjectiveSpace (R K : Type u) [CommRing R]
    [NontriviallyNormedField K] [ProperSpace K] [Algebra R K] (n : ℕ) :
    CompactSpace ((baseChangeScheme (projectiveSpace R n) R K).Analytification K) := by
  let e : projectiveSpace K n ≅ baseChangeScheme (projectiveSpace R n) R K :=
    projectiveSpaceBaseChangeIso R K n
  have he_over : Scheme.Hom.IsOver e.hom (Spec (.of K)) := ⟨by
    rw [baseChangeScheme_over]
    dsimp only [e, fiberBaseChangeMor]
    exact projectiveSpaceBaseChangeIso_hom_snd R K n⟩
  exact (Scheme.Iso.analytificationHomeomorph e).compactSpace

/-- Compactness of fiber products over `Spec (.of R)` passes to the `K`-analytification. -/
instance instCompactSpaceBaseChangeProd {X Y : Scheme.{u}} (R K : Type u) [CommRing R]
    [NontriviallyNormedField K] [Algebra R K] [Scheme.Over X (Spec (.of R))]
    [Scheme.Over Y (Spec (.of R))]
    [CompactSpace ((baseChangeScheme X R K).Analytification K)]
    [CompactSpace ((baseChangeScheme Y R K).Analytification K)] :
    CompactSpace ((baseChangeScheme
      (Limits.pullback (X ↘ Spec (.of R)) (Y ↘ Spec (.of R))) R K).Analytification K) := by
  let e := baseChangeProdIso X Y R K
  have : Scheme.Hom.IsOver e.hom (Spec (.of K)) := instIsOverBaseChangeProdIsoHom X Y R K
  let h1 := Scheme.Iso.analytificationHomeomorph (K := K) e
  let h2 := Scheme.Analytification.prodOverHomeomorph (K := K)
    (X := baseChangeScheme X R K) (Y := baseChangeScheme Y R K)
  exact (h1.trans h2).symm.compactSpace

end Compactness

/-! ### 2. Fiber Supremum Norms, Bounded Sections, and Small Sections -/

section ArchSupNormAndCounts

variable {R K : Type u} [CommRing R] [NormedField K] [Algebra R K]
  {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))] {L : InvertibleSheaf X}

/-- Fiber supremum norm `⨆ p, m.norm ⊤ (fiberSection R K L s) p` of a global section `s`. -/
@[expose] noncomputable def archSupNorm (m : ArchContinuousMetric K (fiberLineBundle R K L))
    (s : Γ(L.obj, ⊤)) : ℝ :=
  ⨆ p : (baseChangeScheme X R K).Analytification K, m.norm ⊤ (fiberSection R K L s) p

/-- Set of global sections `s : Γ(L.obj, ⊤)` bounded by `C` on the fiber analytification. -/
@[expose] def arithBoundedSections (m : ArchContinuousMetric K (fiberLineBundle R K L))
    (C : ℝ) : Set Γ(L.obj, ⊤) :=
  {s | ∀ p : (baseChangeScheme X R K).Analytification K, m.norm ⊤ (fiberSection R K L s) p ≤ C}

/-- Set of small global sections `s : Γ(L.obj, ⊤)` (`m.norm ≤ 1` on `baseChangeScheme X R K`). -/
@[expose] def arithSmallSections (m : ArchContinuousMetric K (fiberLineBundle R K L)) :
    Set Γ(L.obj, ⊤) :=
  arithBoundedSections m 1

/-- Log-cardinality `Real.log (Nat.card (arithBoundedSections m C))` of `C`-bounded sections. -/
@[expose] noncomputable def h0HatBounded (m : ArchContinuousMetric K (fiberLineBundle R K L))
    (C : ℝ) : ℝ :=
  Real.log (Nat.card (arithBoundedSections m C))

/-- Definitional unfolding of `h0HatBounded`. -/
theorem h0HatBounded_def (m : ArchContinuousMetric K (fiberLineBundle R K L)) (C : ℝ) :
    h0HatBounded m C = Real.log (Nat.card (arithBoundedSections m C)) := rfl

section API

variable (m m₁ m₂ : ArchContinuousMetric K (fiberLineBundle R K L))

private lemma bddAbove_range_fiberNorm [CompactSpace ((baseChangeScheme X R K).Analytification K)]
    (s : Γ(L.obj, ⊤)) :
    BddAbove (Set.range fun p : (baseChangeScheme X R K).Analytification K ↦
      m.norm ⊤ (fiberSection R K L s) p) := by
  simpa only [Set.image_univ] using isCompact_univ.bddAbove_image (m.continuousOn_norm ⊤ _)

/-- Membership characterization for `arithBoundedSections`. -/
@[simp, grind =] theorem mem_arithBoundedSections_iff (C : ℝ) (s : Γ(L.obj, ⊤)) :
    s ∈ arithBoundedSections m C ↔
      ∀ p : (baseChangeScheme X R K).Analytification K,
        m.norm ⊤ (fiberSection R K L s) p ≤ C := Iff.rfl

/-- Membership characterization for `arithSmallSections`. -/
@[simp, grind =] theorem mem_arithSmallSections_iff (s : Γ(L.obj, ⊤)) :
    s ∈ arithSmallSections m ↔
      ∀ p : (baseChangeScheme X R K).Analytification K,
        m.norm ⊤ (fiberSection R K L s) p ≤ 1 := Iff.rfl

/-- `0 ∈ arithBoundedSections m C` for `0 ≤ C`. -/
theorem zero_mem_arithBoundedSections {C : ℝ} (hC : 0 ≤ C) :
    (0 : Γ(L.obj, ⊤)) ∈ arithBoundedSections m C := fun p ↦ by
  rw [fiberSection_zero, m.norm_zero]; exact hC

/-- `0 ∈ arithSmallSections m`. -/
@[grind .] theorem zero_mem_arithSmallSections :
    (0 : Γ(L.obj, ⊤)) ∈ arithSmallSections m :=
  zero_mem_arithBoundedSections m zero_le_one

/-- `arithBoundedSections` is monotone in `m` and `C`. -/
theorem arithBoundedSections_mono {m₁ m₂ : ArchContinuousMetric K (fiberLineBundle R K L)}
    {C₁ C₂ : ℝ} (hm : m₁ ≤ m₂) (hC : C₁ ≤ C₂) :
    arithBoundedSections m₁ C₁ ⊆ arithBoundedSections m₂ C₂ := fun _ hs p ↦
  ((ArchContinuousMetric.le_iff_norm_le.mp hm ⊤ _ p).trans (hs p)).trans hC

/-- `arithSmallSections` is monotone in the metric order. -/
theorem arithSmallSections_mono {m₁ m₂ : ArchContinuousMetric K (fiberLineBundle R K L)}
    (h : m₁ ≤ m₂) : arithSmallSections m₁ ⊆ arithSmallSections m₂ :=
  arithBoundedSections_mono h le_rfl

/-- Bounded sections under `m.constTwist c` agree with `C * exp c`-bounded sections of `m`. -/
theorem arithBoundedSections_constTwist (c C : ℝ) :
    arithBoundedSections (m.constTwist c) C = arithBoundedSections m (C * Real.exp c) := by
  ext s
  refine ⟨fun h p ↦ ?_, fun h p ↦ ?_⟩
  · have hp := h p
    rw [ArchContinuousMetric.constTwist_norm, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos c)]
      at hp
    exact hp.trans_eq (mul_comm _ _)
  · rw [ArchContinuousMetric.constTwist_norm, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos c)]
    exact (h p).trans_eq (mul_comm _ _)

/-- `archSupNorm` is always nonnegative. -/
theorem archSupNorm_nonneg (s : Γ(L.obj, ⊤)) : 0 ≤ archSupNorm m s :=
  Real.iSup_nonneg fun _ ↦ m.norm_nonneg _ _ _

/-- `archSupNorm` of `0` vanishes. -/
@[simp, grind =] theorem archSupNorm_zero : archSupNorm m 0 = 0 := by
  simp [archSupNorm]

/-- `archSupNorm` is invariant under negation. -/
@[simp, grind =] theorem archSupNorm_neg (s : Γ(L.obj, ⊤)) :
    archSupNorm m (-s) = archSupNorm m s := by
  simp [archSupNorm]

/-- `archSupNorm` satisfies the triangle inequality on compact analytifications. -/
theorem archSupNorm_add_le [CompactSpace ((baseChangeScheme X R K).Analytification K)]
    (s₁ s₂ : Γ(L.obj, ⊤)) :
    archSupNorm m (s₁ + s₂) ≤ archSupNorm m s₁ + archSupNorm m s₂ := by
  refine Real.iSup_le (fun p ↦ ?_) (add_nonneg (archSupNorm_nonneg m s₁) (archSupNorm_nonneg m s₂))
  rw [fiberSection_add]
  exact (m.norm_add_le ⊤ _ _ p).trans (add_le_add
    (le_ciSup (bddAbove_range_fiberNorm m s₁) p)
    (le_ciSup (bddAbove_range_fiberNorm m s₂) p))

/-- On compact analytifications, pointwise norm bounds by `C ≥ 0` coincide with
`archSupNorm ≤ C`. -/
theorem archSupNorm_le_iff [CompactSpace ((baseChangeScheme X R K).Analytification K)]
    {s : Γ(L.obj, ⊤)} {C : ℝ} (hC : 0 ≤ C) :
    archSupNorm m s ≤ C ↔ s ∈ arithBoundedSections m C :=
  ⟨fun h p ↦ (le_ciSup (bddAbove_range_fiberNorm m s) p).trans h, fun h ↦ Real.iSup_le h hC⟩

/-- Scaling by `c : R` scales `archSupNorm` by `‖algebraMap R K c‖`. -/
theorem archSupNorm_smul (c : R) (s : Γ(L.obj, ⊤)) :
    archSupNorm m (c • s) = ‖algebraMap R K c‖ * archSupNorm m s := by
  simp only [archSupNorm, fiberSection_base_smul, ArchContinuousMetric.norm_base_smul]
  exact (Real.mul_iSup_of_nonneg (norm_nonneg _) _).symm

/-- Constant twist scales `archSupNorm` by `Real.exp (-c)`. -/
theorem archSupNorm_constTwist (c : ℝ) (s : Γ(L.obj, ⊤)) :
    archSupNorm (m.constTwist c) s = Real.exp (-c) * archSupNorm m s := by
  simp only [archSupNorm, ArchContinuousMetric.constTwist_norm]
  exact (Real.mul_iSup_of_nonneg (Real.exp_nonneg _) _).symm

/-- `h0HatBounded` is non-negative when `0 ≤ C` and the bounded set is finite. -/
theorem h0HatBounded_nonneg {C : ℝ} (hC : 0 ≤ C)
    [Finite (arithBoundedSections m C)] : 0 ≤ h0HatBounded m C := by
  have : Nonempty (arithBoundedSections m C) := ⟨⟨0, zero_mem_arithBoundedSections m hC⟩⟩
  exact Real.log_nonneg (Nat.one_le_cast.mpr Nat.card_pos)

end API

end ArchSupNormAndCounts

/-! ### 3. Projective Twisting Sheaves and Fubini–Study Metrics -/

section ProjectiveTwistingSheaf

/-- Canonical twisting sheaf `𝒪(k)` on `projectiveSpace R n` over any commutative ring `R`,
defined via pullback along
`projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))`. -/
@[expose] noncomputable def projTwistingSheaf (R : Type u) [CommRing R] (n : ℕ) (k : ℤ) :
    InvertibleSheaf (projectiveSpace R n) :=
  (InvertibleSheaf.pullback
    (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))).inv).obj
    ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)) k,
      TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (Fin (n + 1) → R) k⟩

/-- Definitional unfolding of `projTwistingSheaf`. -/
theorem projTwistingSheaf_def (R : Type u) [CommRing R] (n : ℕ) (k : ℤ) :
    projTwistingSheaf R n k =
      (InvertibleSheaf.pullback
        (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))).inv).obj
        ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)) k,
          TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (Fin (n + 1) → R) k⟩ := by rfl

/-- Standard homogeneous coordinate global section `Zᵢ ∈ Γ(projectiveSpace R n, 𝒪(1))`. -/
noncomputable def projCoordSection (R : Type u) [CommRing R] (n : ℕ)
    (i : Fin (n + 1)) : Γ((projTwistingSheaf R n 1).obj, ⊤) :=
  let φ := (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))).inv
  let L₀ : InvertibleSheaf (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R
      (Fin (n + 1) → R))) :=
    ⟨Proj.twistingSheaf _ 1, TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R _ 1⟩
  let zᵢ : TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R) 1 :=
    ⟨SymmetricAlgebra.ι R (Fin (n + 1) → R) (Pi.basisFun R (Fin (n + 1)) i),
      TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ _⟩
  invertiblePullbackSectionLE φ L₀ ⊤ ⊤ φ.preimage_top.ge
    (Proj.toTwistingSheaf _ (rfl : (1 : ℤ) = 1) ⊤ zᵢ)

/-- Definitional unfolding of `projCoordSection`. -/
theorem projCoordSection_def (R : Type u) [CommRing R] (n : ℕ) (i : Fin (n + 1)) :
    projCoordSection R n i =
      invertiblePullbackSectionLE
        (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))).inv
        ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)) 1,
          TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R (Fin (n + 1) → R) 1⟩ ⊤ ⊤
        (projSymmetricAlgebraIsoProjectiveSpace
          (Pi.basisFun R (Fin (n + 1)))).inv.preimage_top.ge
        (Proj.toTwistingSheaf _ (rfl : (1 : ℤ) = 1) ⊤
          ⟨SymmetricAlgebra.ι R (Fin (n + 1) → R) (Pi.basisFun R (Fin (n + 1)) i),
            TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ _⟩) := by rfl

/-- The homogeneous coordinate sections `(Z₀, ..., Zₙ)` generate `projTwistingSheaf R n 1`. -/
theorem projCoordSection_isGeneratingFamily (R : Type u) [CommRing R] (n : ℕ) :
    (projTwistingSheaf R n 1).IsGeneratingSectionFamily (projCoordSection R n) := by
  let e := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)
  let f : ULift.{u} (Fin (n + 1)) → SymmetricAlgebra R (Fin (n + 1) → R) :=
    fun i ↦ SymmetricAlgebra.ι R (Fin (n + 1) → R) (Pi.basisFun R (Fin (n + 1)) i.down)
  have hf : ∀ i, f i ∈ 𝒜 1 :=
    fun i ↦ TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ _
  have hcov : ⨆ i : ULift.{u} (Fin (n + 1)), Proj.basicOpen 𝒜 (f i) = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R (Fin (n + 1) → R)
      (fun i : ULift.{u} (Fin (n + 1)) ↦ Pi.basisFun R (Fin (n + 1)) i.down)
      (by
        rw [Set.range_comp', Set.range_eq_univ.mpr ULift.down_surjective, Set.image_univ]
        exact (Pi.basisFun R (Fin (n + 1))).span_eq)
  rw [InvertibleSheaf.isGeneratingSectionFamily_iff, eq_top_iff]
  intro x _
  have hx : e.inv x ∈ (⨆ i : ULift.{u} (Fin (n + 1)), Proj.basicOpen 𝒜 (f i) : (Proj 𝒜).Opens) :=
    by rw [hcov]; exact Opens.mem_top _
  obtain ⟨⟨i⟩, hi⟩ := Opens.mem_iSup.mp hx
  refine Opens.mem_iSup.mpr ⟨i, ?_⟩
  rw [projCoordSection_def]
  dsimp only [projTwistingSheaf]
  rw [nonvanishingLocus_invertiblePullbackSectionLE]
  refine ⟨Opens.mem_top x, ?_⟩
  let zᵢ : 𝒜 1 := ⟨f ⟨i⟩, hf ⟨i⟩⟩
  change e.inv x ∈ (Proj.twistingSheaf 𝒜 ((1 : ℕ) : ℤ)).nonvanishingLocus
    (Proj.toTwistingSheaf 𝒜 (rfl : ((1 : ℕ) : ℤ) = ((1 : ℕ) : ℤ)) ⊤ zᵢ)
  rw [Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf f hf hcov 1 zᵢ]
  exact hi

/-- The pulled-back coordinate sections generate `fiberLineBundle R K (projTwistingSheaf R n 1)`. -/
theorem projCoordSection_fiber_isGeneratingFamily (K R : Type u) [CommRing R] [NormedField K]
    [Algebra R K] (n : ℕ) :
    (fiberLineBundle R K (projTwistingSheaf R n 1)).IsGeneratingSectionFamily
      (fun i ↦ fiberSection R K _ (projCoordSection R n i)) := by
  simpa only [fiberLineBundle, fiberSection_def] using
    isGeneratingSectionFamily_invertiblePullbackSectionLE
      (fiberProjection (projectiveSpace R n) R K) (projCoordSection_isGeneratingFamily R n)

/-- Canonical Fubini–Study metric on `fiberLineBundle R K (projTwistingSheaf R n 1)` defined by
the standard coordinate generating family `(Z₀, ..., Zₙ)`. -/
noncomputable def projFubiniStudyMetric (K R : Type u) [CommRing R] [NormedField K]
    [Algebra R K] (n : ℕ) :
    ArchContinuousMetric K (fiberLineBundle R K (projTwistingSheaf R n 1)) :=
  fubiniStudyMetricOfGeneratingFamily K (fiberLineBundle R K (projTwistingSheaf R n 1))
    (fun i ↦ fiberSection R K _ (projCoordSection R n i))
    (projCoordSection_fiber_isGeneratingFamily K R n)

/-- Definitional unfolding of `projFubiniStudyMetric`. -/
theorem projFubiniStudyMetric_def (K R : Type u) [CommRing R] [NormedField K]
    [Algebra R K] (n : ℕ) :
    projFubiniStudyMetric K R n =
      fubiniStudyMetricOfGeneratingFamily K (fiberLineBundle R K (projTwistingSheaf R n 1))
        (fun i ↦ fiberSection R K _ (projCoordSection R n i))
        (projCoordSection_fiber_isGeneratingFamily K R n) := by rfl

/-- On `D_+(Zᵢ)`, the `projFubiniStudyMetric` norm of `t` satisfies the exact coordinate-chart
formula `‖t‖(p) = |t / Zᵢ|(p) / √(∑ k, |Zₖ / Zᵢ|²(p))`. -/
theorem projFubiniStudyMetric_norm_of_mem (K R : Type u) [CommRing R] [NormedField K]
    [Algebra R K] (n : ℕ) (i : Fin (n + 1))
    (t : Γ((fiberLineBundle R K (projTwistingSheaf R n 1)).obj, ⊤))
    {p : (baseChangeScheme (projectiveSpace R n) R K).Analytification K}
    (hp : p.toScheme ∈ (fiberLineBundle R K (projTwistingSheaf R n 1)).obj.nonvanishingLocus
      (fiberSection R K _ (projCoordSection R n i))) :
    (projFubiniStudyMetric K R n).norm ⊤ t p =
      p.evalNorm _ (InvertibleSheaf.sectionRatio (fiberLineBundle R K (projTwistingSheaf R n 1))
          (fiberSection R K _ (projCoordSection R n i)) t le_rfl) /
        Real.sqrt (∑ k : Fin (n + 1),
          (p.evalNorm _ (InvertibleSheaf.sectionRatio
            (fiberLineBundle R K (projTwistingSheaf R n 1))
            (fiberSection R K _ (projCoordSection R n i))
            (fiberSection R K _ (projCoordSection R n k)) le_rfl)) ^ 2) :=
  fubiniStudyMetricOfGeneratingFamily_norm_of_mem
    (fiberLineBundle R K (projTwistingSheaf R n 1))
    (fun i ↦ fiberSection R K _ (projCoordSection R n i))
    (projCoordSection_fiber_isGeneratingFamily K R n) i t hp

/-- Sum of squared Fubini–Study norms of the coordinate sections equals `1` at every point. -/
theorem projFubiniStudyMetric_sum_sq (K R : Type u) [CommRing R] [NormedField K]
    [Algebra R K] (n : ℕ) (p : (baseChangeScheme (projectiveSpace R n) R K).Analytification K) :
    ∑ k : Fin (n + 1),
      ((projFubiniStudyMetric K R n).norm ⊤
        (fiberSection R K _ (projCoordSection R n k)) p) ^ 2 = 1 :=
  fubiniStudyMetricOfGeneratingFamily_sum_sq
    (fiberLineBundle R K (projTwistingSheaf R n 1))
    (fun i ↦ fiberSection R K _ (projCoordSection R n i))
    (projCoordSection_fiber_isGeneratingFamily K R n) p

/-- Every standard coordinate section `projCoordSection R n k` lies in
`arithSmallSections (projFubiniStudyMetric K R n)`. -/
theorem projCoordSection_mem_arithSmallSections (K R : Type u) [CommRing R] [NormedField K]
    [Algebra R K] (n : ℕ) (k : Fin (n + 1)) :
    projCoordSection R n k ∈ arithSmallSections (projFubiniStudyMetric K R n) := by
  rw [mem_arithSmallSections_iff]
  intro p
  exact (ArchContinuousMetric.mem_smallSections_iff _ _).mp
    (mem_smallSections_fubiniStudyMetricOfGeneratingFamily
      (fiberLineBundle R K (projTwistingSheaf R n 1))
      (fun i ↦ fiberSection R K _ (projCoordSection R n i))
      (projCoordSection_fiber_isGeneratingFamily K R n) k) p

end ProjectiveTwistingSheaf

end AlgebraicGeometry
