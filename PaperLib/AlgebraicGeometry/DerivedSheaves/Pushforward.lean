module

public import PaperLib.AlgebraicGeometry.DerivedSheaves.Hypercohomology.Acyclic
public import PaperLib.AlgebraicGeometry.DerivedSheaves.Quasicoherent.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Quasicoherent

import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
import TauCeti.AlgebraicGeometry.Modules.Tilde.Presheaf

/-!
# Scheme-Module Derived Pushforward, Affine Collapse, and QCQS Quasi-Coherence

Bounded-below total right derived pushforward `Rf_* : D⁺(𝒪_X) ⥤ D⁺(𝒪_Y)` and hyper-direct-image
functors `ℝⁿf_* : D⁺(𝒪_X) ⥤ Mod(𝒪_Y)` along morphisms of schemes `f : X ⟶ Y`, together with affine
derived collapse and quasi-coherence of higher and derived direct images along quasi-compact
quasi-separated morphisms:

* **Scheme hypercohomology and derived pushforwards**: recovery of `Scheme.Modules.Cohomology M i`
  from site hypercohomology on `M[0]⁺`, triangulated `Scheme.Hom.derivedPushforwardPlus` (`Rf_*`),
  homological `Scheme.Hom.hyperDirectImage` (`ℝⁿf_*`), recovery of `f.higherDirectImage q` on
  `M[0]⁺`, and negative-degree vanishing.
* **Affine morphism collapse**: along an affine morphism `f : X ⟶ Y`, `(f_* M)[0]⁺ ≅ Rf_*(M[0]⁺)`
  for quasi-coherent `M`, and `ℝⁿf_*(K) ≅ f_*(Hⁿ(K))` for every `K : D⁺(𝒪_X)` with quasi-coherent
  cohomology (`hyperDirectImageIsoPushforwardHomologyOfIsAffineHom`).
* **Quasi-coherence along qcqs morphisms and `D⁺_QCoh` preservation**: re-exporting
  `TauCeti`'s `Scheme.Hom.isQuasicoherent_higherDirectImage` along a quasi-compact quasi-separated
  morphism `f : X ⟶ Y`, proves that `Rf_*` carries `D⁺_QCoh(X)` into `D⁺_QCoh(Y)`
  (`derivedQuasicoherentPlus_derivedPushforwardPlus`).

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.hypercohomologySingleZeroAddEquivCohomology`.
* `AlgebraicGeometry.Scheme.Hom.derivedPushforwardPlus`,
  `AlgebraicGeometry.Scheme.Hom.hyperDirectImage`,
  `AlgebraicGeometry.Scheme.Hom.singleZeroCompHyperDirectImageIso`,
  `AlgebraicGeometry.Scheme.Hom.isZero_hyperDirectImage_singleZero_of_neg`.
* `AlgebraicGeometry.Scheme.Hom.isIso_singleZeroDerivedPushforwardPlus_of_isAffineHom`,
  `AlgebraicGeometry.Scheme.Hom.singleZeroDerivedPushforwardPlusIsoOfIsAffineHom`,
  `AlgebraicGeometry.Scheme.Hom.hyperDirectImageIsoPushforwardHomologyOfIsAffineHom`.
* `AlgebraicGeometry.Scheme.Hom.derivedQuasicoherentPlus_derivedPushforwardPlus`,
  `AlgebraicGeometry.Scheme.Hom.isQuasicoherent_hyperDirectImage`,
  `AlgebraicGeometry.Scheme.Hom.nontrivial_hyperDirectImage_zero_specZ_and_isZero_succ`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated Opposite TopologicalSpace AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

/-! ### 1. Scheme hypercohomology recovery and scheme-module derived pushforward -/

namespace AlgebraicGeometry.Scheme.Modules

/-- On a scheme `X`, the `i`-th hypercohomology of the underlying abelian sheaf of an `𝒪_X`-module
`M` placed in degree `0` is canonically additively equivalent to `Scheme.Modules.Cohomology M i`. -/
noncomputable def hypercohomologySingleZeroAddEquivCohomology {X : Scheme.{u}}
    [HasDerivedCategory (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
    [HasDerivedCategory AddCommGrpCat.{u}] (M : X.Modules) (i : ℕ) :
    (Sheaf.hypercohomologyFunctor (Opens.grothendieckTopology X) AddCommGrpCat.{u} i).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj ((toSheaf X).obj M)) ≃+ Cohomology M i :=
  Sheaf.hypercohomologySingleZeroAddEquivH (Opens.grothendieckTopology X) ((toSheaf X).obj M) i

/-- Unfolding identity for `hypercohomologySingleZeroAddEquivCohomology`. -/
lemma hypercohomologySingleZeroAddEquivCohomology_def {X : Scheme.{u}}
    [HasDerivedCategory (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
    [HasDerivedCategory AddCommGrpCat.{u}] (M : X.Modules) (i : ℕ) :
    hypercohomologySingleZeroAddEquivCohomology M i =
      Sheaf.hypercohomologySingleZeroAddEquivH (Opens.grothendieckTopology X)
        ((toSheaf X).obj M) i := (rfl)

/-- Pointwise evaluation of `hypercohomologySingleZeroAddEquivCohomology` agrees with
`Sheaf.hypercohomologySingleZeroAddEquivH` on the underlying abelian sheaf `(toSheaf X).obj M`. -/
@[simp, grind =]
lemma hypercohomologySingleZeroAddEquivCohomology_apply {X : Scheme.{u}}
    [HasDerivedCategory (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
    [HasDerivedCategory AddCommGrpCat.{u}] (M : X.Modules) (i : ℕ)
    (x : (Sheaf.hypercohomologyFunctor (Opens.grothendieckTopology X) AddCommGrpCat.{u} i).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj ((toSheaf X).obj M))) :
    hypercohomologySingleZeroAddEquivCohomology M i x =
      Sheaf.hypercohomologySingleZeroAddEquivH (Opens.grothendieckTopology X)
        ((toSheaf X).obj M) i x := (rfl)

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

section SchemePushforwardDefs

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  [HasDerivedCategory X.Modules] [HasDerivedCategory Y.Modules]

/-- Along a morphism of schemes `f : X ⟶ Y` admitting derived categories of module sheaves, the
bounded-below derived pushforward `Rf_* : D⁺(𝒪_X) ⥤ D⁺(𝒪_Y)` is
`(Scheme.Modules.pushforward f).rightDerivedFunctorPlus`. -/
@[expose]
noncomputable def derivedPushforwardPlus :
    DerivedCategory.Plus X.Modules ⥤ DerivedCategory.Plus Y.Modules :=
  (Scheme.Modules.pushforward f).rightDerivedFunctorPlus

/-- Unfolding identity for `AlgebraicGeometry.Scheme.Hom.derivedPushforwardPlus`. -/
lemma derivedPushforwardPlus_def :
    f.derivedPushforwardPlus = (Scheme.Modules.pushforward f).rightDerivedFunctorPlus := (rfl)

/-- On objects, `f.derivedPushforwardPlus` acts as
`(Scheme.Modules.pushforward f).rightDerivedFunctorPlus`. -/
@[simp, grind =]
lemma derivedPushforwardPlus_obj (K : DerivedCategory.Plus X.Modules) :
    f.derivedPushforwardPlus.obj K =
      (Scheme.Modules.pushforward f).rightDerivedFunctorPlus.obj K := (rfl)

/-- On morphisms, `f.derivedPushforwardPlus` acts as
`(Scheme.Modules.pushforward f).rightDerivedFunctorPlus`. -/
@[simp, grind =]
lemma derivedPushforwardPlus_map {K L : DerivedCategory.Plus X.Modules} (φ : K ⟶ L) :
    f.derivedPushforwardPlus.map φ =
      (Scheme.Modules.pushforward f).rightDerivedFunctorPlus.map φ := (rfl)

/-- `f.derivedPushforwardPlus` commutes with integer shifts. -/
noncomputable instance instCommShiftDerivedPushforwardPlus :
    f.derivedPushforwardPlus.CommShift ℤ :=
  inferInstanceAs ((Scheme.Modules.pushforward f).rightDerivedFunctorPlus.CommShift ℤ)

/-- Scheme-module bounded-below derived pushforward is triangulated. -/
instance instIsTriangulatedDerivedPushforwardPlus :
    f.derivedPushforwardPlus.IsTriangulated :=
  inferInstanceAs (Scheme.Modules.pushforward f).rightDerivedFunctorPlus.IsTriangulated

/-- Along a morphism of schemes `f : X ⟶ Y` admitting derived categories of module sheaves, the
`n`-th hyper-direct-image functor `ℝⁿf_* : D⁺(𝒪_X) ⥤ Y.Modules` (`n : ℤ`) is
`(Scheme.Modules.pushforward f).rightDerivedPlusCohomology n`. -/
@[expose]
noncomputable def hyperDirectImage (n : ℤ) : DerivedCategory.Plus X.Modules ⥤ Y.Modules :=
  (Scheme.Modules.pushforward f).rightDerivedPlusCohomology n

/-- Unfolding identity for `AlgebraicGeometry.Scheme.Hom.hyperDirectImage`. -/
lemma hyperDirectImage_def (n : ℤ) :
    f.hyperDirectImage n = (Scheme.Modules.pushforward f).rightDerivedPlusCohomology n := (rfl)

/-- On objects, `f.hyperDirectImage n` evaluates the `n`-th derived homology functor on
`f.derivedPushforwardPlus.obj K`. -/
@[simp, grind =]
lemma hyperDirectImage_obj (n : ℤ) (K : DerivedCategory.Plus X.Modules) :
    (f.hyperDirectImage n).obj K =
      (DerivedCategory.homologyFunctor Y.Modules n).obj
        (DerivedCategory.Plus.ι.obj (f.derivedPushforwardPlus.obj K)) := (rfl)

/-- On morphisms, `f.hyperDirectImage n` applies the `n`-th derived homology functor to
`f.derivedPushforwardPlus.map φ`. -/
@[simp, grind =]
lemma hyperDirectImage_map (n : ℤ) {K L : DerivedCategory.Plus X.Modules} (φ : K ⟶ L) :
    (f.hyperDirectImage n).map φ =
      (DerivedCategory.homologyFunctor Y.Modules n).map
        (DerivedCategory.Plus.ι.map (f.derivedPushforwardPlus.map φ)) := (rfl)

/-- Every scheme-module hyper-direct-image functor is additive. -/
instance instAdditiveHyperDirectImage (n : ℤ) : (f.hyperDirectImage n).Additive := by
  rw [hyperDirectImage_def]; infer_instance

/-- Every scheme-module hyper-direct-image functor is homological. -/
instance instIsHomologicalHyperDirectImage (n : ℤ) : (f.hyperDirectImage n).IsHomological := by
  rw [hyperDirectImage_def]; infer_instance

/-- Evaluating the `q`-th scheme-module hyper-direct-image `ℝ^q f_*` (`q : ℕ`) on degree-zero
single complexes recovers `f.higherDirectImage q`. -/
noncomputable def singleZeroCompHyperDirectImageIso (q : ℕ) :
    DerivedCategory.Plus.singleFunctor X.Modules 0 ⋙ f.hyperDirectImage q ≅
      f.higherDirectImage q :=
  (Scheme.Modules.pushforward f).singleZeroCompRightDerivedPlusCohomologyIso q

/-- Negative-degree scheme-module hyper-direct-images vanish on degree-zero single modules. -/
theorem isZero_hyperDirectImage_singleZero_of_neg (M : X.Modules) {n : ℤ} (hn : n < 0) :
    IsZero ((f.hyperDirectImage n).obj
      ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj M)) :=
  (Scheme.Modules.pushforward f).isZero_rightDerivedPlusCohomology_single_of_lt M hn

end SchemePushforwardDefs

/-! ### 2. Affine morphism collapse on single sheaves and `D⁺_QCoh` complexes -/

section AffineCollapse

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
  [HasDerivedCategory X.Modules] [HasDerivedCategory Y.Modules]

/-- **Affine morphism single-complex collapse.** For an affine morphism `f : X ⟶ Y` and every
quasi-coherent `𝒪_X`-module `M`, `(f_* M)[0]⁺ ⟶ Rf_*(M[0]⁺)` is an isomorphism. -/
theorem isIso_singleZeroDerivedPushforwardPlus_of_isAffineHom
    (M : X.Modules) [M.IsQuasicoherent] :
    IsIso ((Scheme.Modules.pushforward f).singleZeroRightDerivedFunctorPlusComparison.app M) :=
  (Scheme.Modules.pushforward f).isIso_singleZeroRightDerivedFunctorPlusComparison_app M
    (fun q ↦ f.isZero_higherDirectImage_succ_of_isAffineHom M q)

/-- Bundled isomorphism `(f_* M)[0]⁺ ≅ Rf_*(M[0]⁺)` in `DerivedCategory.Plus Y.Modules` for a
quasi-coherent `𝒪_X`-module `M` along an affine morphism `f : X ⟶ Y`. -/
noncomputable def singleZeroDerivedPushforwardPlusIsoOfIsAffineHom
    (M : X.Modules) [M.IsQuasicoherent] :
    (DerivedCategory.Plus.singleFunctor Y.Modules 0).obj ((Scheme.Modules.pushforward f).obj M) ≅
      f.derivedPushforwardPlus.obj ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj M) :=
  (Scheme.Modules.pushforward f).singleZeroRightDerivedFunctorPlusIso M
    (fun q ↦ f.isZero_higherDirectImage_succ_of_isAffineHom M q)

/-- The forward morphism of `f.singleZeroDerivedPushforwardPlusIsoOfIsAffineHom M` is the
canonical comparison morphism `(f_* M)[0]⁺ ⟶ Rf_*(M[0]⁺)`. -/
@[simp, grind =]
lemma singleZeroDerivedPushforwardPlusIsoOfIsAffineHom_hom
    (M : X.Modules) [M.IsQuasicoherent] :
    (f.singleZeroDerivedPushforwardPlusIsoOfIsAffineHom M).hom =
      (Scheme.Modules.pushforward f).singleZeroRightDerivedFunctorPlusComparison.app M :=
  (Scheme.Modules.pushforward f).singleZeroRightDerivedFunctorPlusIso_hom M
    (fun q ↦ f.isZero_higherDirectImage_succ_of_isAffineHom M q)

/-- **Affine morphism collapse on `D⁺_QCoh` complexes**: along an affine morphism `f : X ⟶ Y`, for
every `K : DerivedCategory.Plus X.Modules` whose underlying complex lies in
`derivedQuasicoherent X` and every `n : ℤ`, there is a canonical isomorphism
`ℝⁿf_*(K) ≅ f_*(Hⁿ(K))`. -/
noncomputable def hyperDirectImageIsoPushforwardHomologyOfIsAffineHom
    (K : DerivedCategory.Plus X.Modules)
    (hK : Scheme.Modules.derivedQuasicoherent X (DerivedCategory.Plus.ι.obj K)) (n : ℤ) :
    (f.hyperDirectImage n).obj K ≅
      (Scheme.Modules.pushforward f).obj
        ((DerivedCategory.Plus.homologyFunctor X.Modules n).obj K) :=
  (Scheme.Modules.pushforward f).rightDerivedPlusCohomologyIsoOfAcyclic
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)
    (fun M hM q ↦ @isZero_higherDirectImage_succ_of_isAffineHom _ _ f _ M hM q) K hK n

end AffineCollapse

/-! ### 3. Quasi-coherence along qcqs morphisms and `D⁺_QCoh` preservation -/

section QCQSHigherDirectImage

/-- **`D⁺_QCoh` preservation under qcqs derived pushforward**: along a quasi-compact
quasi-separated morphism `f : X ⟶ Y`, `f.derivedPushforwardPlus` maps any bounded-below complex `K`
with quasi-coherent cohomology to an object in `derivedQuasicoherentPlus Y`. -/
theorem derivedQuasicoherentPlus_derivedPushforwardPlus {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f]
    [HasDerivedCategory X.Modules] [HasDerivedCategory Y.Modules]
    (K : DerivedCategory.Plus X.Modules)
    (hK : Scheme.Modules.derivedQuasicoherent X (DerivedCategory.Plus.ι.obj K)) :
    Scheme.Modules.derivedQuasicoherentPlus Y
      (DerivedCategory.Plus.ι.obj (f.derivedPushforwardPlus.obj K)) := by
  have : ObjectProperty.IsWeakSerreClass (C := Y.Modules)
      (SheafOfModules.isQuasicoherent Y.ringCatSheaf) :=
    Scheme.Modules.instIsWeakSerreClassIsQuasicoherentMod Y
  exact (Scheme.Modules.pushforward f).cohomologicalPlus_rightDerivedFunctorPlus
    (P := SheafOfModules.isQuasicoherent X.ringCatSheaf)
    (Q := SheafOfModules.isQuasicoherent Y.ringCatSheaf)
    (fun M hM q ↦ @isQuasicoherent_higherDirectImage _ _ f _ _ M hM q) K hK

/-- Every hyper-direct-image sheaf `ℝⁿf_*(K)` (`n : ℤ`) of a complex `K : D⁺(𝒪_X)` with
quasi-coherent cohomology along a qcqs morphism `f : X ⟶ Y` is quasi-coherent. -/
theorem isQuasicoherent_hyperDirectImage {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f]
    [HasDerivedCategory X.Modules] [HasDerivedCategory Y.Modules]
    (K : DerivedCategory.Plus X.Modules)
    (hK : Scheme.Modules.derivedQuasicoherent X (DerivedCategory.Plus.ι.obj K)) (n : ℤ) :
    ((f.hyperDirectImage n).obj K).IsQuasicoherent :=
  (f.derivedQuasicoherentPlus_derivedPushforwardPlus K hK).1 n

end QCQSHigherDirectImage

/-! ### 4. Concrete scheme-module witness -/

section ConcreteWitness

/-- Concrete scheme-module witness: on `Spec ℤ`, the zeroth hyper-direct-image of `ℤ~[0]⁺` along
`𝟙 (Spec ℤ)` is quasi-coherent with nontrivial global sections, while all positive
hyper-direct-images vanish. -/
theorem nontrivial_hyperDirectImage_zero_specZ_and_isZero_succ :
    let X : Scheme.{0} := Spec (CommRingCat.of ℤ)
    let M : X.Modules := tilde (ModuleCat.of (CommRingCat.of ℤ) ℤ)
    let _ := HasDerivedCategory.standard X.Modules
    (((Scheme.Hom.hyperDirectImage (𝟙 X) 0).obj
        ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj M)).IsQuasicoherent) ∧
      Nontrivial (Γ(((Scheme.Hom.hyperDirectImage (𝟙 X) 0).obj
        ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj M)), ⊤)) ∧
      ∀ q : ℕ, IsZero ((Scheme.Hom.hyperDirectImage (𝟙 X) (q + 1 : ℕ)).obj
        ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj M)) := by
  let X : Scheme.{0} := Spec (CommRingCat.of ℤ)
  let M : X.Modules := tilde (ModuleCat.of (CommRingCat.of ℤ) ℤ)
  let _ := HasDerivedCategory.standard X.Modules
  have e0 : (Scheme.Hom.hyperDirectImage (𝟙 X) 0).obj
      ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj M) ≅
      (Scheme.Hom.higherDirectImage (𝟙 X) 0).obj M :=
    (Scheme.Hom.singleZeroCompHyperDirectImageIso (𝟙 X) 0).app M
  refine ⟨(SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e0.symm
    (Scheme.Hom.isQuasicoherent_higherDirectImage (𝟙 X) M 0), ?_, fun q ↦ ?_⟩
  · let eM : (Scheme.Hom.higherDirectImage (𝟙 X) 0).obj M ≅ M :=
      (Scheme.Hom.higherDirectImageZeroIso (𝟙 X)).app M ≪≫
        (SheafOfModules.pushforwardId X.ringCatSheaf).app M
    let eSec : Γ(((Scheme.Hom.hyperDirectImage (𝟙 X) 0).obj
        ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj M)), ⊤) ≃+ Γ(M, ⊤) :=
      ((SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).mapIso
        (e0 ≪≫ eM)).toLinearEquiv.toAddEquiv
    let eZ : (ModuleCat.of (CommRingCat.of ℤ) ℤ) ≃+ Γ(M, ⊤) :=
      (tilde.isoTop (ModuleCat.of (CommRingCat.of ℤ) ℤ)).toLinearEquiv.toAddEquiv
    exact @Equiv.nontrivial _ ℤ (eSec.trans eZ.symm).toEquiv inferInstance
  · exact (Scheme.Hom.isZero_higherDirectImage_succ_of_isAffineHom (𝟙 X) M q).of_iso
      ((Scheme.Hom.singleZeroCompHyperDirectImageIso (𝟙 X) (q + 1)).app M)

end ConcreteWitness

end AlgebraicGeometry.Scheme.Hom
