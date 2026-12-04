/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.AmpleBundle
public import PaperLib.AlgebraicGeometry.AbelianVariety.LineBundle.Ample
public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.CubeTheorem
public import PaperLib.AlgebraicGeometry.AbelianVariety.MultiplicationDegree
public import PaperLib.AlgebraicGeometry.AbelianVariety.PicardSeesaw
public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
public import PaperLib.AlgebraicGeometry.PicardFunctor.Poincare
public import PaperLib.AlgebraicGeometry.ThetaFunction.Koizumi
public import TauCeti.AlgebraicGeometry.AbelianVariety.Albanese
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny
public import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Rigidity
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Abelian Schemes, Dual Abelian Varieties, Polarizations, and Theta Divisors

Foundational theory of abelian schemes over arbitrary base schemes, unconditional Theorem of the
Cube over arbitrary fields, functorial algebraically trivial Picard presheaves, dual abelian
varieties and universal Poincaré bundles, Mumford homomorphisms, polarizations and principal
polarizations, scheme-theoretic theta divisors, and Riemann theta parity and odd-characteristic
vanishing under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.AlgebraicGeometry.IsAbelianScheme` and `PaperLib.AlgebraicGeometry.AbelianScheme`:
  proper smooth geometrically connected commutative group schemes over an arbitrary base scheme
  `S`, stable under base change along any morphism `S' ⟶ S` and compatible with `AbelianVariety K`.
* `PaperLib.AlgebraicGeometry.AbelianVariety.satisfiesCubeIdentity`: Mumford's Theorem of the Cube
  proved unconditionally over every ground field `K`, together with unconditional quadratic `[n]^*`
  pullback formulas and finite-extension symmetric very ample existence.
* `PaperLib.AlgebraicGeometry.AbelianVariety.rigidifiedPicard`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.picZeroFunctor`, and
  `PaperLib.AlgebraicGeometry.AbelianVariety.IsDualAbelianVariety`: contravariant functorial
  rigidified and algebraically trivial Picard presheaves, universal Poincaré bundle, uniqueness of
  the dual abelian variety up to canonical isomorphism, dual homomorphisms `dualHom`, and Mumford's
  homomorphism `mumfordHom` with kernel `IsPrimitiveLineBundle`.
* `PaperLib.AlgebraicGeometry.AbelianVariety.IsPolarizationHom`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.IsPrincipalPolarizationHom`, and
  `PaperLib.AlgebraicGeometry.AbelianVariety.IsThetaDivisor`: polarizations, principal
  polarizations, and effective Cartier theta divisors on abelian varieties.
* `PaperLib.AlgebraicGeometry.riemannTheta_neg`,
  `PaperLib.AlgebraicGeometry.thetaChar_riemannTheta_neg_halfIntRep`,
  `PaperLib.AlgebraicGeometry.thetaChar_riemannTheta_zero_of_isOddThetaChar`, and
  `PaperLib.AlgebraicGeometry.riemannThetaZeroLocus`: evenness of Riemann's theta series, sign
  parity of theta functions with half-integer characteristics, vanishing of odd theta
  characteristics at the origin, and non-empty proper lattice-periodic analytic theta divisors.

## References

* J. S. Milne, *Abelian Varieties*, in *Arithmetic Geometry*, Springer, 1986,
  DOI `10.1007/978-1-4613-8655-1_5`.
* S. Lang, *Abelian Varieties*, Springer, 1983, DOI `10.1007/978-1-4419-8534-7`.
* C. Birkenhake and H. Lange, *Complex Abelian Varieties*, Springer, 1992,
  DOI `10.1007/978-3-662-02788-2`.
-/

public section

open CategoryTheory Limits Opposite CartesianMonoidalCategory MonObj
open scoped MonoidalCategory

universe u

/-! ### 1. Abelian Schemes over Arbitrary Base Schemes -/

namespace PaperLib.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-- A group object `G : Over S` over a base scheme `S` is an **abelian scheme** over `S` if its
group law is commutative and its structure morphism `G.hom` is proper, smooth, and has
geometrically connected fibres. -/
def IsAbelianScheme {S : Scheme.{u}} (G : Over S) [GrpObj G] : Prop :=
  IsCommMonObj G ∧ IsProper G.hom ∧ Smooth G.hom ∧ GeometricallyConnected G.hom

theorem isAbelianScheme_def {S : Scheme.{u}} (G : Over S) [GrpObj G] :
    IsAbelianScheme G =
      (IsCommMonObj G ∧ IsProper G.hom ∧ Smooth G.hom ∧ GeometricallyConnected G.hom) := by rfl

/-- `G : Over S` is an abelian scheme iff it is commutative, proper, smooth, and geom. connected. -/
@[grind =]
theorem isAbelianScheme_iff {S : Scheme.{u}} (G : Over S) [GrpObj G] :
    IsAbelianScheme G ↔
      IsCommMonObj G ∧ IsProper G.hom ∧ Smooth G.hom ∧ GeometricallyConnected G.hom := by
  rw [IsAbelianScheme]

/-- An **abelian scheme** over a base scheme `S` is a commutative group object in `Over S` whose
underlying morphism to `S` is proper, smooth, and geometrically connected. -/
structure AbelianScheme (S : Scheme.{u}) where
  /-- The underlying scheme over `S`. -/
  toOver : Over S
  /-- The group-scheme structure on `toOver` in `Over S`. -/
  grpObj : GrpObj toOver := by infer_instance
  /-- Commutativity of the group-scheme multiplication on `toOver`. -/
  isCommMonObj : IsCommMonObj toOver := by infer_instance
  /-- Properness of the structure morphism `toOver.hom`. -/
  isProper : IsProper toOver.hom := by infer_instance
  /-- Smoothness of the structure morphism `toOver.hom`. -/
  smooth : Smooth toOver.hom := by infer_instance
  /-- Geometric connectedness of the fibres of `toOver.hom`. -/
  geometricallyConnected : GeometricallyConnected toOver.hom := by infer_instance

namespace AbelianScheme

attribute [instance] grpObj isCommMonObj isProper smooth geometricallyConnected

variable {S S' : Scheme.{u}}

/-- The underlying scheme of an abelian scheme over `S`. -/
abbrev toScheme (G : AbelianScheme S) : Scheme.{u} := G.toOver.left

/-- The structure morphism `G.toScheme ⟶ S` of an abelian scheme over `S`. -/
abbrev hom (G : AbelianScheme S) : G.toScheme ⟶ S := G.toOver.hom

/-- The identity section `S ⟶ G.toScheme` of an abelian scheme over `S`. -/
noncomputable abbrev zeroSection (G : AbelianScheme S) : S ⟶ G.toScheme := (η[G.toOver]).left

@[grind =]
theorem zeroSection_comp_hom (G : AbelianScheme S) : G.zeroSection ≫ G.hom = 𝟙 S := by
  simp

/-- Every `AbelianScheme S` satisfies `IsAbelianScheme` on its underlying `Over S` object. -/
theorem isAbelianScheme (G : AbelianScheme S) : IsAbelianScheme G.toOver := by
  rw [isAbelianScheme_iff]
  exact ⟨G.isCommMonObj, G.isProper, G.smooth, G.geometricallyConnected⟩

/-- The zero-dimensional trivial abelian scheme `𝟙_ (Over S)` over any base scheme `S`. -/
noncomputable def trivial (S : Scheme.{u}) : AbelianScheme S where
  toOver := 𝟙_ (Over S)
  isProper := by change IsProper (𝟙 S); infer_instance
  smooth := by change Smooth (𝟙 S); infer_instance
  geometricallyConnected := by
    have _ : GeometricallyIntegral (𝟙 S) :=
      TauCeti.AlgebraicGeometry.geometricallyIntegral_of_isIso (𝟙 S)
    exact inferInstanceAs (GeometricallyConnected (𝟙 S))

@[simp, grind =]
theorem trivial_toOver (S : Scheme.{u}) : (trivial S).toOver = 𝟙_ (Over S) := by rfl

@[simp, grind =]
theorem trivial_toScheme (S : Scheme.{u}) : (trivial S).toScheme = S := by
  change (𝟙_ (Over S)).left = S
  rfl

/-- Base change of an abelian scheme `G` over `S` along any morphism of schemes `g : S' ⟶ S`. -/
noncomputable def baseChange (G : AbelianScheme S) (g : S' ⟶ S) : AbelianScheme S' :=
  let CG : CommGrp (Over S') := (Over.pullback g).mapCommGrp.obj (CommGrp.mk G.toOver)
  { toOver := (Over.pullback g).obj G.toOver
    grpObj := CG.toGrp.grp
    isCommMonObj := inferInstanceAs (IsCommMonObj CG.X)
    isProper := by
      change IsProper (pullback.snd G.toOver.hom g)
      infer_instance
    smooth := by
      change Smooth (pullback.snd G.toOver.hom g)
      infer_instance
    geometricallyConnected := by
      change GeometricallyConnected (pullback.snd G.toOver.hom g)
      infer_instance }

@[simp, grind =]
theorem baseChange_toOver (G : AbelianScheme S) (g : S' ⟶ S) :
    (G.baseChange g).toOver = (Over.pullback g).obj G.toOver := by rfl

@[simp, grind =]
theorem baseChange_toScheme (G : AbelianScheme S) (g : S' ⟶ S) :
    (G.baseChange g).toScheme = pullback G.toOver.hom g := by rfl

/-- Every `AbelianVariety K` over a field `K` is canonically an `AbelianScheme (Spec (.of K))`. -/
noncomputable def ofAbelianVariety {K : Type u} [Field K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) : AbelianScheme (Spec (.of K)) where
  toOver := A.toOver

@[simp, grind =]
theorem ofAbelianVariety_toOver {K : Type u} [Field K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    (ofAbelianVariety A).toOver = A.toOver := by rfl

@[simp, grind =]
theorem ofAbelianVariety_toScheme {K : Type u} [Field K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) :
    (ofAbelianVariety A).toScheme = A.toScheme := by rfl

end AbelianScheme

end PaperLib.AlgebraicGeometry

/-! ### 2. Unconditional Theorem of the Cube over Arbitrary Fields -/

namespace PaperLib.AlgebraicGeometry.AbelianVariety

open _root_.AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open scoped Hom CategoryTheory.MonObj

section UnconditionalCubeTheorem

variable {K : Type u} [Field K]

/-- Canonical first projection `(A.baseChange L).toScheme ⟶ A.toScheme` for a field extension
`K → L`. -/
noncomputable def baseChangeSchemeProj (A : AbelianVariety K) (L : Type u) [Field L]
    [Algebra K L] : (A.baseChange L).toScheme ⟶ A.toScheme :=
  (eqToHom (baseChange_toOver A L)).left ≫
    pullback.fst A.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L)))

/-- Definitional unfolding of `baseChangeSchemeProj A L`. -/
theorem baseChangeSchemeProj_def (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    baseChangeSchemeProj A L =
      (eqToHom (baseChange_toOver A L)).left ≫
        pullback.fst A.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by rfl

/-- The canonical projection `baseChangeSchemeProj A L` forms a Cartesian square over
`Spec L ⟶ Spec K`. -/
theorem isPullback_baseChangeSchemeProj (A : AbelianVariety K) (L : Type u) [Field L]
    [Algebra K L] :
    IsPullback (baseChangeSchemeProj A L) (A.baseChange L).toOver.hom A.toOver.hom
      (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  let e : (A.baseChange L).toOver ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj A.toOver :=
    eqToIso (baseChange_toOver A L)
  refine (IsPullback.of_hasPullback A.toOver.hom
    (Spec.map (CommRingCat.ofHom (algebraMap K L)))).of_iso
    ((Over.forget _).mapIso e.symm) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ (by simp) (by simp)
  · dsimp only [baseChangeSchemeProj, e, Functor.mapIso_hom, Over.forget_map, Iso.symm_hom,
      Iso.refl_hom, eqToIso.hom, eqToIso.inv]
    have hinv : (eqToHom (baseChange_toOver A L).symm).left ≫
        (eqToHom (baseChange_toOver A L)).left = 𝟙 _ := by
      rw [← Over.comp_left, eqToHom_trans, eqToHom_refl]; rfl
    rw [← Category.assoc, hinv]
    change pullback.fst _ _ ≫ 𝟙 _ = 𝟙 _ ≫ pullback.fst _ _
    rw [Category.comp_id, Category.id_comp]
  · dsimp only [Functor.mapIso_hom, Over.forget_map, Iso.symm_hom, Iso.refl_hom]
    rw [Category.comp_id]
    exact e.inv.w.symm

/-- Base-changing a homomorphism `f : A ⟶ B` commutes with `baseChangeSchemeProj`. -/
theorem toSchemeHom_baseChange_comp_baseChangeSchemeProj {A B : AbelianVariety K} (f : A ⟶ B)
    (L : Type u) [Field L] [Algebra K L] :
    Hom.toSchemeHom (Hom.baseChange f L) ≫ baseChangeSchemeProj B L =
      baseChangeSchemeProj A L ≫ Hom.toSchemeHom f := by
  rw [Hom.toSchemeHom_baseChange]
  dsimp only [baseChangeSchemeProj]
  simp only [Over.comp_left, Category.assoc]
  have hcancel : (eqToHom (baseChange_toOver B L).symm).left ≫
      (eqToHom (baseChange_toOver B L)).left = 𝟙 _ := by
    rw [← Over.comp_left, eqToHom_trans, eqToHom_refl]; rfl
  rw [reassoc_of% hcancel]
  exact congrArg ((eqToHom (baseChange_toOver A L)).left ≫ ·) (pullback.lift_fst _ _ _)

/-- For any abelian variety `A` over `K`, global sections satisfy `Γ(A, ⊤) ≅ K` via `appTop`. -/
theorem appTop_toOver_hom_bijective (A : AbelianVariety K) :
    Function.Bijective A.toOver.hom.appTop :=
  TauCeti.AlgebraicGeometry.appTop_bijective_of_section A.zeroSection_comp_toOver_hom

/-- Pullback of Picard classes on an abelian variety `A` along any field extension `K → L` is
injective. -/
theorem lineBundleClass_pullback_baseChangeSchemeProj_injective (A : AbelianVariety K)
    (L : Type u) [Field L] [Algebra K L] :
    Function.Injective (LineBundleClass.pullback (baseChangeSchemeProj A L)) := by
  let _ : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  let _ : (A.baseChange L).toScheme.Over (Spec (.of L)) := ⟨(A.baseChange L).toOver.hom⟩
  have _ : CompactSpace A.toScheme := QuasiCompact.compactSpace_of_compactSpace A.toOver.hom
  have _ : AlgebraicGeometry.IsNoetherian A.toScheme := ⟨⟩
  exact lineBundleClass_pullback_injective_of_fieldExtension (k := K) (L := L)
    (X := A.toScheme) (Y := (A.baseChange L).toScheme)
    (appTop_toOver_hom_bijective A) (isPullback_baseChangeSchemeProj A L)

private lemma pullback_baseChangeSchemeProj_mumfordCommutator {A B : AbelianVariety K}
    (L : Type u) [Field L] [Algebra K L] (M : LineBundleClass A.toScheme) (f g : B ⟶ A) :
    LineBundleClass.pullback (baseChangeSchemeProj B L) (mumfordCommutator M f g) =
      mumfordCommutator (LineBundleClass.pullback (baseChangeSchemeProj A L) M)
        (Hom.baseChange f L) (Hom.baseChange g L) := by
  rw [mumfordCommutator_def, mumfordCommutator_def, ← Hom.baseChange_mul,
    LineBundleClass.pullback_mul, LineBundleClass.pullback_mul,
    LineBundleClass.pullback_inv, LineBundleClass.pullback_inv,
    LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
    ← toSchemeHom_baseChange_comp_baseChangeSchemeProj (f * g) L,
    ← toSchemeHom_baseChange_comp_baseChangeSchemeProj f L,
    ← toSchemeHom_baseChange_comp_baseChangeSchemeProj g L,
    ← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp,
    ← LineBundleClass.pullback_comp]

/-- **Mumford's Theorem of the Cube over an arbitrary field**: every line-bundle class `L` on an
abelian variety `A` over an arbitrary ground field `K` satisfies `SatisfiesCubeIdentity A L`. -/
theorem satisfiesCubeIdentity (A : AbelianVariety K) (L : LineBundleClass A.toScheme) :
    SatisfiesCubeIdentity A L := by
  rw [satisfiesCubeIdentity_iff_mumfordCommutator_mul_left]
  intro B f₁ f₂ g
  let Ω := AlgebraicClosure K
  apply lineBundleClass_pullback_baseChangeSchemeProj_injective B Ω
  rw [LineBundleClass.pullback_mul, pullback_baseChangeSchemeProj_mumfordCommutator,
    pullback_baseChangeSchemeProj_mumfordCommutator,
    pullback_baseChangeSchemeProj_mumfordCommutator, Hom.baseChange_mul]
  exact (forall_satisfiesCubeIdentity_of_isAlgClosed (A.baseChange Ω)
    (LineBundleClass.pullback (baseChangeSchemeProj A Ω) L)).mumfordCommutator_mul_left
    (Hom.baseChange f₁ Ω) (Hom.baseChange f₂ Ω) (Hom.baseChange g Ω)

/-- Bi-multiplicativity in the left argument of `mumfordCommutator` holds unconditionally over
every ground field `K`. -/
theorem mumfordCommutator_mul_left {A B : AbelianVariety K} (L : LineBundleClass A.toScheme)
    (f₁ f₂ g : B ⟶ A) :
    mumfordCommutator L (f₁ * f₂) g = mumfordCommutator L f₁ g * mumfordCommutator L f₂ g :=
  (satisfiesCubeIdentity A L).mumfordCommutator_mul_left f₁ f₂ g

/-- Bi-multiplicativity in the right argument of `mumfordCommutator` holds unconditionally over
every ground field `K`. -/
theorem mumfordCommutator_mul_right {A B : AbelianVariety K} (L : LineBundleClass A.toScheme)
    (f g₁ g₂ : B ⟶ A) :
    mumfordCommutator L f (g₁ * g₂) = mumfordCommutator L f g₁ * mumfordCommutator L f g₂ := by
  calc mumfordCommutator L f (g₁ * g₂)
    _ = mumfordCommutator L (g₁ * g₂) f := mumfordCommutator_comm L f (g₁ * g₂)
    _ = mumfordCommutator L g₁ f * mumfordCommutator L g₂ f :=
        mumfordCommutator_mul_left L g₁ g₂ f
    _ = mumfordCommutator L f g₁ * mumfordCommutator L f g₂ := by
        rw [mumfordCommutator_comm L g₁ f, mumfordCommutator_comm L g₂ f]

/-- **Quadratic `[n]_A^* L` formula for symmetric line bundles**: for every symmetric line-bundle
class `L` on an abelian variety `A` over an arbitrary field `K` and every `n : ℤ`,
`[n]_A^* L = L ^ (n ^ 2)`. -/
theorem IsSymmetricLineBundle.pullback_mulBy_eq_zpow_sq {A : AbelianVariety K}
    {L : LineBundleClass A.toScheme} (hsym : IsSymmetricLineBundle A L) (n : ℤ) :
    LineBundleClass.pullback (Hom.toSchemeHom (mulBy A n)) L = L ^ (n ^ 2) :=
  (satisfiesCubeIdentity A L).pullback_mulBy_of_isSymmetricLineBundle hsym n

/-- For every line-bundle class `L` on `A`, the antisymmetrization `L * ([-1]_A^* L)⁻¹` is
primitive (`IsPrimitiveLineBundle`). -/
theorem isPrimitiveLineBundle_mul_inv_pullback_neg_one (A : AbelianVariety K)
    (L : LineBundleClass A.toScheme) :
    IsPrimitiveLineBundle A
      (L * (LineBundleClass.pullback (Hom.toSchemeHom (mulBy A (-1))) L)⁻¹) :=
  (satisfiesCubeIdentity A L).isPrimitiveLineBundle_mul_inv_pullback_neg_one

/-- Unconditional existence of a finite field extension `L / K` admitting a line-bundle class on
`A.baseChange L` that is both very ample over `L` and symmetric. -/
theorem exists_finiteExtension_veryAmple_symmetric_unconditional (A : AbelianVariety K) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Module.Finite K L)
      (M : LineBundleClass (A.baseChange L).toScheme),
      M.IsVeryAmpleOver L ∧ IsSymmetricLineBundle (A.baseChange L) M :=
  exists_finiteExtension_veryAmple_symmetric A
    (fun L _ _ M ↦ satisfiesCubeIdentity (A.baseChange L) M)

end UnconditionalCubeTheorem

/-! ### 3. Algebraically Trivial Picard Functor, Dual Abelian Variety & Mumford Homomorphism -/

section DualAbelianAndPoincare

variable {K : Type u} [Field K]

private lemma commGrpCat_iso_hom_injective {G H : CommGrpCat.{u + 1}} (e : G ≅ H) :
    Function.Injective e.hom.hom := fun x y hxy ↦ by
  have h1 := congrArg e.inv.hom hxy
  simpa using h1

/-- The relative Picard group presheaf `Pic_{A/K}` of an abelian variety `A` over `K`. -/
noncomputable abbrev relativePicard (A : AbelianVariety K) :
    (Over (Spec (.of K)))ᵒᵖ ⥤ CommGrpCat.{u + 1} :=
  TauCeti.AlgebraicGeometry.relativePicardPresheaf A.toOver.hom

/-- The rigidified Picard group presheaf `Pic_{(A, 0_A)/K}` of an abelian variety `A` over `K`,
rigidified along `A.zeroSection`. -/
noncomputable abbrev rigidifiedPicard (A : AbelianVariety K) :
    (Over (Spec (.of K)))ᵒᵖ ⥤ CommGrpCat.{u + 1} :=
  TauCeti.AlgebraicGeometry.rigidifiedPicardFunctor
    A.toOver.hom A.zeroSection A.zeroSection_comp_toOver_hom

/-- Canonical isomorphism `rigidifiedPicard A ≅ relativePicard A` induced by `A.zeroSection`. -/
noncomputable abbrev rigidifiedPicardIsoRelative (A : AbelianVariety K) :
    rigidifiedPicard A ≅ relativePicard A :=
  TauCeti.AlgebraicGeometry.rigidifiedPicardFunctorIso
    A.toOver.hom A.zeroSection A.zeroSection_comp_toOver_hom

private noncomputable def baseChangeHom {A B : AbelianVariety K} (f : A ⟶ B)
    (T : Over (Spec (.of K))) :
    pullback T.hom A.toOver.hom ⟶ pullback T.hom B.toOver.hom :=
  pullback.map T.hom A.toOver.hom T.hom B.toOver.hom (𝟙 T.left) (Hom.toSchemeHom f)
    (𝟙 (Spec (.of K))) (by simp) (by simp)

private lemma baseChangeHom_fst {A B : AbelianVariety K} (f : A ⟶ B) (T : Over (Spec (.of K))) :
    baseChangeHom f T ≫ pullback.fst T.hom B.toOver.hom = pullback.fst T.hom A.toOver.hom := by
  simp [baseChangeHom]

private lemma baseChangeHom_id (A : AbelianVariety K) (T : Over (Spec (.of K))) :
    baseChangeHom (𝟙 A) T = 𝟙 (pullback T.hom A.toOver.hom) := by
  apply pullback.hom_ext <;> simp [baseChangeHom]

private lemma baseChangeHom_comp {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C)
    (T : Over (Spec (.of K))) :
    baseChangeHom (f ≫ g) T = baseChangeHom f T ≫ baseChangeHom g T := by
  apply pullback.hom_ext <;> simp [baseChangeHom]

private lemma range_fst_le_comap_baseChangeHom {A B : AbelianVariety K} (f : A ⟶ B)
    (T : Over (Spec (.of K))) :
    (LineBundleClass.pullbackHom (pullback.fst T.hom B.toOver.hom)).range ≤
      (LineBundleClass.pullbackHom (pullback.fst T.hom A.toOver.hom)).range.comap
        (LineBundleClass.pullbackHom (baseChangeHom f T)) := by
  rintro _ ⟨c, rfl⟩
  refine ⟨c, ?_⟩
  simp only [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp, baseChangeHom_fst]

private noncomputable def relativePicardMapHom {A B : AbelianVariety K} (f : A ⟶ B)
    (T : Over (Spec (.of K))) :
    (LineBundleClass (pullback T.hom B.toOver.hom) ⧸
      (LineBundleClass.pullbackHom (pullback.fst T.hom B.toOver.hom)).range) →*
    (LineBundleClass (pullback T.hom A.toOver.hom) ⧸
      (LineBundleClass.pullbackHom (pullback.fst T.hom A.toOver.hom)).range) :=
  QuotientGroup.map _ _ (LineBundleClass.pullbackHom (baseChangeHom f T))
    (range_fst_le_comap_baseChangeHom f T)

/-- Contravariant functoriality of `relativePicard` along a homomorphism `f : A ⟶ B`. -/
noncomputable def Hom.relativePicardMap {A B : AbelianVariety K} (f : A ⟶ B) :
    relativePicard B ⟶ relativePicard A where
  app T := CommGrpCat.ofHom (relativePicardMapHom f T.unop)
  naturality {T T'} φ := by
    ext x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    change relativePicardMapHom f T'.unop ((relativePicard B).map φ (QuotientGroup.mk a)) =
      (relativePicard A).map φ (relativePicardMapHom f T.unop (QuotientGroup.mk a))
    rw [TauCeti.AlgebraicGeometry.relativePicardPresheaf_map_mk,
      relativePicardMapHom, QuotientGroup.map_mk, relativePicardMapHom, QuotientGroup.map_mk,
      TauCeti.AlgebraicGeometry.relativePicardPresheaf_map_mk]
    simp only [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp]
    congr 2
    apply pullback.hom_ext <;> simp [baseChangeHom]

private lemma relativePicardMap_app_mk {A B : AbelianVariety K} (f : A ⟶ B)
    (T : (Over (Spec (.of K)))ᵒᵖ) (a : LineBundleClass (pullback T.unop.hom B.toOver.hom)) :
    (Hom.relativePicardMap f).app T (QuotientGroup.mk a) =
      (QuotientGroup.mk (LineBundleClass.pullback (baseChangeHom f T.unop) a) :
        (relativePicard A).obj T) :=
  (QuotientGroup.map_mk _ _ _ (range_fst_le_comap_baseChangeHom f T.unop) a).trans
    (by rw [LineBundleClass.pullbackHom_apply])

@[simp]
theorem Hom.relativePicardMap_id (A : AbelianVariety K) :
    Hom.relativePicardMap (𝟙 A) = 𝟙 (relativePicard A) := by
  ext T x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  change (Hom.relativePicardMap (𝟙 A)).app T (QuotientGroup.mk a) = QuotientGroup.mk a
  rw [relativePicardMap_app_mk, baseChangeHom_id, LineBundleClass.pullback_id]

@[simp]
theorem Hom.relativePicardMap_comp {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C) :
    Hom.relativePicardMap (f ≫ g) = Hom.relativePicardMap g ≫ Hom.relativePicardMap f := by
  ext T x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  change (Hom.relativePicardMap (f ≫ g)).app T (QuotientGroup.mk a) =
    (Hom.relativePicardMap f).app T ((Hom.relativePicardMap g).app T (QuotientGroup.mk a))
  rw [relativePicardMap_app_mk, relativePicardMap_app_mk, relativePicardMap_app_mk,
    baseChangeHom_comp, LineBundleClass.pullback_comp]

@[simp]
theorem Hom.relativePicardMap_one_app (A B : AbelianVariety K) (T : (Over (Spec (.of K)))ᵒᵖ)
    (x : (relativePicard B).obj T) :
    (Hom.relativePicardMap (1 : A ⟶ B)).app T x = 1 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  rw [relativePicardMap_app_mk]
  have hfac : baseChangeHom (1 : A ⟶ B) T.unop =
      pullback.fst T.unop.hom A.toOver.hom ≫
        TauCeti.AlgebraicGeometry.baseChangeSection
          B.toOver.hom B.zeroSection B.zeroSection_comp_toOver_hom T.unop := by
    apply pullback.hom_ext
    · simp [baseChangeHom, TauCeti.AlgebraicGeometry.baseChangeSection_fst]
    · simp [baseChangeHom, TauCeti.AlgebraicGeometry.baseChangeSection_snd, Hom.toSchemeHom_one,
        pullback.condition_assoc]
  exact (QuotientGroup.eq_one_iff (LineBundleClass.pullback (baseChangeHom (1 : A ⟶ B) T.unop)
    a)).mpr ⟨LineBundleClass.pullback
      (TauCeti.AlgebraicGeometry.baseChangeSection
        B.toOver.hom B.zeroSection B.zeroSection_comp_toOver_hom T.unop) a, by
    simp only [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp, ← hfac]⟩

/-- Contravariant functoriality of `rigidifiedPicard` along a homomorphism `f : A ⟶ B`, compatible
with `rigidifiedPicardIsoRelative`. -/
noncomputable def Hom.rigidifiedPicardMap {A B : AbelianVariety K} (f : A ⟶ B) :
    rigidifiedPicard B ⟶ rigidifiedPicard A :=
  (rigidifiedPicardIsoRelative B).hom ≫ Hom.relativePicardMap f ≫
    (rigidifiedPicardIsoRelative A).inv

@[simp]
theorem Hom.rigidifiedPicardMap_id (A : AbelianVariety K) :
    Hom.rigidifiedPicardMap (𝟙 A) = 𝟙 (rigidifiedPicard A) := by
  rw [Hom.rigidifiedPicardMap, Hom.relativePicardMap_id, Category.id_comp, Iso.hom_inv_id]

@[simp]
theorem Hom.rigidifiedPicardMap_comp {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C) :
    Hom.rigidifiedPicardMap (f ≫ g) = Hom.rigidifiedPicardMap g ≫ Hom.rigidifiedPicardMap f := by
  simp only [Hom.rigidifiedPicardMap, Hom.relativePicardMap_comp, Category.assoc,
    Iso.inv_hom_id_assoc]

@[simp]
theorem Hom.rigidifiedPicardMap_one_app (A B : AbelianVariety K) (T : (Over (Spec (.of K)))ᵒᵖ)
    (x : (rigidifiedPicard B).obj T) :
    (Hom.rigidifiedPicardMap (1 : A ⟶ B)).app T x = 1 := by
  change (rigidifiedPicardIsoRelative A).inv.app T
    ((Hom.relativePicardMap (1 : A ⟶ B)).app T ((rigidifiedPicardIsoRelative B).hom.app T x)) = 1
  rw [Hom.relativePicardMap_one_app, map_one]

/-- The Mumford square-defect natural transformation
`m_A^* * (p₁^* * p₂^*)⁻¹ : rigidifiedPicard A ⟶ rigidifiedPicard (A.prod A)` whose kernel defines
the algebraically trivial Picard presheaf `picZeroFunctor A`. -/
noncomputable def mumfordSquareNatTrans (A : AbelianVariety K) :
    rigidifiedPicard A ⟶ rigidifiedPicard (A.prod A) where
  app T := ConcreteCategory.ofHom (C := CommGrpCat)
    (((Hom.rigidifiedPicardMap (mulHom A)).app T).hom *
      (((Hom.rigidifiedPicardMap (AbelianVariety.prod.fst A A)).app T).hom *
        ((Hom.rigidifiedPicardMap (AbelianVariety.prod.snd A A)).app T).hom)⁻¹)
  naturality {T T'} φ := by
    ext a
    have h₁ := congrArg (fun f ↦ f a) ((Hom.rigidifiedPicardMap (mulHom A)).naturality φ)
    have h₂ := congrArg (fun f ↦ f a)
      ((Hom.rigidifiedPicardMap (AbelianVariety.prod.fst A A)).naturality φ)
    have h₃ := congrArg (fun f ↦ f a)
      ((Hom.rigidifiedPicardMap (AbelianVariety.prod.snd A A)).naturality φ)
    change ((Hom.rigidifiedPicardMap (mulHom A)).app T' ((rigidifiedPicard A).map φ a)) *
        (((Hom.rigidifiedPicardMap (AbelianVariety.prod.fst A A)).app T'
            ((rigidifiedPicard A).map φ a)) *
          ((Hom.rigidifiedPicardMap (AbelianVariety.prod.snd A A)).app T'
            ((rigidifiedPicard A).map φ a)))⁻¹ =
      (rigidifiedPicard (A.prod A)).map φ
        (((Hom.rigidifiedPicardMap (mulHom A)).app T a) *
          (((Hom.rigidifiedPicardMap (AbelianVariety.prod.fst A A)).app T a) *
            ((Hom.rigidifiedPicardMap (AbelianVariety.prod.snd A A)).app T a))⁻¹)
    rw [map_mul ((rigidifiedPicard (A.prod A)).map φ).hom,
      map_inv ((rigidifiedPicard (A.prod A)).map φ).hom,
      map_mul ((rigidifiedPicard (A.prod A)).map φ).hom]
    exact congrArg₂ (· * ·) h₁ (congrArg Inv.inv (congrArg₂ (· * ·) h₂ h₃))

/-- The subgroup `Pic⁰_{(A, 0_A)/K}(T) ≤ Pic_{(A, 0_A)/K}(T)` of fibrewise primitive (algebraically
trivial) rigidified line-bundle classes on `T ×_K A`. -/
@[expose]
noncomputable def picZeroSubgroup (A : AbelianVariety K) (T : (Over (Spec (.of K)))ᵒᵖ) :
    Subgroup ((rigidifiedPicard A).obj T) :=
  ((mumfordSquareNatTrans A).app T).hom.ker

/-- Membership in `picZeroSubgroup A T` in terms of `Hom.rigidifiedPicardMap`. -/
theorem mem_picZeroSubgroup_iff {A : AbelianVariety K} {T : (Over (Spec (.of K)))ᵒᵖ}
    {a : (rigidifiedPicard A).obj T} :
    a ∈ picZeroSubgroup A T ↔
      (Hom.rigidifiedPicardMap (mulHom A)).app T a =
        (Hom.rigidifiedPicardMap (AbelianVariety.prod.fst A A)).app T a *
          (Hom.rigidifiedPicardMap (AbelianVariety.prod.snd A A)).app T a :=
  mul_inv_eq_one

/-- Membership in `picZeroSubgroup A T` via `Hom.relativePicardMap`. -/
theorem mem_picZeroSubgroup_iff_relative {A : AbelianVariety K} {T : (Over (Spec (.of K)))ᵒᵖ}
    {a : (rigidifiedPicard A).obj T} :
    a ∈ picZeroSubgroup A T ↔
      (Hom.relativePicardMap (mulHom A)).app T ((rigidifiedPicardIsoRelative A).hom.app T a) =
        (Hom.relativePicardMap (AbelianVariety.prod.fst A A)).app T
            ((rigidifiedPicardIsoRelative A).hom.app T a) *
          (Hom.relativePicardMap (AbelianVariety.prod.snd A A)).app T
            ((rigidifiedPicardIsoRelative A).hom.app T a) := by
  rw [mem_picZeroSubgroup_iff]
  let eIso := (rigidifiedPicardIsoRelative (A.prod A)).app T
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have he := congrArg eIso.hom.hom h
    simpa [eIso, Hom.rigidifiedPicardMap, map_mul] using he
  · apply commGrpCat_iso_hom_injective eIso
    simpa [eIso, Hom.rigidifiedPicardMap, map_mul] using h

/-- Base change preserves membership in `picZeroSubgroup A`. -/
theorem picZeroSubgroup_map_mem {A : AbelianVariety K} {T T' : (Over (Spec (.of K)))ᵒᵖ}
    (φ : T ⟶ T') {a : (rigidifiedPicard A).obj T} (ha : a ∈ picZeroSubgroup A T) :
    (rigidifiedPicard A).map φ a ∈ picZeroSubgroup A T' := by
  change (mumfordSquareNatTrans A).app T' ((rigidifiedPicard A).map φ a) = 1
  have hnat := congrArg (fun f ↦ f a) ((mumfordSquareNatTrans A).naturality φ)
  change (mumfordSquareNatTrans A).app T' ((rigidifiedPicard A).map φ a) =
    (rigidifiedPicard (A.prod A)).map φ ((mumfordSquareNatTrans A).app T a) at hnat
  rw [hnat, show (mumfordSquareNatTrans A).app T a = 1 from ha, map_one]

/-- **The algebraically trivial Picard functor `Pic⁰_{(A, 0_A)/K}`** of an abelian variety `A` over
an arbitrary field `K`, valued in `CommGrpCat.{u + 1}`. -/
@[expose]
noncomputable def picZeroFunctor (A : AbelianVariety K) :
    (Over (Spec (.of K)))ᵒᵖ ⥤ CommGrpCat.{u + 1} where
  obj T := CommGrpCat.of (picZeroSubgroup A T)
  map φ := CommGrpCat.ofHom
    { toFun := fun a ↦ ⟨(rigidifiedPicard A).map φ a.val, picZeroSubgroup_map_mem φ a.prop⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ a.val b.val) }
  map_id T := by ext a; exact congrArg (fun f ↦ f a.val) ((rigidifiedPicard A).map_id T)
  map_comp φ ψ := by ext a; exact congrArg (fun f ↦ f a.val) ((rigidifiedPicard A).map_comp φ ψ)

/-- Subfunctor inclusion `Pic⁰_{(A, 0_A)/K} ⟶ Pic_{(A, 0_A)/K}`. -/
@[expose]
noncomputable def picZeroFunctorι (A : AbelianVariety K) :
    picZeroFunctor A ⟶ rigidifiedPicard A where
  app T := CommGrpCat.ofHom (picZeroSubgroup A T).subtype

@[simp]
theorem picZeroFunctorι_app_coe {A : AbelianVariety K} (T : (Over (Spec (.of K)))ᵒᵖ)
    (a : (picZeroFunctor A).obj T) :
    ((picZeroFunctorι A).app T) a = a.val := by rfl

theorem picZeroFunctorι_app_injective (A : AbelianVariety K) (T : (Over (Spec (.of K)))ᵒᵖ) :
    Function.Injective ((picZeroFunctorι A).app T) :=
  Subtype.val_injective

/-- Contravariant functoriality `picZeroFunctor B ⟶ picZeroFunctor A` induced by any homomorphism
`f : A ⟶ B` of abelian varieties over `K`. -/
noncomputable def Hom.picZeroMap {A B : AbelianVariety K} (f : A ⟶ B) :
    picZeroFunctor B ⟶ picZeroFunctor A where
  app T := CommGrpCat.ofHom
    { toFun := fun b ↦ ⟨(Hom.rigidifiedPicardMap f).app T b.val, by
        rw [mem_picZeroSubgroup_iff]
        have hb := (mem_picZeroSubgroup_iff).mp b.prop
        have hmul : prod.map f f ≫ mulHom B = mulHom A ≫ f := by
          rw [mulHom_def, mulHom_def, Hom.comp_mul, Hom.mul_comp, prod.map_fst, prod.map_snd]
        have h₁ : (Hom.rigidifiedPicardMap (mulHom A)).app T
            ((Hom.rigidifiedPicardMap f).app T b.val) =
            (Hom.rigidifiedPicardMap (prod.map f f)).app T
              ((Hom.rigidifiedPicardMap (mulHom B)).app T b.val) := by
          have heq : Hom.rigidifiedPicardMap f ≫ Hom.rigidifiedPicardMap (mulHom A) =
              Hom.rigidifiedPicardMap (mulHom B) ≫ Hom.rigidifiedPicardMap (prod.map f f) := by
            rw [← Hom.rigidifiedPicardMap_comp, ← Hom.rigidifiedPicardMap_comp, hmul]
          exact congrArg (fun t ↦ t.app T b.val) heq
        have h₂ : (Hom.rigidifiedPicardMap (AbelianVariety.prod.fst A A)).app T
            ((Hom.rigidifiedPicardMap f).app T b.val) =
            (Hom.rigidifiedPicardMap (prod.map f f)).app T
              ((Hom.rigidifiedPicardMap (AbelianVariety.prod.fst B B)).app T b.val) := by
          have heq :
              Hom.rigidifiedPicardMap f ≫ Hom.rigidifiedPicardMap (AbelianVariety.prod.fst A A) =
              Hom.rigidifiedPicardMap (AbelianVariety.prod.fst B B) ≫
                Hom.rigidifiedPicardMap (prod.map f f) := by
            rw [← Hom.rigidifiedPicardMap_comp, ← Hom.rigidifiedPicardMap_comp, prod.map_fst]
          exact congrArg (fun t ↦ t.app T b.val) heq
        have h₃ : (Hom.rigidifiedPicardMap (AbelianVariety.prod.snd A A)).app T
            ((Hom.rigidifiedPicardMap f).app T b.val) =
            (Hom.rigidifiedPicardMap (prod.map f f)).app T
              ((Hom.rigidifiedPicardMap (AbelianVariety.prod.snd B B)).app T b.val) := by
          have heq :
              Hom.rigidifiedPicardMap f ≫ Hom.rigidifiedPicardMap (AbelianVariety.prod.snd A A) =
              Hom.rigidifiedPicardMap (AbelianVariety.prod.snd B B) ≫
                Hom.rigidifiedPicardMap (prod.map f f) := by
            rw [← Hom.rigidifiedPicardMap_comp, ← Hom.rigidifiedPicardMap_comp, prod.map_snd]
          exact congrArg (fun t ↦ t.app T b.val) heq
        rw [h₁, hb, map_mul, h₂, h₃]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.val y.val) }
  naturality {T T'} φ := by
    ext b
    exact Subtype.ext (congrArg (fun g ↦ g b.val) ((Hom.rigidifiedPicardMap f).naturality φ))

@[simp]
theorem Hom.picZeroMap_id (A : AbelianVariety K) :
    Hom.picZeroMap (𝟙 A) = 𝟙 (picZeroFunctor A) := by
  ext T a
  exact Subtype.ext (congrArg (fun t ↦ t.app T a.val) (Hom.rigidifiedPicardMap_id A))

@[simp]
theorem Hom.picZeroMap_comp {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C) :
    Hom.picZeroMap (f ≫ g) = Hom.picZeroMap g ≫ Hom.picZeroMap f := by
  ext T a
  exact Subtype.ext (congrArg (fun t ↦ t.app T a.val) (Hom.rigidifiedPicardMap_comp f g))

@[simp]
theorem Hom.picZeroMap_one_app (A B : AbelianVariety K) (T : (Over (Spec (.of K)))ᵒᵖ)
    (x : (picZeroFunctor B).obj T) :
    (Hom.picZeroMap (1 : A ⟶ B)).app T x = 1 := by
  apply Subtype.ext
  exact Hom.rigidifiedPicardMap_one_app A B T x.val

@[simp]
theorem Hom.picZeroMap_mul_app {A B : AbelianVariety K} (f g : A ⟶ B)
    (T : (Over (Spec (.of K)))ᵒᵖ) (b : (picZeroFunctor B).obj T) :
    (Hom.picZeroMap (f * g)).app T b =
      (Hom.picZeroMap f).app T b * (Hom.picZeroMap g).app T b := by
  apply picZeroFunctorι_app_injective A T
  rw [show ((picZeroFunctorι A).app T) ((Hom.picZeroMap f).app T b * (Hom.picZeroMap g).app T b) =
      ((picZeroFunctorι A).app T) ((Hom.picZeroMap f).app T b) *
        ((picZeroFunctorι A).app T) ((Hom.picZeroMap g).app T b) from
      map_mul ((picZeroFunctorι A).app T).hom _ _]
  change (Hom.rigidifiedPicardMap (f * g)).app T b.val =
    (Hom.rigidifiedPicardMap f).app T b.val * (Hom.rigidifiedPicardMap g).app T b.val
  have hfg : f * g = AbelianVariety.prod.lift f g ≫ mulHom B := by
    rw [mulHom_def, Hom.comp_mul, AbelianVariety.prod.lift_fst, AbelianVariety.prod.lift_snd]
  have hb : (Hom.rigidifiedPicardMap (mulHom B)).app T b.val =
      (Hom.rigidifiedPicardMap (AbelianVariety.prod.fst B B)).app T b.val *
        (Hom.rigidifiedPicardMap (AbelianVariety.prod.snd B B)).app T b.val :=
    (mem_picZeroSubgroup_iff).mp b.prop
  have hcomp : ∀ h : B.prod B ⟶ B,
      (Hom.rigidifiedPicardMap (AbelianVariety.prod.lift f g ≫ h)).app T b.val =
        (Hom.rigidifiedPicardMap (AbelianVariety.prod.lift f g)).app T
          ((Hom.rigidifiedPicardMap h).app T b.val) := fun h ↦
    congrArg (fun t ↦ t.app T b.val)
      (Hom.rigidifiedPicardMap_comp (AbelianVariety.prod.lift f g) h)
  rw [hfg, hcomp (mulHom B), hb,
    map_mul ((Hom.rigidifiedPicardMap (AbelianVariety.prod.lift f g)).app T).hom,
    ← hcomp (AbelianVariety.prod.fst B B), ← hcomp (AbelianVariety.prod.snd B B),
    AbelianVariety.prod.lift_fst, AbelianVariety.prod.lift_snd]

private lemma toSchemeHom_prod_lift {A B C : AbelianVariety K} (f : C ⟶ A) (g : C ⟶ B) :
    Hom.toSchemeHom (AbelianVariety.prod.lift f g) =
      pullback.lift (Hom.toSchemeHom f) (Hom.toSchemeHom g) (by simp) ≫
        eqToHom (prod_toScheme A B).symm := by
  have h1 := congrArg Over.Hom.left (AbelianVariety.prod.toOverHom_lift f g)
  rw [Hom.toSchemeHom, h1, Over.comp_left]
  refine congrArg₂ (· ≫ ·) ?_ (by simp)
  apply pullback.hom_ext <;> simp

/-- **Universal Mumford section** in `(picZeroFunctor A).obj (op A.toOver)` attached to an arbitrary
line-bundle class `L : LineBundleClass A.toScheme` via the Mumford commutator `Λ_L(p₁, p₂)` and the
unconditional Theorem of the Cube (`satisfiesCubeIdentity`). -/
noncomputable def mumfordPicZeroSection (A : AbelianVariety K)
    (L : LineBundleClass A.toScheme) : (picZeroFunctor A).obj (op A.toOver) :=
  let Λ : LineBundleClass (pullback A.toOver.hom A.toOver.hom) :=
    LineBundleClass.pullback (eqToHom (prod_toScheme A A).symm)
      (mumfordCommutator L (AbelianVariety.prod.fst A A) (AbelianVariety.prod.snd A A))
  let qΛ : (relativePicard A).obj (op A.toOver) := QuotientGroup.mk Λ
  let rΛ : (rigidifiedPicard A).obj (op A.toOver) :=
    (rigidifiedPicardIsoRelative A).inv.app (op A.toOver) qΛ
  ⟨rΛ, by
    rw [mem_picZeroSubgroup_iff_relative]
    have hinv : (rigidifiedPicardIsoRelative A).hom.app (op A.toOver) rΛ = qΛ :=
      congrArg (fun f ↦ f qΛ) ((rigidifiedPicardIsoRelative A).inv_hom_id_app (op A.toOver))
    rw [hinv]
    have hpull : ∀ φ : A.prod A ⟶ A,
        LineBundleClass.pullback (baseChangeHom φ A.toOver) Λ =
          LineBundleClass.pullback (eqToHom (prod_toScheme A (A.prod A)).symm)
            (mumfordCommutator L (AbelianVariety.prod.fst A (A.prod A))
              (AbelianVariety.prod.snd A (A.prod A) ≫ φ)) := by
      intro φ
      dsimp only [Λ]
      rw [LineBundleClass.pullback_comp]
      have hcomm := pullback_mumfordCommutator
        (AbelianVariety.prod.lift (AbelianVariety.prod.fst A (A.prod A))
          (AbelianVariety.prod.snd A (A.prod A) ≫ φ)) L
        (AbelianVariety.prod.fst A A) (AbelianVariety.prod.snd A A)
      simp only [AbelianVariety.prod.lift_fst, AbelianVariety.prod.lift_snd] at hcomm
      rw [← hcomm, LineBundleClass.pullback_comp]
      congr 1
      have hp1 : Hom.toSchemeHom (AbelianVariety.prod.fst A (A.prod A)) =
          eqToHom (prod_toScheme A (A.prod A)) ≫
            pullback.fst A.toOver.hom (A.prod A).toOver.hom := by
        simp [Hom.toSchemeHom, AbelianVariety.prod.toOverHom_fst, Over.fst_left]
      have hp2 : Hom.toSchemeHom (AbelianVariety.prod.snd A (A.prod A)) =
          eqToHom (prod_toScheme A (A.prod A)) ≫
            pullback.snd A.toOver.hom (A.prod A).toOver.hom := by
        simp [Hom.toSchemeHom, AbelianVariety.prod.toOverHom_snd, Over.snd_left]
      rw [toSchemeHom_prod_lift, ← cancel_mono (eqToHom (prod_toScheme A A))]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      symm
      apply pullback.hom_ext <;> simp [baseChangeHom, hp1, hp2]
    have hprod : LineBundleClass.pullback (baseChangeHom (mulHom A) A.toOver) Λ =
        LineBundleClass.pullback (baseChangeHom (AbelianVariety.prod.fst A A) A.toOver) Λ *
          LineBundleClass.pullback (baseChangeHom (AbelianVariety.prod.snd A A) A.toOver) Λ := by
      rw [hpull (mulHom A), hpull (AbelianVariety.prod.fst A A),
        hpull (AbelianVariety.prod.snd A A),
        ← LineBundleClass.pullback_mul, mulHom_def, Hom.comp_mul, mumfordCommutator_mul_right]
    dsimp only [qΛ]
    rw [relativePicardMap_app_mk, relativePicardMap_app_mk, relativePicardMap_app_mk]
    exact (congrArg (QuotientGroup.mk'
      ((LineBundleClass.pullbackHom (pullback.fst A.toOver.hom (A.prod A).toOver.hom)).range))
      hprod).trans (map_mul _ _ _)⟩

private lemma rigidifiedPicardIsoRelative_mumfordPicZeroSection (A : AbelianVariety K)
    (L : LineBundleClass A.toScheme) :
    ((rigidifiedPicardIsoRelative A).hom.app (op A.toOver)).hom (mumfordPicZeroSection A L).val =
      (QuotientGroup.mk
        (LineBundleClass.pullback (eqToHom (prod_toScheme A A).symm)
          (mumfordCommutator L (AbelianVariety.prod.fst A A) (AbelianVariety.prod.snd A A))) :
        (relativePicard A).obj (op A.toOver)) := by
  let q : (relativePicard A).obj (op A.toOver) :=
    QuotientGroup.mk
      (LineBundleClass.pullback (eqToHom (prod_toScheme A A).symm)
        (mumfordCommutator L (AbelianVariety.prod.fst A A) (AbelianVariety.prod.snd A A)))
  exact congrArg (fun f ↦ f q) ((rigidifiedPicardIsoRelative A).inv_hom_id_app (op A.toOver))

/-- **Universal property of a dual abelian variety**: an abelian variety `Ad` over `K` equipped
with a representation `e : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver` is a
**dual abelian variety** of `A` if `e.homEquiv` respects the group-scheme multiplication on `Ad`
for every `K`-scheme `T`. -/
structure IsDualAbelianVariety (A Ad : AbelianVariety K)
    (e : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver) : Prop where
  /-- Pointwise compatibility of `e.homEquiv` with the group law on `Ad`. -/
  homEquiv_mul : ∀ {T : Over (Spec (.of K))} (φ ψ : T ⟶ Ad.toOver),
    e.homEquiv (φ * ψ) = e.homEquiv φ * e.homEquiv ψ

namespace IsDualAbelianVariety

variable {A Ad Ad' B Bd C Cd : AbelianVariety K}
  {e : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
  {e' : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad'.toOver}
  {eB : (picZeroFunctor B ⋙ forget CommGrpCat).RepresentableBy Bd.toOver}
  {eC : (picZeroFunctor C ⋙ forget CommGrpCat).RepresentableBy Cd.toOver}

/-- For a dual abelian variety `(Ad, e)`, `e.homEquiv` upgrades to a group isomorphism
`(T ⟶ Ad.toOver) ≃* (picZeroFunctor A).obj (op T)` on every `K`-scheme `T`. -/
noncomputable def homMulEquiv (h : IsDualAbelianVariety A Ad e) (T : Over (Spec (.of K))) :
    (T ⟶ Ad.toOver) ≃* (picZeroFunctor A).obj (op T) where
  toEquiv := e.homEquiv
  map_mul' := h.homEquiv_mul

@[simp, grind =]
theorem homMulEquiv_apply (h : IsDualAbelianVariety A Ad e) (T : Over (Spec (.of K)))
    (φ : T ⟶ Ad.toOver) : h.homMulEquiv T φ = e.homEquiv φ := by rfl

@[grind =]
theorem homEquiv_one (h : IsDualAbelianVariety A Ad e) (T : Over (Spec (.of K))) :
    e.homEquiv (1 : T ⟶ Ad.toOver) = 1 :=
  map_one (h.homMulEquiv T)

/-- `e.homEquiv` respects inversion in `T ⟶ Ad.toOver`. -/
@[grind =]
theorem homEquiv_inv (h : IsDualAbelianVariety A Ad e) {T : Over (Spec (.of K))}
    (φ : T ⟶ Ad.toOver) : e.homEquiv φ⁻¹ = (e.homEquiv φ)⁻¹ :=
  map_inv (h.homMulEquiv T) φ

/-- **Universal Poincaré section** in `Pic⁰_{(A, 0_A)/K}(Ad)` corresponding to `𝟙 Ad.toOver`. -/
noncomputable def poincareSection (_h : IsDualAbelianVariety A Ad e) :
    (picZeroFunctor A).obj (op Ad.toOver) :=
  e.homEquiv (𝟙 Ad.toOver)

theorem poincareSection_def (h : IsDualAbelianVariety A Ad e) :
    h.poincareSection = e.homEquiv (𝟙 Ad.toOver) := by rfl

/-- **Universal Poincaré rigidified class** on `Ad ×_K A` rigidified along `Ad × {0_A}`. -/
noncomputable def poincareClass (h : IsDualAbelianVariety A Ad e) :
    TauCeti.AlgebraicGeometry.RigidifiedLineBundleClass
      (TauCeti.AlgebraicGeometry.baseChangeSection
        A.toOver.hom A.zeroSection A.zeroSection_comp_toOver_hom Ad.toOver) :=
  h.poincareSection.val

/-- Definitional unfolding of `h.poincareClass`. -/
theorem poincareClass_def (h : IsDualAbelianVariety A Ad e) :
    h.poincareClass = (e.homEquiv (𝟙 Ad.toOver)).val := by rfl

/-- **Universal Poincaré rigidified line bundle** on `Ad ×_K A`. -/
noncomputable def poincareBundle (h : IsDualAbelianVariety A Ad e) :
    TauCeti.AlgebraicGeometry.RigidifiedLineBundle
      (TauCeti.AlgebraicGeometry.baseChangeSection
        A.toOver.hom A.zeroSection A.zeroSection_comp_toOver_hom Ad.toOver) :=
  (TauCeti.AlgebraicGeometry.RigidifiedLineBundleClass.mk_surjective h.poincareClass).choose

@[simp, grind =]
theorem mk_poincareBundle (h : IsDualAbelianVariety A Ad e) :
    TauCeti.AlgebraicGeometry.RigidifiedLineBundleClass.mk h.poincareBundle = h.poincareClass :=
  (TauCeti.AlgebraicGeometry.RigidifiedLineBundleClass.mk_surjective h.poincareClass).choose_spec

/-- Underlying `LineBundleClass` of the universal Poincaré bundle on `(Ad.prod A).toScheme`. -/
noncomputable def poincareLineBundleClass (h : IsDualAbelianVariety A Ad e) :
    TauCeti.AlgebraicGeometry.LineBundleClass (Ad.prod A).toScheme :=
  TauCeti.AlgebraicGeometry.LineBundleClass.pullback (eqToHom (prod_toScheme Ad A))
    (TauCeti.AlgebraicGeometry.RigidifiedLineBundleClass.toLineBundleClass h.poincareClass)

private lemma hom_one_unit_eq_eta (X : AbelianVariety K) :
    (1 : 𝟙_ (Over (Spec (.of K))) ⟶ X.toOver) = η[X.toOver] := by
  rw [CategoryTheory.Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]

private lemma homEquiv_eta (h : IsDualAbelianVariety A Ad e) :
    e.homEquiv η[Ad.toOver] = 1 := by
  rw [← hom_one_unit_eq_eta Ad, h.homEquiv_one]

/-- Canonical uniqueness of the dual abelian variety up to isomorphism of `AbelianVariety K`. -/
noncomputable def uniqueUpToIso (h : IsDualAbelianVariety A Ad e)
    (h' : IsDualAbelianVariety A Ad' e') : Ad ≅ Ad' := by
  let uIso : Ad.toOver ≅ Ad'.toOver := e.uniqueUpToIso e'
  have hu_one : η[Ad.toOver] ≫ uIso.hom = η[Ad'.toOver] := by
    apply e'.homEquiv.injective
    calc e'.homEquiv (η[Ad.toOver] ≫ uIso.hom)
      _ = (picZeroFunctor A).map η[Ad.toOver].op (e'.homEquiv uIso.hom) :=
          e'.homEquiv_comp η[Ad.toOver] uIso.hom
      _ = (picZeroFunctor A).map η[Ad.toOver].op (e.homEquiv (𝟙 Ad.toOver)) := by
          rw [CategoryTheory.homEquiv_uniqueUpToIso_hom (picZeroFunctor A) e e']
      _ = e.homEquiv (η[Ad.toOver] ≫ 𝟙 Ad.toOver) :=
          (e.homEquiv_comp η[Ad.toOver] (𝟙 Ad.toOver)).symm
      _ = e.homEquiv η[Ad.toOver] := by rw [Category.comp_id]
      _ = 1 := homEquiv_eta h
      _ = e'.homEquiv η[Ad'.toOver] := (homEquiv_eta h').symm
  have hinv_one : η[Ad'.toOver] ≫ uIso.inv = η[Ad.toOver] := by
    rw [← hu_one, Category.assoc, uIso.hom_inv_id, Category.comp_id]
  exact
    { hom := (Hom.equivPointed Ad Ad').symm ⟨uIso.hom, hu_one⟩
      inv := (Hom.equivPointed Ad' Ad).symm ⟨uIso.inv, hinv_one⟩
      hom_inv_id := by
        apply Hom.toOverHom_injective
        rw [Hom.toOverHom_comp, Hom.toOverHom_id,
          Hom.toOverHom_equivPointed_symm_apply, Hom.toOverHom_equivPointed_symm_apply]
        exact uIso.hom_inv_id
      inv_hom_id := by
        apply Hom.toOverHom_injective
        rw [Hom.toOverHom_comp, Hom.toOverHom_id,
          Hom.toOverHom_equivPointed_symm_apply, Hom.toOverHom_equivPointed_symm_apply]
        exact uIso.inv_hom_id }

/-- **Dual (transpose) homomorphism `dualHom : Bd ⟶ Ad`** induced by `f : A ⟶ B` via Yoneda on
`Hom.picZeroMap f : picZeroFunctor B ⟶ picZeroFunctor A`. -/
noncomputable def dualHom (hA : IsDualAbelianVariety A Ad e) (hB : IsDualAbelianVariety B Bd eB)
    (f : A ⟶ B) : Bd ⟶ Ad := by
  let s : (picZeroFunctor A).obj (op Bd.toOver) :=
    (Hom.picZeroMap f).app (op Bd.toOver) hB.poincareSection
  let u : Bd.toOver ⟶ Ad.toOver := e.homEquiv.symm s
  have hu_one : η[Bd.toOver] ≫ u = η[Ad.toOver] := by
    apply e.homEquiv.injective
    have hcompB : (picZeroFunctor B).map η[Bd.toOver].op (eB.homEquiv (𝟙 Bd.toOver)) = 1 := by
      calc (picZeroFunctor B).map η[Bd.toOver].op (eB.homEquiv (𝟙 Bd.toOver))
        _ = eB.homEquiv (η[Bd.toOver] ≫ 𝟙 Bd.toOver) :=
            (eB.homEquiv_comp η[Bd.toOver] (𝟙 Bd.toOver)).symm
        _ = eB.homEquiv η[Bd.toOver] := by rw [Category.comp_id]
        _ = 1 := homEquiv_eta hB
    calc e.homEquiv (η[Bd.toOver] ≫ u)
      _ = (picZeroFunctor A).map η[Bd.toOver].op (e.homEquiv u) := e.homEquiv_comp η[Bd.toOver] u
      _ = (picZeroFunctor A).map η[Bd.toOver].op s := by rw [e.homEquiv.apply_symm_apply s]
      _ = (Hom.picZeroMap f).app (op (𝟙_ (Over (Spec (.of K)))))
            ((picZeroFunctor B).map η[Bd.toOver].op hB.poincareSection) :=
          (congrArg (fun g ↦ g hB.poincareSection)
            ((Hom.picZeroMap f).naturality η[Bd.toOver].op)).symm
      _ = (Hom.picZeroMap f).app (op (𝟙_ (Over (Spec (.of K))))) 1 := by
          rw [poincareSection_def, hcompB]
      _ = 1 := map_one ((Hom.picZeroMap f).app (op (𝟙_ (Over (Spec (.of K)))))).hom
      _ = e.homEquiv η[Ad.toOver] := (homEquiv_eta hA).symm
  exact (Hom.equivPointed Bd Ad).symm ⟨u, hu_one⟩

/-- Yoneda characterization of `dualHom`: composing `φ : T ⟶ Bd.toOver` with `dualHom hA hB f`
applies `(Hom.picZeroMap f).app (op T)` to `eB.homEquiv φ`. -/
theorem homEquiv_comp_dualHom (hA : IsDualAbelianVariety A Ad e)
    (hB : IsDualAbelianVariety B Bd eB) (f : A ⟶ B) {T : Over (Spec (.of K))}
    (φ : T ⟶ Bd.toOver) :
    e.homEquiv (φ ≫ Hom.toOverHom (dualHom hA hB f)) =
      (Hom.picZeroMap f).app (op T) (eB.homEquiv φ) := by
  let u : Bd.toOver ⟶ Ad.toOver := Hom.toOverHom (dualHom hA hB f)
  have hu : e.homEquiv u = (Hom.picZeroMap f).app (op Bd.toOver) hB.poincareSection := by
    have hmk : u = e.homEquiv.symm ((Hom.picZeroMap f).app (op Bd.toOver) hB.poincareSection) := by
      simp [u, dualHom]
    rw [hmk]
    exact e.homEquiv.apply_symm_apply _
  have hcompB : (picZeroFunctor B).map φ.op (eB.homEquiv (𝟙 Bd.toOver)) = eB.homEquiv φ := by
    simpa [Category.comp_id] using (eB.homEquiv_comp φ (𝟙 Bd.toOver)).symm
  calc e.homEquiv (φ ≫ u)
    _ = (picZeroFunctor A).map φ.op (e.homEquiv u) := e.homEquiv_comp φ u
    _ = (picZeroFunctor A).map φ.op ((Hom.picZeroMap f).app (op Bd.toOver) hB.poincareSection) := by
        rw [hu]
    _ = (Hom.picZeroMap f).app (op T) ((picZeroFunctor B).map φ.op (eB.homEquiv (𝟙 Bd.toOver))) :=
        (congrArg (fun g ↦ g hB.poincareSection) ((Hom.picZeroMap f).naturality φ.op)).symm
    _ = (Hom.picZeroMap f).app (op T) (eB.homEquiv φ) := by rw [hcompB]

@[simp]
theorem dualHom_id (hA : IsDualAbelianVariety A Ad e) :
    dualHom hA hA (𝟙 A) = 𝟙 Ad := by
  apply Hom.toOverHom_injective
  apply e.homEquiv.injective
  have h1 := homEquiv_comp_dualHom hA hA (𝟙 A) (𝟙 Ad.toOver)
  rw [Category.id_comp, Hom.picZeroMap_id, NatTrans.id_app, CommGrpCat.id_apply,
    ← Hom.toOverHom_id] at h1
  exact h1

/-- Contravariant functoriality of `dualHom` with respect to composition `f ≫ g`. -/
theorem dualHom_comp (hA : IsDualAbelianVariety A Ad e) (hB : IsDualAbelianVariety B Bd eB)
    (hC : IsDualAbelianVariety C Cd eC) (f : A ⟶ B) (g : B ⟶ C) :
    dualHom hA hC (f ≫ g) = dualHom hB hC g ≫ dualHom hA hB f := by
  apply Hom.toOverHom_injective
  apply e.homEquiv.injective
  have hfg := homEquiv_comp_dualHom hA hC (f ≫ g) (𝟙 Cd.toOver)
  have hgf := homEquiv_comp_dualHom hA hB f (Hom.toOverHom (dualHom hB hC g))
  have hg := homEquiv_comp_dualHom hB hC g (𝟙 Cd.toOver)
  rw [Category.id_comp] at hfg hg
  rw [Hom.toOverHom_comp, hgf, hg, hfg, Hom.picZeroMap_comp]
  rfl

@[simp]
theorem dualHom_one (hA : IsDualAbelianVariety A Ad e) (hB : IsDualAbelianVariety B Bd eB) :
    dualHom hA hB (1 : A ⟶ B) = 1 := by
  apply Hom.toOverHom_injective
  apply e.homEquiv.injective
  have h1 := homEquiv_comp_dualHom hA hB (1 : A ⟶ B) (𝟙 Bd.toOver)
  rw [Category.id_comp, Hom.picZeroMap_one_app] at h1
  rw [h1, Hom.toOverHom_one, hA.homEquiv_one]

@[simp]
theorem dualHom_mul (hA : IsDualAbelianVariety A Ad e) (hB : IsDualAbelianVariety B Bd eB)
    (f g : A ⟶ B) :
    dualHom hA hB (f * g) = dualHom hA hB f * dualHom hA hB g := by
  apply Hom.toOverHom_injective
  apply e.homEquiv.injective
  have hfg := homEquiv_comp_dualHom hA hB (f * g) (𝟙 Bd.toOver)
  have hf := homEquiv_comp_dualHom hA hB f (𝟙 Bd.toOver)
  have hg := homEquiv_comp_dualHom hA hB g (𝟙 Bd.toOver)
  rw [Category.id_comp] at hfg hf hg
  rw [Hom.toOverHom_mul, hA.homEquiv_mul, hf, hg, hfg, Hom.picZeroMap_mul_app]

@[simp]
theorem dualHom_inv (hA : IsDualAbelianVariety A Ad e) (hB : IsDualAbelianVariety B Bd eB)
    (f : A ⟶ B) :
    dualHom hA hB f⁻¹ = (dualHom hA hB f)⁻¹ :=
  map_inv (MonoidHom.mk ⟨dualHom hA hB, dualHom_one hA hB⟩ (dualHom_mul hA hB)) f

@[simp]
theorem dualHom_zpow (hA : IsDualAbelianVariety A Ad e) (hB : IsDualAbelianVariety B Bd eB)
    (f : A ⟶ B) (n : ℤ) :
    dualHom hA hB (f ^ n) = (dualHom hA hB f) ^ n :=
  map_zpow (MonoidHom.mk ⟨dualHom hA hB, dualHom_one hA hB⟩ (dualHom_mul hA hB)) f n

@[simp]
theorem dualHom_mulBy (hA : IsDualAbelianVariety A Ad e) (n : ℤ) :
    dualHom hA hA (mulBy A n) = mulBy Ad n := by
  rw [mulBy_eq_zpow, mulBy_eq_zpow, dualHom_zpow, dualHom_id]

/-- **Mumford's homomorphism `φ_L : A ⟶ Ad`** classified by `mumfordPicZeroSection A L` via the
Theorem of the Cube and Chevalley–Rosenlicht rigidity (`Hom.equivPointed`). -/
noncomputable def mumfordHom (hA : IsDualAbelianVariety A Ad e)
    (L : LineBundleClass A.toScheme) : A ⟶ Ad := by
  let u : A.toOver ⟶ Ad.toOver := e.homEquiv.symm (mumfordPicZeroSection A L)
  let U : Over (Spec (.of K)) := 𝟙_ (Over (Spec (.of K)))
  have hu_one : η[A.toOver] ≫ u = η[Ad.toOver] := by
    apply e.homEquiv.injective
    rw [homEquiv_eta hA, e.homEquiv_comp η[A.toOver] u, e.homEquiv.apply_symm_apply]
    apply picZeroFunctorι_app_injective A (op U)
    rw [map_one ((picZeroFunctorι A).app (op U)).hom, picZeroFunctorι_app_coe]
    apply commGrpCat_iso_hom_injective ((rigidifiedPicardIsoRelative A).app (op U))
    rw [map_one]
    have hnat := congrArg (fun t ↦ t.hom (mumfordPicZeroSection A L).val)
      ((rigidifiedPicardIsoRelative A).hom.naturality η[A.toOver].op)
    change ((rigidifiedPicardIsoRelative A).hom.app (op U)).hom
        ((rigidifiedPicard A).map η[A.toOver].op (mumfordPicZeroSection A L).val) =
      (relativePicard A).map η[A.toOver].op
        (((rigidifiedPicardIsoRelative A).hom.app (op A.toOver)).hom
          (mumfordPicZeroSection A L).val) at hnat
    have hinv := rigidifiedPicardIsoRelative_mumfordPicZeroSection A L
    change ((rigidifiedPicardIsoRelative A).hom.app (op U)).hom
      ((rigidifiedPicard A).map η[A.toOver].op (mumfordPicZeroSection A L).val) = 1
    rw [hnat, hinv, TauCeti.AlgebraicGeometry.relativePicardPresheaf_map_mk]
    have _ : IsIso U.hom := by change IsIso (𝟙 (Spec (.of K))); infer_instance
    let s : pullback U.hom A.toOver.hom ⟶ A.toScheme := pullback.snd U.hom A.toOver.hom
    have htriv : LineBundleClass.pullback ((Over.pullback A.toOver.hom).map η[A.toOver]).left
        (LineBundleClass.pullback (eqToHom (prod_toScheme A A).symm)
          (mumfordCommutator L (AbelianVariety.prod.fst A A) (AbelianVariety.prod.snd A A))) =
        1 := by
      apply (show Function.Injective (LineBundleClass.pullback (inv s)) from fun x y hxy ↦ by
        simpa [LineBundleClass.pullback_comp] using
          congrArg (LineBundleClass.pullback s) hxy)
      rw [LineBundleClass.pullback_one, LineBundleClass.pullback_comp,
        LineBundleClass.pullback_comp]
      have hcomm := pullback_mumfordCommutator (AbelianVariety.prod.lift (1 : A ⟶ A) (𝟙 A)) L
        (AbelianVariety.prod.fst A A) (AbelianVariety.prod.snd A A)
      simp only [AbelianVariety.prod.lift_fst, AbelianVariety.prod.lift_snd,
        mumfordCommutator_one_left] at hcomm
      rw [← hcomm]
      congr 1
      rw [toSchemeHom_prod_lift, ← cancel_mono (eqToHom (prod_toScheme A A))]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      apply pullback.hom_ext
      · have hc : pullback.fst (𝟙 (Spec (.of K))) A.toOver.hom =
            pullback.snd (𝟙 (Spec (.of K))) A.toOver.hom ≫ A.toOver.hom := by
          simpa using pullback.condition (f := 𝟙 (Spec (.of K))) (g := A.toOver.hom)
        dsimp only [s, U, Over.tensorUnit_hom]
        simp [Over.pullback_map_left, Hom.toSchemeHom_one, reassoc_of% hc]
      · dsimp only [s, U, Over.tensorUnit_hom]
        simp [Over.pullback_map_left]
    dsimp only [Opposite.unop_op]
    exact (congrArg (QuotientGroup.mk'
      ((LineBundleClass.pullbackHom (pullback.fst U.hom A.toOver.hom)).range))
      htriv).trans (map_one _)
  exact (Hom.equivPointed A Ad).symm ⟨u, hu_one⟩

/-- Evaluating `e.homEquiv` on `mumfordHom hA L` recovers `mumfordPicZeroSection A L`. -/
@[grind =]
theorem homEquiv_mumfordHom (hA : IsDualAbelianVariety A Ad e)
    (L : LineBundleClass A.toScheme) :
    e.homEquiv (Hom.toOverHom (hA.mumfordHom L)) = mumfordPicZeroSection A L := by
  have hmk : Hom.toOverHom (hA.mumfordHom L) = e.homEquiv.symm (mumfordPicZeroSection A L) := by
    simp [mumfordHom]
  rw [hmk]
  exact e.homEquiv.apply_symm_apply _

/-- **Kernel theorem for Mumford's homomorphism**: `φ_L = 1` in `A ⟶ Ad` if and only if `L` is
primitive (`IsPrimitiveLineBundle A L`, i.e., `L ∈ Pic⁰(A)`). -/
theorem mumfordHom_eq_one_iff_isPrimitiveLineBundle (hA : IsDualAbelianVariety A Ad e)
    (L : LineBundleClass A.toScheme) :
    hA.mumfordHom L = 1 ↔ IsPrimitiveLineBundle A L := by
  have hinj1 : Function.Injective (Hom.toOverHom : (A ⟶ Ad) → (A.toOver ⟶ Ad.toOver)) :=
    fun _ _ h ↦ Hom.toOverHom_injective h
  rw [← hinj1.eq_iff, Hom.toOverHom_one, ← e.homEquiv.injective.eq_iff,
    hA.homEquiv_mumfordHom, hA.homEquiv_one,
    ← (picZeroFunctorι_app_injective A (op A.toOver)).eq_iff,
    map_one ((picZeroFunctorι A).app (op A.toOver)).hom, picZeroFunctorι_app_coe]
  let eRel := (rigidifiedPicardIsoRelative A).app (op A.toOver)
  rw [← (commGrpCat_iso_hom_injective eRel).eq_iff, map_one]
  have hinv : eRel.hom.hom (mumfordPicZeroSection A L).val =
      (QuotientGroup.mk
        (LineBundleClass.pullback (eqToHom (prod_toScheme A A).symm)
          (mumfordCommutator L (AbelianVariety.prod.fst A A) (AbelianVariety.prod.snd A A))) :
        (relativePicard A).obj (op A.toOver)) :=
    rigidifiedPicardIsoRelative_mumfordPicZeroSection A L
  rw [hinv]
  change (QuotientGroup.mk _ : LineBundleClass _ ⧸ _) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff, MonoidHom.mem_range]
  rw [← quotient_pullback_mulHom_div_snd_eq_one_iff_isPrimitiveLineBundle,
    QuotientGroup.eq_one_iff, MonoidHom.mem_range]
  have hp1 : Hom.toSchemeHom (AbelianVariety.prod.fst A A) =
      eqToHom (prod_toScheme A A) ≫ pullback.fst A.toOver.hom A.toOver.hom := by
    simp [Hom.toSchemeHom, AbelianVariety.prod.toOverHom_fst, Over.fst_left]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M * L, ?_⟩
    have hM' := congrArg (LineBundleClass.pullback (eqToHom (prod_toScheme A A))) hM
    simp only [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp,
      eqToHom_trans, eqToHom_refl, LineBundleClass.pullback_id] at hM' ⊢
    rw [← hp1] at hM'
    rw [LineBundleClass.pullback_mul, hM', mumfordCommutator_def, ← mulHom_def,
      mul_right_comm _
        (LineBundleClass.pullback (Hom.toSchemeHom (AbelianVariety.prod.fst A A)) L)⁻¹,
      inv_mul_cancel_right]
  · rintro ⟨M, hM⟩
    refine ⟨M * L⁻¹, ?_⟩
    apply (show Function.Injective (LineBundleClass.pullback (eqToHom (prod_toScheme A A))) from
      fun x y hxy ↦ by
        simpa [LineBundleClass.pullback_comp] using
          congrArg (LineBundleClass.pullback (eqToHom (prod_toScheme A A).symm)) hxy)
    simp only [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp,
      eqToHom_trans, eqToHom_refl, LineBundleClass.pullback_id] at hM ⊢
    rw [← hp1, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv, hM,
      mumfordCommutator_def, ← mulHom_def]
    exact mul_right_comm _ _ _

@[simp]
theorem mumfordHom_one (hA : IsDualAbelianVariety A Ad e) :
    hA.mumfordHom 1 = 1 :=
  (mumfordHom_eq_one_iff_isPrimitiveLineBundle hA 1).mpr (isPrimitiveLineBundle_one A)

/-- Mumford's assignment `L ↦ φ_L` is a group homomorphism `Pic(A) → (A ⟶ Ad)`. -/
theorem mumfordHom_mul (hA : IsDualAbelianVariety A Ad e)
    (L M : LineBundleClass A.toScheme) :
    hA.mumfordHom (L * M) = hA.mumfordHom L * hA.mumfordHom M := by
  apply Hom.toOverHom_injective
  apply e.homEquiv.injective
  rw [Hom.toOverHom_mul, hA.homEquiv_mul, hA.homEquiv_mumfordHom,
    hA.homEquiv_mumfordHom, hA.homEquiv_mumfordHom]
  apply picZeroFunctorι_app_injective A (op A.toOver)
  rw [show ((picZeroFunctorι A).app (op A.toOver))
      (mumfordPicZeroSection A L * mumfordPicZeroSection A M) =
      ((picZeroFunctorι A).app (op A.toOver)) (mumfordPicZeroSection A L) *
        ((picZeroFunctorι A).app (op A.toOver)) (mumfordPicZeroSection A M) from
      map_mul ((picZeroFunctorι A).app (op A.toOver)).hom _ _,
    picZeroFunctorι_app_coe, picZeroFunctorι_app_coe, picZeroFunctorι_app_coe]
  let eRel := (rigidifiedPicardIsoRelative A).app (op A.toOver)
  apply commGrpCat_iso_hom_injective eRel
  rw [map_mul]
  have hinv : ∀ N : LineBundleClass A.toScheme,
      eRel.hom.hom (mumfordPicZeroSection A N).val =
        (QuotientGroup.mk
          (LineBundleClass.pullback (eqToHom (prod_toScheme A A).symm)
            (mumfordCommutator N (AbelianVariety.prod.fst A A) (AbelianVariety.prod.snd A A))) :
          (relativePicard A).obj (op A.toOver)) :=
    fun N ↦ rigidifiedPicardIsoRelative_mumfordPicZeroSection A N
  rw [hinv, hinv, hinv, mumfordCommutator_mul_bundle]
  exact (congrArg (QuotientGroup.mk'
    ((LineBundleClass.pullbackHom (pullback.fst A.toOver.hom A.toOver.hom)).range))
    (LineBundleClass.pullback_mul (eqToHom (prod_toScheme A A).symm) _ _)).trans
    (map_mul _ _ _)

end IsDualAbelianVariety

end DualAbelianAndPoincare

/-- Base-case witness: the zero-dimensional abelian variety `trivial K` is self-dual under
`IsDualAbelianVariety` over every field `K`. -/
theorem exists_isDualAbelianVariety_trivial (K : Type u) [Field K] :
    ∃ e : (picZeroFunctor (trivial K) ⋙ forget CommGrpCat).RepresentableBy (trivial K).toOver,
      IsDualAbelianVariety (trivial K) (trivial K) e := by
  have _ : IsIso (trivial K).toOver.hom :=
    (isIso_toOver_hom_iff (A := trivial K)).mpr (dim_trivial (K := K))
  have hSub : ∀ T : Over (Spec (.of K)),
      Subsingleton ((picZeroFunctor (trivial K) ⋙ forget CommGrpCat).obj (op T)) := by
    intro T
    change Subsingleton (picZeroSubgroup (trivial K) (op T))
    refine ⟨fun a b ↦ Subtype.ext ?_⟩
    let eIso := (TauCeti.AlgebraicGeometry.rigidifiedPicardFunctorIso
      (trivial K).toOver.hom (trivial K).zeroSection
      (trivial K).zeroSection_comp_toOver_hom).app (op T)
    apply commGrpCat_iso_hom_injective eIso
    have hSurj : Function.Surjective
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom
          (pullback.fst T.hom (trivial K).toOver.hom)) := by
      intro c
      refine ⟨TauCeti.AlgebraicGeometry.LineBundleClass.pullback
        (inv (pullback.fst T.hom (trivial K).toOver.hom)) c, ?_⟩
      simp only [TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom_apply,
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp, IsIso.hom_inv_id,
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_id]
    obtain ⟨cx, hx⟩ := QuotientGroup.mk_surjective (eIso.hom.hom a.val)
    obtain ⟨cy, hy⟩ := QuotientGroup.mk_surjective (eIso.hom.hom b.val)
    rw [← hx, ← hy]
    have h1 : (QuotientGroup.mk cx :
        TauCeti.AlgebraicGeometry.LineBundleClass (pullback T.hom (trivial K).toOver.hom) ⧸
          (TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom
            (pullback.fst T.hom (trivial K).toOver.hom)).range) = 1 :=
      (QuotientGroup.eq_one_iff cx).mpr (hSurj cx)
    have h2 : (QuotientGroup.mk cy :
        TauCeti.AlgebraicGeometry.LineBundleClass (pullback T.hom (trivial K).toOver.hom) ⧸
          (TauCeti.AlgebraicGeometry.LineBundleClass.pullbackHom
            (pullback.fst T.hom (trivial K).toOver.hom)).range) = 1 :=
      (QuotientGroup.eq_one_iff cy).mpr (hSurj cy)
    exact h1.trans h2.symm
  let e : (picZeroFunctor (trivial K) ⋙ forget CommGrpCat).RepresentableBy (trivial K).toOver :=
    { homEquiv := fun {T} ↦
        let hTerm := isTerminalTrivialToOver (K := K)
        { toFun := fun _ ↦ (1 : picZeroSubgroup (trivial K) (op T))
          invFun := fun _ ↦ hTerm.from T
          left_inv := fun f ↦ hTerm.hom_ext _ f
          right_inv := fun x ↦ @Subsingleton.elim _ (hSub T) _ x }
      homEquiv_comp := fun {T T'} _ _ ↦ @Subsingleton.elim _ (hSub T) _ _ }
  exact ⟨e, ⟨fun {T} _ _ ↦ @Subsingleton.elim _ (hSub T) _ _⟩⟩

/-! ### 4. Polarizations, Principal Polarizations, and Scheme-Theoretic Theta Divisors -/

section PolarizationsAndThetaDivisors

variable {K : Type u} [Field K]

/-- A homomorphism `lam : A ⟶ Ad` into a dual abelian variety `(Ad, e)` is an **ample-bundle
polarization** (over `K`) if `lam` is an isogeny of the form `mumfordHom hA L` for an ample
line-bundle class `L` on `A`. -/
def IsPolarizationHom {A Ad : AbelianVariety K}
    {e : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    (hA : IsDualAbelianVariety A Ad e) (lam : A ⟶ Ad) : Prop :=
  IsIsogeny lam ∧ ∃ L : LineBundleClass A.toScheme, L.IsAmple ∧ lam = hA.mumfordHom L

/-- Definitional unfolding of `IsPolarizationHom hA lam`. -/
theorem isPolarizationHom_def {A Ad : AbelianVariety K}
    {e : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    (hA : IsDualAbelianVariety A Ad e) (lam : A ⟶ Ad) :
    IsPolarizationHom hA lam =
      (IsIsogeny lam ∧ ∃ L : LineBundleClass A.toScheme, L.IsAmple ∧ lam = hA.mumfordHom L) := by
  rfl

/-- `lam : A ⟶ Ad` is a polarization iff it is an isogeny `mumfordHom hA L` for ample `L`. -/
@[grind =]
theorem isPolarizationHom_iff {A Ad : AbelianVariety K}
    {e : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    (hA : IsDualAbelianVariety A Ad e) (lam : A ⟶ Ad) :
    IsPolarizationHom hA lam ↔
      IsIsogeny lam ∧ ∃ L : LineBundleClass A.toScheme, L.IsAmple ∧ lam = hA.mumfordHom L := by
  rw [IsPolarizationHom]

/-- A polarization `lam : A ⟶ Ad` is a **principal polarization** if `degree lam = 1`
(equivalently, `lam` is an isomorphism `A ≅ Ad`). -/
def IsPrincipalPolarizationHom {A Ad : AbelianVariety K}
    {e : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    (hA : IsDualAbelianVariety A Ad e) (lam : A ⟶ Ad) : Prop :=
  IsPolarizationHom hA lam ∧ degree lam = 1

/-- Definitional unfolding of `IsPrincipalPolarizationHom hA lam`. -/
theorem isPrincipalPolarizationHom_def {A Ad : AbelianVariety K}
    {e : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    (hA : IsDualAbelianVariety A Ad e) (lam : A ⟶ Ad) :
    IsPrincipalPolarizationHom hA lam = (IsPolarizationHom hA lam ∧ degree lam = 1) := by rfl

@[grind =]
theorem isPrincipalPolarizationHom_iff {A Ad : AbelianVariety K}
    {e : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    (hA : IsDualAbelianVariety A Ad e) (lam : A ⟶ Ad) :
    IsPrincipalPolarizationHom hA lam ↔ IsPolarizationHom hA lam ∧ degree lam = 1 := by
  rw [IsPrincipalPolarizationHom]

/-- A polarization `lam : A ⟶ Ad` is principal if and only if `lam` is an isomorphism of abelian
varieties. -/
theorem isPrincipalPolarizationHom_iff_isIso {A Ad : AbelianVariety K}
    {e : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    (hA : IsDualAbelianVariety A Ad e) (lam : A ⟶ Ad) :
    IsPrincipalPolarizationHom hA lam ↔ IsPolarizationHom hA lam ∧ IsIso lam := by
  rw [isPrincipalPolarizationHom_iff]
  refine and_congr_right fun hpol ↦ (IsIsogeny.isIso_iff_degree_eq_one hpol.1).symm

/-- Every polarization `lam : A ⟶ Ad` has positive degree `0 < degree lam`. -/
theorem IsPolarizationHom.degree_pos {A Ad : AbelianVariety K}
    {e : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    {hA : IsDualAbelianVariety A Ad e} {lam : A ⟶ Ad} (hlam : IsPolarizationHom hA lam) :
    0 < degree lam :=
  IsIsogeny.degree_pos hlam.1

/-- An effective Cartier ideal sheaf `Θ : A.toScheme.IdealSheafData` on an abelian variety `A`
equipped with dual `(Ad, e)` is a **theta divisor** if its associated divisor line bundle `𝒪_A(Θ)`
is ample and induces a principal polarization `φ_{𝒪_A(Θ)} : A ⟶ Ad`. -/
def IsThetaDivisor {A Ad : AbelianVariety K}
    {e : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    (hA : IsDualAbelianVariety A Ad e) (Θ : A.toScheme.IdealSheafData) : Prop :=
  ∃ hΘ : Θ.IsEffectiveCartier,
    (LineBundleClass.mk hΘ.divisorLineBundle).IsAmple ∧
      IsPrincipalPolarizationHom hA (hA.mumfordHom (LineBundleClass.mk hΘ.divisorLineBundle))

/-- `Θ` is a theta divisor iff it is effective Cartier with ample `𝒪_A(Θ)` and principal `φ_Θ`. -/
@[grind =]
theorem isThetaDivisor_iff {A Ad : AbelianVariety K}
    {e : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    (hA : IsDualAbelianVariety A Ad e) (Θ : A.toScheme.IdealSheafData) :
    IsThetaDivisor hA Θ ↔
      ∃ hΘ : Θ.IsEffectiveCartier,
        (LineBundleClass.mk hΘ.divisorLineBundle).IsAmple ∧
          IsPrincipalPolarizationHom hA (hA.mumfordHom (LineBundleClass.mk hΘ.divisorLineBundle)) :=
  by rw [IsThetaDivisor]

/-- Every theta divisor on a positive-dimensional abelian variety is a proper non-unit ideal sheaf
(`Θ ≠ ⊤`), because a unit effective Cartier divisor has nowhere-vanishing canonical section and
trivial line-bundle class `1`, which is not ample when `A.dim ≠ 0`. -/
theorem IsThetaDivisor.ne_top_of_dim_ne_zero {A Ad : AbelianVariety K}
    {e : (picZeroFunctor A ⋙ forget CommGrpCat).RepresentableBy Ad.toOver}
    {hA : IsDualAbelianVariety A Ad e} {Θ : A.toScheme.IdealSheafData}
    (hΘ : IsThetaDivisor hA Θ) (hdim : A.dim ≠ 0) : Θ ≠ ⊤ := by
  rcases hΘ with ⟨hc, hamp, -⟩
  intro htop
  have hloc : hc.divisorLineBundle.obj.nonvanishingLocus hc.canonicalSection = ⊤ := by
    rw [hc.nonvanishingLocus_canonicalSection, htop]
    ext x
    simp
  have htriv : LineBundleClass.mk hc.divisorLineBundle = 1 :=
    lineBundleClass_mk_eq_one_of_nonvanishingLocus_eq_top hc.divisorLineBundle hloc
  exact hdim ((isAmple_one_iff_dim_eq_zero A).mp (htriv ▸ hamp))

end PolarizationsAndThetaDivisors

end PaperLib.AlgebraicGeometry.AbelianVariety

/-! ### 5. Riemann Theta Parity, Odd Vanishing, and Analytic Theta Divisors -/

namespace PaperLib.AlgebraicGeometry

open _root_.AlgebraicGeometry

section RiemannThetaParityAndDivisor

/-- Negating both `z` and the summation lattice vector `n` leaves `riemannThetaTerm` invariant. -/
theorem riemannThetaTerm_neg_neg (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (n : Fin g → ℤ) :
    riemannThetaTerm g Ω (-z) (-n) = riemannThetaTerm g Ω z n := by
  rw [riemannThetaTerm_def, riemannThetaTerm_def]
  congr 1
  have hn : (fun i ↦ ((-n) i : ℂ)) = -(fun i ↦ (n i : ℂ)) := by ext i; simp
  have hq : quadOmega g Ω (-(fun i ↦ (n i : ℂ))) = quadOmega g Ω (fun i ↦ (n i : ℂ)) := by
    simp [quadOmega_apply, bilinOmega_apply, complexDot_apply, Matrix.mulVec_neg]
  have hd : complexDot g (-(fun i ↦ (n i : ℂ))) (-z) = complexDot g (fun i ↦ (n i : ℂ)) z := by
    simp [complexDot_apply]
  rw [hn, hq, hd]

/-- **Evenness of Riemann's theta function**: `θ(Ω, -z) = θ(Ω, z)` for every `g : ℕ`, complex
matrix `Ω`, and `z : Fin g → ℂ`. -/
@[simp, grind =]
theorem riemannTheta_neg (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    riemannTheta g Ω (-z) = riemannTheta g Ω z := by
  rw [riemannTheta_def, riemannTheta_def]
  rw [← Equiv.tsum_eq (Equiv.neg (Fin g → ℤ))]
  exact tsum_congr fun n ↦ riemannThetaTerm_neg_neg g Ω z n

/-- **Sign-parity identity for Riemann theta functions with half-integer characteristics**: for
every Siegel period matrix `Ω` and `a, b : Fin g → ZMod 2`,
`θ[a/2, b/2](-z, Ω) = (-1)^{⟨a, b⟩} θ[a/2, b/2](z, Ω)`. -/
theorem thetaChar_riemannTheta_neg_halfIntRep (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω) (a b : Fin g → ZMod 2) (z : Fin g → ℂ) :
    thetaChar g Ω (riemannTheta g Ω) (halfIntRep g a) (halfIntRep g b) (-z) =
      walshSign ℂ g a b * thetaChar g Ω (riemannTheta g Ω) (halfIntRep g a) (halfIntRep g b) z := by
  have hsym : Ω.IsSymm := (Matrix.isSiegelUpperHalf_iff.mp hΩ).1
  have hfund : IsFundamentalTheta g Ω (riemannTheta g Ω) := isFundamentalTheta_riemannTheta g hΩ
  let k : Fin g → ℤ := fun i ↦ ((a i).val : ℤ)
  let m : Fin g → ℤ := fun i ↦ ((b i).val : ℤ)
  have ha_neg : -(halfIntRep g a) = halfIntRep g a + fun i ↦ ((-k) i : ℂ) := by
    ext i; simp [halfIntRep_apply, k]; ring
  have hb_neg : -(halfIntRep g b) = halfIntRep g b + fun i ↦ ((-m) i : ℂ) := by
    ext i; simp [halfIntRep_apply, m]; ring
  calc thetaChar g Ω (riemannTheta g Ω) (halfIntRep g a) (halfIntRep g b) (-z)
    _ = Complex.exp (↑Real.pi * Complex.I * quadOmega g Ω (halfIntRep g a) +
          2 * ↑Real.pi * Complex.I * complexDot g (halfIntRep g a) (-z + halfIntRep g b)) *
          riemannTheta g Ω (-(z - Ω.mulVec (halfIntRep g a) - halfIntRep g b)) := by
        rw [thetaChar_def]
        congr 2
        ext i; simp [latticePoint_apply]; ring
    _ = thetaChar g Ω (riemannTheta g Ω) (-(halfIntRep g a)) (-(halfIntRep g b)) z := by
        rw [riemannTheta_neg, thetaChar_def]
        congr 1
        · congr 1
          have hq : quadOmega g Ω (-(halfIntRep g a)) = quadOmega g Ω (halfIntRep g a) := by
            simp [quadOmega_apply, bilinOmega_apply, complexDot_apply, Matrix.mulVec_neg]
          have hd : complexDot g (-(halfIntRep g a)) (z + -(halfIntRep g b)) =
              complexDot g (halfIntRep g a) (-z + halfIntRep g b) := by
            simp only [complexDot_apply, Pi.neg_apply, Pi.add_apply]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          rw [hq, hd]
        · congr 1
          have hmv : Ω.mulVec (-(halfIntRep g a)) = -(Ω.mulVec (halfIntRep g a)) :=
            Matrix.mulVec_neg (A := Ω) (halfIntRep g a)
          ext i
          simp only [latticePoint_apply, hmv, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
          ring
    _ = thetaChar g Ω (riemannTheta g Ω) (halfIntRep g a + fun i ↦ ((-k) i : ℂ))
          (halfIntRep g b + fun i ↦ ((-m) i : ℂ)) z := by
        rw [ha_neg, hb_neg]
    _ = Complex.exp (2 * ↑Real.pi * Complex.I *
          complexDot g (halfIntRep g a) (fun i ↦ ((-m) i : ℂ))) *
          thetaChar g Ω (riemannTheta g Ω) (halfIntRep g a) (halfIntRep g b) z :=
        thetaChar_add_int_char g hsym hfund (halfIntRep g a) (halfIntRep g b) z (-k) (-m)
    _ = walshSign ℂ g a b *
          thetaChar g Ω (riemannTheta g Ω) (halfIntRep g a) (halfIntRep g b) z := by
        congr 1
        have hdot2 : 2 * ↑Real.pi * Complex.I *
            complexDot g (halfIntRep g a) (fun i ↦ ((-m) i : ℂ)) =
            -4 * ↑Real.pi * Complex.I * complexDot g (halfIntRep g a) (halfIntRep g b) := by
          simp only [complexDot_apply, halfIntRep_apply, m, Pi.neg_apply, Int.cast_neg,
            Int.cast_natCast, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hdot2, exp_neg_four_pi_I_complexDot_halfIntRep]

/-- **Vanishing of odd Riemann theta characteristics at the origin**: if `(a, b)` is an odd theta
characteristic (`IsOddThetaChar g (a, b)`), then `θ[a/2, b/2](0, Ω) = 0` for every Siegel period
matrix `Ω`. -/
theorem thetaChar_riemannTheta_zero_of_isOddThetaChar (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω) {a b : Fin g → ZMod 2} (hodd : IsOddThetaChar g (a, b)) :
    thetaChar g Ω (riemannTheta g Ω) (halfIntRep g a) (halfIntRep g b) 0 = 0 := by
  have hpar := thetaChar_riemannTheta_neg_halfIntRep g hΩ a b 0
  rw [neg_zero] at hpar
  have hsign : walshSign ℂ g a b = -1 := by
    rw [walshSign_def]
    have harf := (isOddThetaChar_iff g (a, b)).mp hodd
    rw [arfInvariant_def] at harf
    rw [harf, zmod2Sign_one]
  rw [hsign, neg_one_mul] at hpar
  linear_combination (1 / 2 : ℂ) * hpar

/-- **Analytic Riemann theta divisor** `Θ_Ω = {z ∈ ℂ^g | θ(Ω, z) = 0}` in `ℂ^g`. -/
def riemannThetaZeroLocus (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Set (Fin g → ℂ) :=
  {z : Fin g → ℂ | riemannTheta g Ω z = 0}

@[simp, grind =]
theorem mem_riemannThetaZeroLocus_iff (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    z ∈ riemannThetaZeroLocus g Ω ↔ riemannTheta g Ω z = 0 := by rfl

/-- Symmetry of the analytic Riemann theta divisor under `-1`: `-z ∈ Θ_Ω ↔ z ∈ Θ_Ω`. -/
@[grind =]
theorem neg_mem_riemannThetaZeroLocus_iff (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    -z ∈ riemannThetaZeroLocus g Ω ↔ z ∈ riemannThetaZeroLocus g Ω := by
  simp [mem_riemannThetaZeroLocus_iff]

/-- Siegel period-lattice invariance of the analytic Riemann theta divisor: for every `Ω` in the
Siegel upper half-space and `m, n : Fin g → ℤ`, `z + Ω m + n ∈ Θ_Ω ↔ z ∈ Θ_Ω`. -/
theorem add_latticePoint_mem_riemannThetaZeroLocus_iff (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : Matrix.IsSiegelUpperHalf Ω) (z : Fin g → ℂ) (m n : Fin g → ℤ) :
    z + latticePoint g Ω (fun i ↦ (m i : ℂ)) (fun i ↦ (n i : ℂ)) ∈ riemannThetaZeroLocus g Ω ↔
      z ∈ riemannThetaZeroLocus g Ω := by
  have hquasi := (isFundamentalTheta_iff g Ω (riemannTheta g Ω)).mp
    (isFundamentalTheta_riemannTheta g hΩ) z m n
  rw [mem_riemannThetaZeroLocus_iff, mem_riemannThetaZeroLocus_iff, hquasi, mul_eq_zero]
  exact or_iff_right (Complex.exp_ne_zero _)

/-- **Non-emptiness and properness of the analytic Riemann theta divisor**: for every positive
dimension `g ≥ 1`, at the standard Siegel period matrix `Ω = i I_g`, `riemannThetaZeroLocus g Ω`
is both nonempty (containing `(i/2 + 1/2) e₀` from an odd half-period) and proper (`0 ∉ Θ_Ω`). -/
theorem nonempty_and_ne_univ_riemannThetaZeroLocus_I_smul_one {g : ℕ} (hg : 1 ≤ g) :
    (riemannThetaZeroLocus g (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ))).Nonempty ∧
      riemannThetaZeroLocus g (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) ≠ Set.univ := by
  let Ω : Matrix (Fin g) (Fin g) ℂ := Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)
  have hΩ : Matrix.IsSiegelUpperHalf Ω := isSiegelUpperHalf_I_smul_one g
  let i₀ : Fin g := ⟨0, hg⟩
  let a : Fin g → ZMod 2 := Pi.single i₀ 1
  let b : Fin g → ZMod 2 := Pi.single i₀ 1
  have hodd : IsOddThetaChar g (a, b) := by
    rw [isOddThetaChar_iff, arfInvariant_def, Finset.sum_eq_single i₀]
    · simp [a, b]
    · intro j _ hj; simp [a, b, hj]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  have hzero := thetaChar_riemannTheta_zero_of_isOddThetaChar g hΩ hodd
  rw [thetaChar_def, mul_eq_zero] at hzero
  have hθ0 : riemannTheta g Ω (0 + latticePoint g Ω (halfIntRep g a) (halfIntRep g b)) = 0 :=
    hzero.resolve_left (Complex.exp_ne_zero _)
  refine ⟨⟨0 + latticePoint g Ω (halfIntRep g a) (halfIntRep g b), hθ0⟩, fun huniv ↦ ?_⟩
  have h0mem : (0 : Fin g → ℂ) ∈ riemannThetaZeroLocus g Ω := huniv ▸ Set.mem_univ 0
  exact riemannTheta_I_smul_one_zero_ne_zero g h0mem

end RiemannThetaParityAndDivisor

end PaperLib.AlgebraicGeometry
