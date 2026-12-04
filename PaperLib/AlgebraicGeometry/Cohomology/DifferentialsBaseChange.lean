module

public import PaperLib.AlgebraicGeometry.Cohomology.AffineDifferentials
public import PaperLib.AlgebraicGeometry.Cohomology.WittLift
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.Perfect

/-!
# Base Change of Exterior Differentials, Affine Flatness, and `W₂(κ)` Residue Lifts

This file provides three core ingredients for spreading out and descending Kodaira–Akizuki–Nakano
vanishing from positive characteristic to characteristic zero:

1. **Base change of relative exterior differentials**: for any cartesian square
   `Y = X ×_{Spec R} Spec S` over `Spec S ⟶ Spec R`, the canonical map
   `pullbackRelativeDifferentialsHom : g^* Ω¹_{X/R} ⟶ Ω¹_{Y/S}` is an isomorphism
   (`pullbackRelativeDifferentialsIso`), inducing `pullbackExtDiffIso : g^* Ω^b_{X/R} ≅ Ω^b_{Y/S}`
   for all `b : ℕ`.
2. **Flatness of affine sections**: for a smooth scheme `X ⟶ Spec R`, any invertible sheaf `L`,
   and any affine open `U ⊆ X`, the `R`-module of sections `Γ(Ω^b_{X/R} ⊗ L, U)` is flat over `R`
   (`flat_sections_extDiff_tensor_of_isAffineOpen`), supplying the flatness input to ordered Čech
   base change.
3. **Zariski's lemma over `ℤ` and `W₂(κ)` lifts**: `ℤ` is a Jacobson ring (`isJacobsonRing_int`),
   and any nontrivial smooth `ℤ`-algebra `A` in which `(d + 1)!` is invertible admits a maximal
   ideal `𝔪` with finite perfect residue field `κ = A ⧸ 𝔪` of prime characteristic `p > d` and a
   ring homomorphism lift `φW : A →+* W₂(κ)` (`exists_finite_residueField_w2Lift`).

## Main declarations

All declarations live in `AlgebraicGeometry.Cohomology.DifferentialsBaseChange`:

* `pullbackRelativeDifferentialsHom`, `pullbackRelativeDifferentialsHom_app_pullbackSections_d`,
  `isIso_pullbackRelativeDifferentialsHom`, `pullbackRelativeDifferentialsIso`,
  `pullbackExtDiffIso`: base-change comparison and isomorphisms for relative Kähler and exterior
  differentials.
* `smooth_sections_of_isAffineOpen`, `flat_sections_extDiff_tensor_of_isAffineOpen`:
  smoothness of affine coordinate rings and flatness of affine sections of `Ω^b_{X/R} ⊗ L`.
* `isJacobsonRing_int`, `exists_finite_residueField_w2Lift`:
  Jacobson property of `ℤ` and existence of finite perfect residue fields of characteristic `p > d`
  with `W₂(κ)`-lifts.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry KaehlerDifferential
open AlgebraicGeometry.Cohomology.AffineDifferentials
open AlgebraicGeometry.Cohomology.WittLift
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Cohomology.DifferentialsBaseChange

/-! ### 1. Base Change of `Ω¹_{X/R}` and `Ω^b_{X/R}` -/

section DifferentialsBaseChange

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

private noncomputable def baseChangePushforwardDerivation
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    (g : Y ⟶ X)
    (C : CommSq g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    ((Scheme.Modules.pushforward g).obj (Y.relativeDifferentials S)).Derivation R where
  d {U} := ((Y.universalDerivation S).d (X := op (g ⁻¹ᵁ U.unop))).comp
    (g.c.app U).hom.toAddMonoidHom
  d_mul {U} a b := by
    change (Y.universalDerivation S).d (X := op (g ⁻¹ᵁ U.unop))
        ((g.c.app U).hom (a * b)) =
      (g.c.app U a) • (Y.universalDerivation S).d (X := op (g ⁻¹ᵁ U.unop)) (g.c.app U b) +
      (g.c.app U b) • (Y.universalDerivation S).d (X := op (g ⁻¹ᵁ U.unop)) (g.c.app U a)
    rw [map_mul, (Y.universalDerivation S).d_mul]
  d_map {U V} f x := by
    change (Y.universalDerivation S).d (X := op (g ⁻¹ᵁ V.unop))
        ((g.c.app V).hom (X.presheaf.map f x)) =
      (Y.relativeDifferentials S).val.map ((Opens.map g.base).op.map f)
        ((Y.universalDerivation S).d (X := op (g ⁻¹ᵁ U.unop)) (g.c.app U x))
    have hnat : (g.c.app V).hom (X.presheaf.map f x) =
        Y.presheaf.map ((Opens.map g.base).op.map f) (g.c.app U x) :=
      ConcreteCategory.congr_hom (g.c.naturality f) x
    rw [hnat, (Y.universalDerivation S).d_map]
  d_app {U} r := by
    let _ : Algebra R Γ(X, U.unop) :=
      ((X.baseRingToStructurePresheaf R).app U).hom.toAlgebra
    let _ : Algebra S Γ(Y, g ⁻¹ᵁ U.unop) :=
      ((Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ U.unop))).hom.toAlgebra
    let _ : Algebra R Γ(Y, g ⁻¹ᵁ U.unop) :=
      ((g.app U.unop).hom.comp (algebraMap R Γ(X, U.unop))).toAlgebra
    have _ : IsScalarTower R S Γ(Y, g ⁻¹ᵁ U.unop) :=
      Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g U.unop C
    have hsc : (g.c.app U) ((X.baseRingToStructurePresheaf R).app U r) =
        (Y.baseRingToStructurePresheaf S).app (op (g ⁻¹ᵁ U.unop)) (algebraMap R S r) :=
      IsScalarTower.algebraMap_apply R S Γ(Y, g ⁻¹ᵁ U.unop) r
    change (Y.universalDerivation S).d (X := op (g ⁻¹ᵁ U.unop))
      ((g.c.app U) ((X.baseRingToStructurePresheaf R).app U r)) = 0
    rw [hsc]
    exact (Y.universalDerivation S).d_app (X := op (g ⁻¹ᵁ U.unop)) (algebraMap R S r)

/-- Canonical base-change comparison morphism `g^* Ω¹_{X/R} ⟶ Ω¹_{Y/S}` for a commuting square
over `Spec S ⟶ Spec R`. -/
noncomputable def pullbackRelativeDifferentialsHom
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    (g : Y ⟶ X)
    (C : CommSq g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    (Scheme.Modules.pullback g).obj (X.relativeDifferentials R) ⟶ Y.relativeDifferentials S :=
  ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
    ((X.relativeDifferentialsHomEquiv R _).symm (baseChangePushforwardDerivation R S g C))

/-- The base-change comparison `g^* Ω¹_{X/R} ⟶ Ω¹_{Y/S}` sends the pulled-back universal
differential `g^*(d a)` to `d(g^♯ a)`. -/
@[simp]
theorem pullbackRelativeDifferentialsHom_app_pullbackSections_d
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    (g : Y ⟶ X)
    (C : CommSq g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (U : X.Opens) (a : Γ(X, U)) :
    (pullbackRelativeDifferentialsHom R S g C).app (g ⁻¹ᵁ U)
        (g.pullbackSections (X.relativeDifferentials R) U
          ((X.universalDerivation R).d (X := op U) a)) =
      (Y.universalDerivation S).d (X := op (g ⁻¹ᵁ U)) (g.app U a) := by
  let ψ : X.relativeDifferentials R ⟶
      (Scheme.Modules.pushforward g).obj (Y.relativeDifferentials S) :=
    (X.relativeDifferentialsHomEquiv R _).symm (baseChangePushforwardDerivation R S g C)
  let u := (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app (X.relativeDifferentials R)
  have hadj : u ≫ (Scheme.Modules.pushforward g).map
      (pullbackRelativeDifferentialsHom R S g C) = ψ :=
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv_unit _ _ _).symm.trans
      (((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).apply_symm_apply ψ)
  have h1 := congrArg (fun f : X.relativeDifferentials R ⟶
      (Scheme.Modules.pushforward g).obj (Y.relativeDifferentials S) ↦
    f.app U ((X.universalDerivation R).d (X := op U) a)) hadj
  have h1' : (pullbackRelativeDifferentialsHom R S g C).app (g ⁻¹ᵁ U)
        (g.pullbackSections (X.relativeDifferentials R) U
          ((X.universalDerivation R).d (X := op U) a)) =
      ψ.app U ((X.universalDerivation R).d (X := op U) a) := by
    rw [Scheme.Modules.Hom.comp_app] at h1
    have hcomp :
        (u.app U ≫ ((Scheme.Modules.pushforward g).map
            (pullbackRelativeDifferentialsHom R S g C)).app U)
          ((X.universalDerivation R).d (X := op U) a) =
        ((Scheme.Modules.pushforward g).map (pullbackRelativeDifferentialsHom R S g C)).app U
          (u.app U ((X.universalDerivation R).d (X := op U) a)) := rfl
    rw [hcomp, Scheme.Modules.pushforward_map_app] at h1
    have hu : g.pullbackSections (X.relativeDifferentials R) U
          ((X.universalDerivation R).d (X := op U) a) =
        u.app U ((X.universalDerivation R).d (X := op U) a) :=
      Scheme.Hom.pullbackSections_apply g (X.relativeDifferentials R) U _
    rw [hu]
    exact h1
  have h2 := PresheafOfModulesOfCommRing.Derivation.congr_d
    (X.relativeDifferentialsHomEquiv_symm_fac R (baseChangePushforwardDerivation R S g C))
    (X := op U) a
  exact h1'.trans h2

private lemma isIso_of_bijective_app_of_isQuasicoherent {Y : Scheme.{u}}
    {M N : Y.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N)
    {ι : Type*} (V : ι → Y.Opens) (hV_aff : ∀ i, IsAffineOpen (V i))
    (hcov : TopologicalSpace.IsOpenCover V)
    (hbij : ∀ i, Function.Bijective (φ.app (V i))) : IsIso φ := by
  refine (Scheme.Modules.isIso_iff_of_isOpenCover hcov φ).mpr fun i ↦ ?_
  have hV : IsAffineOpen (V i) := hV_aff i
  let ψ : M.restrict hV.fromSpec ⟶ N.restrict hV.fromSpec :=
    (Scheme.Modules.restrictFunctor hV.fromSpec).map φ
  have hbij_top : Function.Bijective (moduleSpecΓFunctor.map ψ) := by
    have hcomp : ((moduleSpecΓFunctor.map ψ) ∘ (M.fromSpecSectionsEquiv hV)) =
        (N.fromSpecSectionsEquiv hV) ∘ (φ.app (V i)) := by
      funext x
      exact Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality M φ hV x
    exact (Function.Bijective.of_comp_iff _ (M.fromSpecSectionsEquiv hV).bijective).mp
      (hcomp.symm ▸ (N.fromSpecSectionsEquiv hV).bijective.comp (hbij i))
  have _ : IsIso (moduleSpecΓFunctor.map ψ) :=
    (ConcreteCategory.isIso_iff_bijective (moduleSpecΓFunctor.map ψ)).mpr hbij_top
  let c := Scheme.Modules.fromTildeΓNatTrans (R := Γ(Y, V i))
  have _ : IsIso (c.app (M.restrict hV.fromSpec)) :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (M.restrict hV.fromSpec)
  have _ : IsIso (c.app (N.restrict hV.fromSpec)) :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (N.restrict hV.fromSpec)
  have hψ_iso : IsIso ψ := by
    have hnat : (tilde.functor Γ(Y, V i)).map (moduleSpecΓFunctor.map ψ) ≫
        c.app (N.restrict hV.fromSpec) = c.app (M.restrict hV.fromSpec) ≫ ψ := c.naturality ψ
    have _ : IsIso (c.app (M.restrict hV.fromSpec) ≫ ψ) := hnat ▸ inferInstance
    exact IsIso.of_isIso_comp_left (c.app (M.restrict hV.fromSpec)) ψ
  have _ : IsIso ((Scheme.Modules.pullback hV.fromSpec).map φ) :=
    (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback hV.fromSpec) φ).mp hψ_iso
  have hcomp_iso : IsIso ((Scheme.Modules.pullback hV.fromSpec ⋙
      Scheme.Modules.pullback hV.isoSpec.hom).map φ) := by
    change IsIso ((Scheme.Modules.pullback hV.isoSpec.hom).map
      ((Scheme.Modules.pullback hV.fromSpec).map φ))
    infer_instance
  have _ : IsIso ((Scheme.Modules.pullback (hV.isoSpec.hom ≫ hV.fromSpec)).map φ) :=
    (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp hV.isoSpec.hom hV.fromSpec) φ).mp
      hcomp_iso
  exact (NatIso.isIso_map_iff (Scheme.Modules.pullbackCongr hV.isoSpec_hom_fromSpec) φ).mp
    inferInstance

private lemma bijective_pullbackRelativeDifferentialsHom_app
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    (g : Y ⟶ X)
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (U : X.affineOpens) (hV : IsAffineOpen (g ⁻¹ᵁ U.1)) :
    Function.Bijective
      ((pullbackRelativeDifferentialsHom R S g H.toCommSq).app (g ⁻¹ᵁ U.1)) := by
  let V : Y.Opens := g ⁻¹ᵁ U.1
  let A : Type u := Γ(X, U.1)
  let B : Type u := Γ(Y, V)
  let _ : Algebra R A := ((X.baseRingToStructurePresheaf R).app (op U.1)).hom.toAlgebra
  let _ : Algebra S B := ((Y.baseRingToStructurePresheaf S).app (op V)).hom.toAlgebra
  let _ : Algebra A B := (g.app U.1).hom.toAlgebra
  let _ : Algebra R B := ((g.app U.1).hom.comp (algebraMap R A)).toAlgebra
  have _ : IsScalarTower R A B := .of_algebraMap_eq' rfl
  have _ : IsScalarTower R S B :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_app g U.1 H.toCommSq
  have _ : Algebra.IsPushout R S A B :=
    CommRingCat.isPushout_iff_isPushout.mp
      (Scheme.isPushout_baseRingToStructurePresheaf_of_isAffineOpen H U.2)
  let eA : Ω[A⁄R] ≃ₗ[A] Γ(X.relativeDifferentials R, U.1) :=
    relativeDifferentialsSectionsEquiv R X U
  let eB : Ω[B⁄S] ≃ₗ[B] Γ(Y.relativeDifferentials S, V) :=
    relativeDifferentialsSectionsEquiv S Y ⟨V, hV⟩
  let eP : B ⊗[A] Γ(X.relativeDifferentials R, U.1) ≃ₗ[B]
      Γ((Scheme.Modules.pullback g).obj (X.relativeDifferentials R), V) :=
    g.pullbackSectionsEquiv (X.relativeDifferentials R) U.2 hV
  let e1 : B ⊗[A] Ω[A⁄R] ≃ₗ[B]
      Γ((Scheme.Modules.pullback g).obj (X.relativeDifferentials R), V) :=
    (eA.baseChange A B).trans eP
  let φV : Γ((Scheme.Modules.pullback g).obj (X.relativeDifferentials R), V) →ₗ[B]
      Γ(Y.relativeDifferentials S, V) :=
    ((pullbackRelativeDifferentialsHom R S g H.toCommSq).val.app (op V)).hom
  let lhs : B ⊗[A] Ω[A⁄R] →ₗ[B] Ω[B⁄S] := eB.symm.toLinearMap.comp (φV.comp e1.toLinearMap)
  have heq : lhs = (KaehlerDifferential.tensorKaehlerEquiv R S A B).toLinearMap := by
    apply LinearMap.restrictScalars_injective A
    apply TensorProduct.ext'
    intro b x
    have hsmul : ∀ (f : B ⊗[A] Ω[A⁄R] →ₗ[B] Ω[B⁄S]), f (b ⊗ₜ[A] x) = b • f (1 ⊗ₜ[A] x) := by
      intro f
      have h1 : b ⊗ₜ[A] x = b • ((1 : B) ⊗ₜ[A] x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h1, f.map_smul]
    change lhs (b ⊗ₜ[A] x) =
      (KaehlerDifferential.tensorKaehlerEquiv R S A B).toLinearMap (b ⊗ₜ[A] x)
    rw [hsmul lhs, hsmul (KaehlerDifferential.tensorKaehlerEquiv R S A B).toLinearMap]
    congr 1
    have hx : x ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, rfl⟩
      apply eB.injective
      dsimp only [lhs, e1, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        LinearEquiv.baseChange_tmul]
      rw [eB.apply_symm_apply]
      have h1 : eP ((1 : B) ⊗ₜ[A] eA (KaehlerDifferential.D R A a)) =
          g.pullbackSections (X.relativeDifferentials R) U.1
            ((X.universalDerivation R).d (X := op U.1) a) := by
        rw [relativeDifferentialsSectionsEquiv_D R X U a]
        exact g.pullbackSectionsEquiv_one_tmul (X.relativeDifferentials R) U.2 hV _
      rw [h1]
      have h2 := pullbackRelativeDifferentialsHom_app_pullbackSections_d R S g H.toCommSq U.1 a
      have h3 : KaehlerDifferential.tensorKaehlerEquiv R S A B
            ((1 : B) ⊗ₜ[A] KaehlerDifferential.D R A a) =
          KaehlerDifferential.D S B (g.app U.1 a) := by
        rw [KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul]; rfl
      rw [h3, relativeDifferentialsSectionsEquiv_D S Y ⟨V, hV⟩ (g.app U.1 a)]
      exact h2
    · rw [TensorProduct.tmul_zero, map_zero, map_zero]
    · intro x₁ x₂ _ _ hx₁ hx₂
      rw [TensorProduct.tmul_add, map_add, map_add, hx₁, hx₂]
    · intro r y _ hy
      have hr : (1 : B) ⊗ₜ[A] (r • y) = algebraMap A B r • ((1 : B) ⊗ₜ[A] y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
          Algebra.algebraMap_eq_smul_one]
      rw [hr, map_smul, map_smul, hy]
  have hbij_lhs : Function.Bijective lhs := by
    rw [heq]
    exact (KaehlerDifferential.tensorKaehlerEquiv R S A B).bijective
  have hcomp : (⇑eB.symm ∘ ⇑φV) ∘ ⇑e1 = ⇑lhs := rfl
  have hbij_mid : Function.Bijective (⇑eB.symm ∘ ⇑φV) :=
    (Function.Bijective.of_comp_iff _ e1.bijective).mp (hcomp.symm ▸ hbij_lhs)
  exact (Function.Bijective.of_comp_iff' eB.symm.bijective φV).mp hbij_mid

/-- **Base change of relative Kähler differentials**: for a cartesian square `Y = X ×_R S` over
`Spec S ⟶ Spec R`, the canonical comparison `g^* Ω¹_{X/R} ⟶ Ω¹_{Y/S}` is an isomorphism. -/
theorem isIso_pullbackRelativeDifferentialsHom
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    (g : Y ⟶ X)
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    IsIso (pullbackRelativeDifferentialsHom R S g H.toCommSq) := by
  have _ : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  have hcov : TopologicalSpace.IsOpenCover (fun U : X.affineOpens ↦ g ⁻¹ᵁ U.1) := by
    rw [TopologicalSpace.IsOpenCover]
    rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top X, Scheme.Hom.preimage_top]
  exact isIso_of_bijective_app_of_isQuasicoherent
    (pullbackRelativeDifferentialsHom R S g H.toCommSq)
    (fun U : X.affineOpens ↦ g ⁻¹ᵁ U.1) (fun U ↦ U.2.preimage g) hcov
    (fun U ↦ bijective_pullbackRelativeDifferentialsHom_app R S g H U (U.2.preimage g))

/-- Canonical isomorphism `g^* Ω¹_{X/R} ≅ Ω¹_{Y/S}` for a cartesian base-change square over
`Spec S ⟶ Spec R`. -/
noncomputable def pullbackRelativeDifferentialsIso
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    (g : Y ⟶ X)
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    (Scheme.Modules.pullback g).obj (X.relativeDifferentials R) ≅ Y.relativeDifferentials S :=
  @asIso _ _ _ _ (pullbackRelativeDifferentialsHom R S g H.toCommSq)
    (isIso_pullbackRelativeDifferentialsHom R S g H)

/-- **Base change of relative exterior differentials**: for a cartesian base-change square
`Y = X ×_R S` over `Spec S ⟶ Spec R` and every degree `b : ℕ`, `g^* Ω^b_{X/R} ≅ Ω^b_{Y/S}`. -/
noncomputable def pullbackExtDiffIso
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    (g : Y ⟶ X)
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) (b : ℕ) :
    (Scheme.Modules.pullback g).obj (extDiff R X b) ≅ extDiff S Y b :=
  asIso ((Scheme.Modules.pullbackExteriorPowerComparison g b).app (X.relativeDifferentials R)) ≪≫
    (SheafOfModules.exteriorPower Y.sheaf b).mapIso
      (pullbackRelativeDifferentialsIso R S g H)

end DifferentialsBaseChange

/-! ### 2. Flatness of Affine Sections of `Ω^b_{X/R} ⊗ L` -/

section AffineFlatness

/-- Over an affine open `U` of a smooth scheme `X ⟶ Spec R`, the coordinate ring `Γ(X, U)` is a
smooth `R`-algebra. -/
theorem smooth_sections_of_isAffineOpen (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] [Smooth (X ↘ Spec (.of R))] (U : X.Opens) (hU : IsAffineOpen U) :
    let _ : Algebra R Γ(X, U) :=
      ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
    Algebra.Smooth R Γ(X, U) := by
  let _ : Algebra R Γ(X, U) :=
    ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  have hsm : ((X ↘ Spec (.of R)).appLE ⊤ U (by simp)).hom.Smooth :=
    (X ↘ Spec (.of R)).smooth_appLE (isAffineOpen_top (Spec (.of R))) hU (by simp)
  rw [← RingHom.smooth_algebraMap]
  change ((X.baseRingToStructurePresheaf R).app (op U)).hom.Smooth
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp]
  exact RingHom.Smooth.comp
    (RingHom.Smooth.of_bijective (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.bijective)
    hsm

/-- For a smooth scheme `X ⟶ Spec R`, any invertible sheaf `L` on `X`, and any affine open
`U ⊆ X`, the `R`-module of sections `Γ(Ω^b_{X/R} ⊗ L, U)` is flat over `R`. -/
theorem flat_sections_extDiff_tensor_of_isAffineOpen (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] [Smooth (X ↘ Spec (.of R))] (b : ℕ) (L : InvertibleSheaf X)
    (U : X.Opens) (hU : IsAffineOpen U) :
    Module.Flat R (((Scheme.Modules.sectionsBasePresheafFunctor R).obj
      (extDiff R X b ⊗ L.obj)).obj (op U)) := by
  let E : FiniteLocallyFreeSheaf X :=
    (FiniteLocallyFreeSheaf.exteriorPower X b).obj
      (FiniteLocallyFreeSheaf.relativeDifferentials R X)
  have hEobj : E.obj = extDiff R X b := by
    rw [FiniteLocallyFreeSheaf.exteriorPower_obj_obj,
      FiniteLocallyFreeSheaf.relativeDifferentials_obj]
  let M : X.Modules := extDiff R X b ⊗ L.obj
  have hFLF : Scheme.Modules.isFiniteLocallyFree X M :=
    (Scheme.Modules.isFiniteLocallyFree X).prop_tensor (hEobj ▸ E.property)
      ((InvertibleSheaf.toFiniteLocallyFree X).obj L).property
  have _ : M.IsLocallyFree := hFLF.1
  have _ : M.IsFinitePresentation := hFLF.2
  have hFLF_pb : Scheme.Modules.isFiniteLocallyFree (Spec Γ(X, U))
      ((Scheme.Modules.pullback hU.fromSpec).obj M) :=
    ⟨Scheme.Modules.isLocallyFree_pullback hU.fromSpec M,
      Scheme.Modules.isFinitePresentation_pullback hU.fromSpec M⟩
  have hFLF_res : Scheme.Modules.isFiniteLocallyFree (Spec Γ(X, U)) (M.restrict hU.fromSpec) :=
    (Scheme.Modules.isFiniteLocallyFree (Spec Γ(X, U))).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app M).symm hFLF_pb
  have hproj_top : Module.Projective Γ(X, U) Γ(M.restrict hU.fromSpec, ⊤) :=
    (FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ ⟨M.restrict hU.fromSpec, hFLF_res⟩).2
  have _ : Module.Projective Γ(X, U) Γ(M, U) :=
    Module.Projective.of_equiv (M.fromSpecSectionsEquiv hU).symm
  have _ : Module.Flat Γ(X, U) Γ(M, U) := inferInstance
  let _ : Algebra R Γ(X, U) :=
    ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  have _ : Algebra.Smooth R Γ(X, U) := smooth_sections_of_isAffineOpen R U hU
  have _ : Module.Flat R Γ(X, U) := Algebra.Smooth.flat R Γ(X, U)
  let _ : Module R Γ(M, U) := Scheme.Modules.sectionsBaseModule R M U
  have _ : IsScalarTower R Γ(X, U) Γ(M, U) := .of_algebraMap_smul fun _ _ ↦ rfl
  exact Module.Flat.trans R Γ(X, U) Γ(M, U)

end AffineFlatness

/-! ### 3. Zariski's Lemma over `ℤ` and Existence of `W₂(κ)` Residue Lifts -/

section FiniteResidueFieldLift

/-- The ring of integers `ℤ` is a Jacobson ring: every nonzero prime ideal is maximal, and the
intersection of all maximal ideals `(p)` is `(0)`. -/
theorem isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases hbot : P = ⊥
  · subst hbot
    refine le_antisymm (fun x hx ↦ ?_) bot_le
    by_contra hx0
    obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hp_int.irreducible
    have hx_mem : x ∈ Ideal.span {(p : ℤ)} :=
      Ideal.mem_sInf.mp hx ⟨bot_le, hmax⟩
    have hdvd : (p : ℤ) ∣ x := Ideal.mem_span_singleton.mp hx_mem
    have hdvd_nat : p ∣ x.natAbs := Int.natCast_dvd.mp hdvd
    have hle : p ≤ x.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) hdvd_nat
    omega
  · have _ : P.IsMaximal := hP.isMaximal hbot
    exact Ideal.jacobson_eq_self_of_isMaximal

private lemma not_charZero_of_moduleFinite_int (κ : Type u) [Field κ] [Module.Finite ℤ κ] :
    ¬ CharZero κ := by
  intro hcz
  have hint : _root_.IsIntegral ℤ ((2 : κ)⁻¹) := Algebra.IsIntegral.isIntegral _
  obtain ⟨f, hmonic, heval⟩ := hint
  let n : ℕ := f.natDegree
  have htwo_ne : (2 : κ) ≠ 0 := by exact_mod_cast (by norm_num : (2 : ℤ) ≠ 0)
  have hmul : (2 : κ) ^ n * Polynomial.eval₂ (algebraMap ℤ κ) ((2 : κ)⁻¹) f = 0 := by
    rw [heval, mul_zero]
  rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum] at hmul
  have hsplit : (∑ i ∈ Finset.range (n + 1), (2 : κ) ^ n * ((f.coeff i : κ) * ((2 : κ)⁻¹) ^ i)) =
      (1 : κ) + (2 : κ) * (∑ i ∈ Finset.range n,
        (f.coeff i : κ) * (2 : κ) ^ (n - 1 - i)) := by
    rw [Finset.sum_range_succ, add_comm]
    congr 1
    · rw [hmonic.coeff_natDegree, Int.cast_one, one_mul, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero n htwo_ne)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hexp : n = 1 + (n - 1 - i) + i := by omega
      rw [inv_pow]
      have hpow : (2 : κ) ^ n * ((2 : κ) ^ i)⁻¹ = (2 : κ) * (2 : κ) ^ (n - 1 - i) := by
        conv_lhs => rw [hexp, pow_add, pow_add, pow_one]
        rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero i htwo_ne), mul_one]
      calc
        (2 : κ) ^ n * ((f.coeff i : κ) * ((2 : κ) ^ i)⁻¹)
            = (f.coeff i : κ) * ((2 : κ) ^ n * ((2 : κ) ^ i)⁻¹) := by ring
        _ = (f.coeff i : κ) * ((2 : κ) * (2 : κ) ^ (n - 1 - i)) := by rw [hpow]
        _ = (2 : κ) * ((f.coeff i : κ) * (2 : κ) ^ (n - 1 - i)) := by ring
  let m : ℤ := ∑ i ∈ Finset.range n, f.coeff i * (2 : ℤ) ^ (n - 1 - i)
  have hm_cast : ((1 + 2 * m : ℤ) : κ) = 0 := by
    have hcast : ((1 + 2 * m : ℤ) : κ) =
        (1 : κ) + (2 : κ) * (∑ i ∈ Finset.range n, (f.coeff i : κ) * (2 : κ) ^ (n - 1 - i)) := by
      simp [m]
    rw [hcast, ← hsplit]
    exact hmul
  have hm_zero : (1 + 2 * m : ℤ) = 0 := Int.cast_eq_zero.mp hm_cast
  omega

private lemma finite_of_moduleFinite_int_charP (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime]
    [CharP κ p] [Module.Finite ℤ κ] : Finite κ := by
  have hne : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := κ)
  let _ : Algebra (ZMod p) κ := ZMod.algebra κ p
  let f : (s → ZMod p) → κ := fun c ↦ ∑ x : s, c x • (x.1 : κ)
  have hsurj : Function.Surjective f := by
    intro y
    have hy : y ∈ Submodule.span ℤ (s : Set κ) := by rw [hs]; trivial
    rw [Submodule.mem_span_finset] at hy
    obtain ⟨g, _, rfl⟩ := hy
    refine ⟨fun x ↦ (g x.1 : ZMod p), ?_⟩
    dsimp only [f]
    rw [← Finset.sum_coe_sort s (fun x ↦ g x • x)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Algebra.smul_def, map_intCast, zsmul_eq_mul]
  exact Finite.of_surjective f hsurj

private lemma ker_w2ToRing_sq_eq_bot (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime]
    [CharP κ p] [PerfectRing κ p] :
    (RingHom.ker (w2ToRing p κ)) ^ 2 = ⊥ := by
  rw [sq, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  obtain ⟨a, rfl⟩ := (w2_mem_ker_toRing_iff κ p x).mp hx
  obtain ⟨b, rfl⟩ := (w2_mem_ker_toRing_iff κ p y).mp hy
  rw [Ideal.mem_bot]
  have hcalc : a * (p : W2 κ p) * (b * (p : W2 κ p)) = (a * b) * (p : W2 κ p) ^ 2 := by ring
  rw [hcalc, w2_p_sq_eq_zero κ p, mul_zero]

/-- **Existence of a finite perfect residue field of characteristic `p > d` with a `W₂(κ)`-lift**:
for any nontrivial smooth `ℤ`-algebra `A` in which `(d + 1)!` is invertible, there exist a maximal
ideal `𝔪 ⊂ A`, a prime `p > d`, a finite perfect residue field `κ = A ⧸ 𝔪` of characteristic `p`,
and a ring homomorphism `φW : A →+* W₂(κ)` lifting the quotient map `A →+* A ⧸ 𝔪`. -/
theorem exists_finite_residueField_w2Lift (A : Type u) [CommRing A] [Nontrivial A]
    [Algebra.Smooth ℤ A] (d : ℕ) (hd : IsUnit (((d + 1).factorial : ℕ) : A)) :
    ∃ (𝔪 : Ideal A) (_ : 𝔪.IsMaximal) (p : ℕ) (_ : Fact p.Prime)
      (_ : CharP (A ⧸ 𝔪) p) (_ : PerfectRing (A ⧸ 𝔪) p)
      (φW : A →+* W2 (A ⧸ 𝔪) p),
      d < p ∧ (w2ToRing p (A ⧸ 𝔪)).comp φW = Ideal.Quotient.mk 𝔪 := by
  have _ : IsJacobsonRing ℤ := isJacobsonRing_int
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal A
  let _ : Field (A ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have _ : Algebra.FiniteType ℤ (A ⧸ 𝔪) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ 𝔪) Ideal.Quotient.mk_surjective
  have _ : Module.Finite ℤ (A ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing ℤ (A ⧸ 𝔪)
  let p : ℕ := ringChar (A ⧸ 𝔪)
  have hp_char : CharP (A ⧸ 𝔪) p := ringChar.charP (A ⧸ 𝔪)
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0] at hp_char
    have _ : CharZero (A ⧸ 𝔪) := CharP.charP_to_charZero (A ⧸ 𝔪)
    exact not_charZero_of_moduleFinite_int (A ⧸ 𝔪) inferInstance
  have hp_prime : Nat.Prime p := (CharP.char_is_prime_or_zero (A ⧸ 𝔪) p).resolve_right hp_ne
  have _ : Fact p.Prime := ⟨hp_prime⟩
  have _ : ExpChar (A ⧸ 𝔪) p := ExpChar.prime hp_prime
  have _ : Finite (A ⧸ 𝔪) := finite_of_moduleFinite_int_charP (A ⧸ 𝔪) p
  have _ : PerfectRing (A ⧸ 𝔪) p := inferInstance
  have hdp : d < p := by
    have hunit_q : IsUnit (((d + 1).factorial : ℕ) : A ⧸ 𝔪) := by
      have hu := hd.map (Ideal.Quotient.mk 𝔪)
      simpa only [map_natCast] using hu
    have hne_q : (((d + 1).factorial : ℕ) : A ⧸ 𝔪) ≠ 0 := hunit_q.ne_zero
    have hndvd : ¬ p ∣ (d + 1).factorial := fun h ↦
      hne_q ((CharP.cast_eq_zero_iff (A ⧸ 𝔪) p _).mpr h)
    by_contra hle
    exact hndvd (Nat.dvd_factorial hp_prime.pos (by omega))
  let q : W2 (A ⧸ 𝔪) p →ₐ[ℤ] (A ⧸ 𝔪) :=
    { toRingHom := w2ToRing p (A ⧸ 𝔪)
      commutes' := fun n ↦ map_intCast (w2ToRing p (A ⧸ 𝔪)) n }
  have hker2 : (RingHom.ker q.toRingHom) ^ 2 = ⊥ := ker_w2ToRing_sq_eq_bot (A ⧸ 𝔪) p
  let φW_alg : A →ₐ[ℤ] W2 (A ⧸ 𝔪) p :=
    Algebra.FormallySmooth.liftOfSurjective (Ideal.Quotient.mkₐ ℤ 𝔪) q
      (w2ToRing_surjective (R := A ⧸ 𝔪) p) ⟨2, hker2⟩
  refine ⟨𝔪, h𝔪, p, inferInstance, hp_char, inferInstance, φW_alg.toRingHom, hdp, ?_⟩
  ext x
  exact Algebra.FormallySmooth.liftOfSurjective_apply (Ideal.Quotient.mkₐ ℤ 𝔪) q
    (w2ToRing_surjective (R := A ⧸ 𝔪) p) ⟨2, hker2⟩ x

end FiniteResidueFieldLift

end AlgebraicGeometry.Cohomology.DifferentialsBaseChange

end
