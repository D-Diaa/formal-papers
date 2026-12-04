/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import Mathlib.Data.Rat.Init
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.Polynomial.Basic
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.EtaleSheafExcision
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleCurveAffine
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleProjSpace
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.SmoothPairExcision
public import TauCeti.CategoryTheory.Sites.SheafCohomology.MayerVietoris
public import TauCeti.CategoryTheory.Sites.SheafCohomology.SectionsQuotient
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.SheafH
import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
/-!
# Geometric Hyperplane Purity ($d \le 1$) and Tate-Twist Trivialization
Unconditional foundations for hyperplane purity and Gysin isomorphisms in small étale cohomology
with $\mu_n^{\otimes i}$ over separably closed fields $\Omega$ ($n \in \Omega^\times$):
(1) Tate-twist trivialization $\mu_{n, X}^{\otimes i} \cong \mu_{n, X}$, $H^0_{\mathrm{ét}}$
acyclicity of connected $\Omega$-schemes, and `IsEtaleAffineAcyclic Ω 1 n hn`;
(2) Mayer–Vietoris torsor comparison, Leray-edge Mayer–Vietoris compatibility,
`lineBundleToEtaleGmH1_projLineO1`, degree-$1$ Leray–Hirsch bijectivity on $\mathbb{P}^1_\Omega$,
and unconditional `HasHyperplaneGysin Ω 0 n hn` and `HasHyperplaneGysin Ω 1 n hn`;
(3) closed ground witnesses and characteristic-$p$ sharpness.
All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
public noncomputable section
open CategoryTheory Abelian Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme TauCeti.CategoryTheory
open PaperLib.AlgebraicGeometry.Cohomology.Etale
open PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
open scoped TensorProduct PaperLib
universe u
namespace PaperLib
/-! ### 1. Tate-Twist Trivialization over Separably Closed Fields -/
section SepClosedTateTriv
private lemma isPrimitiveRoot_rootsOfUnity_of_fieldHom {Ω Ω' : Type u} [Field Ω] [Field Ω']
    {n : ℕ} {ζ : rootsOfUnity n Ω} (hζ : IsPrimitiveRoot (ζ.1 : Ω) n) (φ : Ω →+* Ω') :
    IsPrimitiveRoot ((restrictRootsOfUnity φ n ζ).1 : Ω') n :=
  hζ.map_of_injective φ.injective
private def rootsOfUnityFreeIso {Ω : Type u} [Field Ω] (n : ℕ) [NeZero n]
    (ζ : rootsOfUnity n Ω) (hζ : IsPrimitiveRoot (ζ.1 : Ω) n) :
    let _ := rootsOfUnityZModModule Ω n
    ModuleCat.of (ZModLift.{u} n) (ZModLift.{u} n) ≅
      ModuleCat.of (ZModLift.{u} n) (Additive (rootsOfUnity n Ω)) := by
  let _ := rootsOfUnityZModModule Ω n
  let φ : ZModLift.{u} n →ₗ[ZModLift.{u} n] Additive (rootsOfUnity n Ω) :=
    LinearMap.toSpanSingleton (ZModLift.{u} n) _ (Additive.ofMul ζ)
  have hφ_nat (m : ℕ) : (φ (m : ZModLift.{u} n)).toMul = ζ ^ m := by
    rw [show φ (m : ZModLift.{u} n) = m • φ 1 by rw [← map_nsmul, nsmul_eq_mul, mul_one],
      LinearMap.toSpanSingleton_apply_one]; rfl
  have hbij : Function.Bijective φ := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun c hc ↦ ULift.ext ?_, fun x ↦ ?_⟩
    · have hpow : (ζ.1 : Ω) ^ c.down.val = 1 := by
        have h1 : (φ c).toMul = 1 := congrArg Additive.toMul hc
        have h2 : (φ c).toMul = ζ ^ c.down.val := by
          conv_lhs => rw [zmodLift_eq_natCast c]; exact hφ_nat c.down.val
        rw [h2] at h1
        simpa [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val] using
          congrArg (fun a : rootsOfUnity n Ω ↦ (a.1 : Ω)) h1
      exact (ZMod.val_eq_zero c.down).mp
        (Nat.eq_zero_of_dvd_of_lt (hζ.dvd_of_pow_eq_one _ hpow) (ZMod.val_lt c.down))
    · obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' n _).mp x.toMul.2)
      refine ⟨(k : ZModLift.{u} n), Additive.toMul.injective <| Subtype.ext <| Units.ext ?_⟩
      rw [hφ_nat k, SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val, hk]
  exact @asIso _ _ _ _ (ModuleCat.ofHom φ) ((ConcreteCategory.isIso_iff_bijective _).mpr hbij)
/-- Pre-sheafification morphism `𝟙_ ⟶ (smallEtaleMuMod (Spec (.of Ω)) n).obj` sending `1 ↦ ζ`. -/
@[expose] def smallEtaleUnitToMuModSpecPre {Ω : Type u} [Field Ω] (n : ℕ) [NeZero n]
    (ζ : rootsOfUnity n Ω) :
    𝟙_ ((Spec (.of Ω)).Etaleᵒᵖ ⥤ ModuleCat.{u} (ZModLift.{u} n)) ⟶
      (smallEtaleMuMod (Spec (.of Ω)) n).obj :=
  let S := Spec (.of Ω); let Λ := ZModLift.{u} n
  let baseHom (U : S.Etale) : Ω →+* Γ(U.left, ⊤) :=
    (U.hom.appTop.hom).comp (Scheme.ΓSpecIso (.of Ω)).inv.hom
  { app U := let _ := rootsOfUnityZModModule Γ(U.unop.left, ⊤) n
      ModuleCat.ofHom (LinearMap.toSpanSingleton Λ _
        (Additive.ofMul (restrictRootsOfUnity (baseHom U.unop) n ζ)))
    naturality {U V} g := by
      let _ := rootsOfUnityZModModule Γ(U.unop.left, ⊤) n
      let _ := rootsOfUnityZModModule Γ(V.unop.left, ⊤) n
      refine ModuleCat.hom_ext <| LinearMap.ext fun r ↦ ?_
      let r' : Λ := r; let uζ : (smallEtaleMuMod S n).obj.obj U :=
        Additive.ofMul (restrictRootsOfUnity (baseHom U.unop) n ζ)
      let vζ : (smallEtaleMuMod S n).obj.obj V :=
        Additive.ofMul (restrictRootsOfUnity (baseHom V.unop) n ζ)
      have h1 : (smallEtaleMuMod S n).obj.map g uζ = vζ := by
        apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
        change g.unop.left.appTop (U.unop.hom.appTop ((Scheme.ΓSpecIso (.of Ω)).inv ζ.1.1)) =
          V.unop.hom.appTop ((Scheme.ΓSpecIso (.of Ω)).inv ζ.1.1)
        rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, MorphismProperty.Over.w g.unop]
      change r' • vζ = (smallEtaleMuMod S n).obj.map g (r' • uζ); rw [map_smul, h1] }
/-- Underlying morphism `𝟙_ ⟶ smallEtaleMuMod (Spec (.of Ω)) n` sending `1 ↦ ζ`. -/
@[expose] def smallEtaleUnitToMuModSpec {Ω : Type u} [Field Ω] (n : ℕ) [NeZero n]
    (ζ : rootsOfUnity n Ω) :
    𝟙_ (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} (ZModLift.{u} n))) ⟶
      smallEtaleMuMod (Spec (.of Ω)) n :=
  let S := Spec (.of Ω); let Λ := ZModLift.{u} n
  (Functor.Monoidal.εIso (presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} Λ))).hom ≫
    ((sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} Λ)).homEquiv _ _).symm
      (smallEtaleUnitToMuModSpecPre n ζ)
private lemma smallEtaleUnitToMuModSpec_stalk_cPre {Ω Ω' : Type u} [Field Ω] [Field Ω']
    [IsSepClosed Ω'] (n : ℕ) [NeZero n] (ζ : rootsOfUnity n Ω)
    (s : Spec (.of Ω') ⟶ Spec (.of Ω)) :
    (Functor.Monoidal.εIso (etaleStalk (ZModLift.{u} n) s)).hom ≫
        (etaleStalk (ZModLift.{u} n) s).map (smallEtaleUnitToMuModSpec n ζ) =
      Functor.LaxMonoidal.ε (Scheme.pointSmallEtale s).presheafFiber ≫
        (Scheme.pointSmallEtale s).presheafFiber.map (smallEtaleUnitToMuModSpecPre n ζ) := by
  let S := Spec (.of Ω); let Λ := ZModLift.{u} n; let Φs := Scheme.pointSmallEtale s
  let L := presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} Λ)
  let adj := sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} Λ)
  let cPre := smallEtaleUnitToMuModSpecPre n ζ
  let ψ : L.obj (𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ)) ⟶ smallEtaleMuMod S n :=
    (adj.homEquiv _ _).symm cPre
  have hε' : (Functor.Monoidal.εIso (etaleStalk Λ s)).hom ≫
      Φs.sheafFiber.map (Functor.Monoidal.εIso L).hom =
      Functor.LaxMonoidal.ε Φs.presheafFiber ≫
        Φs.presheafFiber.map (toSheafify S.smallEtaleTopology (𝟙_ _)) :=
    (Functor.LaxMonoidal.comp_ε L Φs.sheafFiber).symm.trans <|
      (Iso.eq_comp_inv ((Φs.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).app (𝟙_ _))).mpr
        (NatTrans.IsMonoidal.unit (τ := (Φs.presheafToSheafCompSheafFiberIso _).hom))
  have htri : toSheafify S.smallEtaleTopology (𝟙_ _) ≫ ψ.hom = cPre := by
    have h := adj.homEquiv_unit (𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ)) (smallEtaleMuMod S n) ψ
    rw [Equiv.apply_symm_apply] at h; exact h.symm
  dsimp only [smallEtaleUnitToMuModSpec]; rw [Functor.map_comp, ← Category.assoc, hε']
  exact (Category.assoc _ _ _).trans <| congrArg (Functor.LaxMonoidal.ε Φs.presheafFiber ≫ ·)
    ((Φs.presheafFiber.map_comp _ _).symm.trans (congrArg Φs.presheafFiber.map htri))
/-- When `ζ` is a primitive $n$-th root of unity and `IsUnit (n : Ω)`, `smallEtaleUnitToMuModSpec`
is an isomorphism of étale `ZModLift n`-module sheaves. -/
theorem isIso_smallEtaleUnitToMuModSpec {Ω : Type u} [Field Ω] (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Ω)) (ζ : rootsOfUnity n Ω) (hζ : IsPrimitiveRoot (ζ.1 : Ω) n) :
    IsIso (smallEtaleUnitToMuModSpec n ζ) := by
  let S := Spec (.of Ω); let Λ := ZModLift.{u} n; let φ := smallEtaleUnitToMuModSpec n ζ
  refine isIso_of_forall_isIso_etaleStalk φ fun Ω' _ _ s ↦ ?_
  let _ := rootsOfUnityZModModule Ω' n; let Φs := Scheme.pointSmallEtale s
  let fΩ : Ω →+* Ω' :=
    ((Scheme.ΓSpecIso (.of Ω)).inv ≫ s.appTop ≫ (Scheme.ΓSpecIso (.of Ω')).hom).hom
  let α : rootsOfUnity n Ω' := restrictRootsOfUnity fΩ n ζ
  have hα := isPrimitiveRoot_rootsOfUnity_of_fieldHom hζ fΩ
  let eT := etaleStalkMuIso s n (isUnitSpecOfField hn)
  have hmap1 : (((Functor.Monoidal.εIso (etaleStalk Λ s)).hom ≫
      (etaleStalk Λ s).map φ ≫ eT.hom) (1 : Λ)) = (rootsOfUnityFreeIso n α hα).hom (1 : Λ) := by
    let T := Scheme.Etale.mk (𝟙 S); let uT : Φs.fiber.obj T := Over.homMk s (Category.comp_id s)
    let cPre := smallEtaleUnitToMuModSpecPre n ζ
    have h1 : ((Functor.Monoidal.εIso (etaleStalk Λ s)).hom ≫ (etaleStalk Λ s).map φ) (1 : Λ) =
        Φs.toPresheafFiber T uT (smallEtaleMuMod S n).obj (cPre.app (op T) (1 : Λ)) := by
      rw [smallEtaleUnitToMuModSpec_stalk_cPre n ζ s]
      change Φs.presheafFiber.map cPre
        ((Functor.LaxMonoidal.ε (Φs.presheafFiber (A := ModuleCat.{u} Λ))) (1 : Λ)) = _
      rw [Φs.toPresheafFiber_ε T uT]
      exact ConcreteCategory.congr_hom (Φs.toPresheafFiber_naturality cPre T uT) (1 : Λ)
    have heT := etaleStalkMuIso_hom_toPresheafFiber s n (isUnitSpecOfField hn) T uT
      (cPre.app (op T) (1 : Λ))
    apply Additive.toMul.injective
    change (eT.hom (((Functor.Monoidal.εIso (etaleStalk Λ s)).hom ≫
      (etaleStalk Λ s).map φ) (1 : Λ))).toMul = _; rw [h1, heT]
    have hc1 : (cPre.app (op T) (1 : Λ)).toMul = restrictRootsOfUnity
        (((𝟙 S : S ⟶ S).appTop.hom).comp (Scheme.ΓSpecIso (.of Ω)).inv.hom) n ζ := by
      let _ := rootsOfUnityZModModule Γ(T.left, ⊤) n
      exact congrArg Additive.toMul (LinearMap.toSpanSingleton_apply_one Λ
        (Additive (rootsOfUnity n Γ(T.left, ⊤))) _)
    have hRHS1 : ((rootsOfUnityFreeIso n α hα).hom (1 : Λ)).toMul = α :=
      congrArg Additive.toMul (LinearMap.toSpanSingleton_apply_one Λ
        (Additive (rootsOfUnity n Ω')) (Additive.ofMul α))
    change restrictRootsOfUnity _ n (cPre.app (op T) (1 : Λ)).toMul =
      ((rootsOfUnityFreeIso n α hα).hom (1 : Λ)).toMul
    rw [hc1, hRHS1]; apply Subtype.ext; apply Units.ext
    change (Scheme.ΓSpecIso (.of Ω')).hom
        (s.appTop ((𝟙 S : S ⟶ S).appTop ((Scheme.ΓSpecIso (.of Ω)).inv ζ.1.1))) = _
    rw [Scheme.Hom.id_appTop]; rfl
  have hcomp : (Functor.Monoidal.εIso (etaleStalk Λ s)).hom ≫
      (etaleStalk Λ s).map φ ≫ eT.hom = (rootsOfUnityFreeIso n α hα).hom :=
    ModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
      rw [show r = r • (1 : Λ) from (mul_one r).symm, map_smul, map_smul, hmap1]
  have : IsIso ((Functor.Monoidal.εIso (etaleStalk Λ s)).hom ≫
      (etaleStalk Λ s).map φ ≫ eT.hom) := hcomp ▸ inferInstance
  have : IsIso ((etaleStalk Λ s).map φ ≫ eT.hom) :=
    IsIso.of_isIso_comp_left (Functor.Monoidal.εIso (etaleStalk Λ s)).hom _
  exact IsIso.of_isIso_comp_right _ eT.hom
/-- Given a primitive $n$-th root of unity $\zeta \in \mu_n(\Omega)$ over a field $\Omega$ with
$n \in \Omega^\times$, $(\mathbb{Z}/n\mathbb{Z})_{\mathrm{Spec}(\Omega)} \cong \mu_n$. -/
@[expose] def smallEtaleUnitIsoMuModSpec {Ω : Type u} [Field Ω] (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Ω)) (ζ : rootsOfUnity n Ω) (hζ : IsPrimitiveRoot (ζ.1 : Ω) n) :
    𝟙_ (Sheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u} (ZModLift.{u} n))) ≅
      smallEtaleMuMod (Spec (.of Ω)) n :=
  @asIso _ _ _ _ (smallEtaleUnitToMuModSpec n ζ) (isIso_smallEtaleUnitToMuModSpec n hn ζ hζ)
/-- Forward morphism of `smallEtaleUnitIsoMuModSpec`. -/
@[simp] lemma smallEtaleUnitIsoMuModSpec_hom {Ω : Type u} [Field Ω] (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Ω)) (ζ : rootsOfUnity n Ω) (hζ : IsPrimitiveRoot (ζ.1 : Ω) n) :
    (smallEtaleUnitIsoMuModSpec n hn ζ hζ).hom = smallEtaleUnitToMuModSpec n ζ := rfl
/-- Iterated tensor-power trivialization from a trivialization `𝟙_ ≅ M`. -/
@[expose] def sheafTensorPowerTrivIso {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    {M : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)}
    (e : 𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) ≅ M) :
    ∀ k : ℕ, sheafTensorPower M k ≅ 𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))
  | 0 => Iso.refl _
  | k + 1 => tensorIso (sheafTensorPowerTrivIso e k) e.symm ≪≫ λ_ _
/-- Zero-th tensor-power trivialization is the identity isomorphism. -/
@[simp] lemma sheafTensorPowerTrivIso_zero {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    {M : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)}
    (e : 𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) ≅ M) :
    sheafTensorPowerTrivIso e 0 = Iso.refl _ := rfl
/-- Recursive step of `sheafTensorPowerTrivIso`. -/
@[simp] lemma sheafTensorPowerTrivIso_succ {S : Scheme.{u}} {Λ : Type u} [CommRing Λ]
    {M : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)}
    (e : 𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) ≅ M) (k : ℕ) :
    sheafTensorPowerTrivIso e (k + 1) = tensorIso (sheafTensorPowerTrivIso e k) e.symm ≪≫ λ_ _ :=
  rfl
/-- Over separably closed $\Omega$ with $n \in \Omega^\times$, every Tate twist $\mu_n^{\otimes i}$
on $\mathrm{Spec}(\Omega)$ is isomorphic to $\mu_n$ in $\mathrm{Mod}_{\mathbb{Z}/n\mathbb{Z}}$. -/
@[expose] def smallEtaleTateTwistModIsoMuSpec (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (n : ℕ) [NeZero n] (hn : IsUnit (n : Ω)) (i : ℤ) :
    smallEtaleTateTwistMod (Spec (.of Ω)) n i ≅ smallEtaleMuMod (Spec (.of Ω)) n :=
  let hζ := exists_isPrimitiveRoot_of_isSepClosed n hn
  let ζ₀ : rootsOfUnity n Ω := ⟨Units.mk0 hζ.choose (hζ.choose_spec.ne_zero (NeZero.ne n)),
    (mem_rootsOfUnity' n _).mpr hζ.choose_spec.pow_eq_one⟩
  let e₁ := smallEtaleUnitIsoMuModSpec n hn ζ₀ hζ.choose_spec
  sheafTensorPowerTrivIso e₁ (tateTwistExponent n i) ≪≫ e₁
/-- Pullback of `smallEtaleTateTwistModIsoMuSpec` identifies $\mu_{n, X}^{\otimes i} \cong
\mu_{n, X}$ as $\mathbb{Z}/n\mathbb{Z}$-module sheaves. -/
@[expose] def smallEtaleTateTwistModIsoMu {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} (π : X ⟶ Spec (.of Ω)) (n : ℕ) [NeZero n] (hn : IsUnit (n : Ω)) (i : ℤ) :
    smallEtaleTateTwistMod X n i ≅ smallEtaleMuMod X n :=
  let hnS := isUnitSpecOfField hn
  (smallEtaleTateTwistModPullbackIso π n hnS i).symm ≪≫
    (π.smallEtalePullback (ModuleCat.{u} (ZModLift.{u} n))).mapIso
      (smallEtaleTateTwistModIsoMuSpec Ω n hn i) ≪≫ smallEtaleMuModPullbackIso π n hnS
/-- Over separably closed $\Omega$ ($n \in \Omega^\times$), every abelian étale Tate twist
$\mu_{n, X}^{\otimes i}$ on $X \to \mathrm{Spec}(\Omega)$ is isomorphic to $\mu_{n, X}$. -/
@[expose] def smallEtaleTateTwistIsoMu {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} (π : X ⟶ Spec (.of Ω)) (n : ℕ) [NeZero n] (hn : IsUnit (n : Ω)) (i : ℤ) :
    smallEtaleTateTwist X n i ≅ X.smallEtaleMu n :=
  (forgetModSheaf X (ZModLift.{u} n)).mapIso (smallEtaleTateTwistModIsoMu π n hn i) ≪≫
    smallEtaleMuModForgetIso X n
/-- Pullback along $\pi : X \to \mathrm{Spec}(\Omega)$ intertwines `smallEtaleTateTwistIsoMu`
with `smallEtaleTateTwistModIsoMuSpec`. -/
theorem smallEtaleTateTwistCohomologyPullback_isoMu {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} (π : X ⟶ Spec (.of Ω)) (n : ℕ) [NeZero n] (hn : IsUnit (n : Ω))
    (i : ℤ) (q : ℕ) (x : (smallEtaleTateTwist (Spec (.of Ω)) n i).H q) :
    Sheaf.H.map (smallEtaleTateTwistIsoMu π n hn i).hom q
        (smallEtaleTateTwistCohomologyPullback π n (isUnitSpecOfField hn) i q x) =
      smallEtaleMuCohomologyPullback π n q
        (Sheaf.H.map ((forgetModSheaf (Spec (.of Ω)) (ZModLift.{u} n)).map
          (smallEtaleTateTwistModIsoMuSpec Ω n hn i).hom ≫
          (smallEtaleMuModForgetIso (Spec (.of Ω)) n).hom) q x) := by
  let S := Spec (.of Ω); let Λ := ZModLift.{u} n; let hnS := isUnitSpecOfField hn
  let eS := smallEtaleTateTwistModIsoMuSpec Ω n hn i; let eX := smallEtaleTateTwistModIsoMu π n hn i
  let adj := π.smallEtaleAdjunction (ModuleCat.{u} Λ)
  let pf := π.smallEtalePushforward (ModuleCat.{u} Λ)
  have hMod : adj.homEquiv (smallEtaleTateTwistMod S n i) (smallEtaleTateTwistMod X n i)
        (smallEtaleTateTwistModPullbackIso π n hnS i).hom ≫ pf.map eX.hom =
      eS.hom ≫ smallEtaleMuModPushforwardHom π n := by
    apply (adj.homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_naturality_left_symm,
      Equiv.symm_apply_apply, ← smallEtaleMuModPullbackIso_hom π n hnS]
    dsimp only [eX, smallEtaleTateTwistModIsoMu, eS]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.hom_inv_id_assoc]; rfl
  let eSAb : smallEtaleTateTwist S n i ⟶ S.smallEtaleMu n :=
    (forgetModSheaf S Λ).map eS.hom ≫ (smallEtaleMuModForgetIso S n).hom
  have hAb : smallEtaleTateTwistPushforwardHom π n hnS i ≫
        (π.smallEtalePushforward AddCommGrpCat.{u}).map (smallEtaleTateTwistIsoMu π n hn i).hom =
      eSAb ≫ smallEtaleMuPushforwardHom π n := by
    ext ⟨U⟩ z
    change (smallEtaleMuModForgetIso X n).hom.hom.app (op (π.smallEtaleBaseChange.obj U))
        ((adj.homEquiv _ _ (smallEtaleTateTwistModPullbackIso π n hnS i).hom ≫
          pf.map eX.hom).hom.app (op U) z) =
      (smallEtaleMuPushforwardHom π n).hom.app (op U)
        ((smallEtaleMuModForgetIso S n).hom.hom.app (op U) (eS.hom.hom.app (op U) z))
    rw [hMod]; rfl
  change Sheaf.H.map (smallEtaleTateTwistIsoMu π n hn i).hom q
      (π.smallEtaleLerayEdge (smallEtaleTateTwist X n i) q
        (Sheaf.H.map (smallEtaleTateTwistPushforwardHom π n hnS i) q x)) =
    π.smallEtaleLerayEdge (X.smallEtaleMu n) q
      (Sheaf.H.map (smallEtaleMuPushforwardHom π n) q (Sheaf.H.map eSAb q x))
  rw [← π.smallEtaleLerayEdge_naturality, ← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, hAb]
private def connectedLocallyConstantAddEquiv (X A : Type u) [TopologicalSpace X]
    [ConnectedSpace X] [AddCommGroup A] : LocallyConstant X A ≃+ A where
  toFun c := c (Classical.arbitrary X); invFun w := LocallyConstant.const X w
  left_inv c := LocallyConstant.ext fun y ↦
    (congrFun (c.isLocallyConstant.eq_const (Classical.arbitrary X)) y).symm
  right_inv _ := rfl; map_add' _ _ := rfl
/-- For every connected scheme $X$ over a separably closed field $\Omega$ with
$n \in \Omega^\times$, pullback on $H^0_{\mathrm{ét}}$ of $\mu_n$ along
$\pi : X \to \mathrm{Spec}(\Omega)$ is bijective. -/
theorem bijective_smallEtaleMuCohomologyPullback_zero_of_connected {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] {X : Scheme.{u}} [ConnectedSpace X] (π : X ⟶ Spec (.of Ω))
    (n : ℕ) [NeZero n] (hn : IsUnit (n : Ω)) :
    Function.Bijective (smallEtaleMuCohomologyPullback π n 0) := by
  let S := Spec (.of Ω); let TS := Scheme.Etale.mk (𝟙 S); let TX := Scheme.Etale.mk (𝟙 X)
  let hTS := Scheme.Etale.mkIdTerminal S; let eX := smallEtaleMuIsoLocallyConstant π n hn
  let eS := smallEtaleMuIsoLocallyConstant (𝟙 S) n hn
  have _ : ConnectedSpace S := inferInstanceAs (ConnectedSpace (PrimeSpectrum Ω))
  let φ := (smallEtaleMuPushforwardHom π n).hom.app (op TS)
  have hbc : IsTerminal (π.smallEtaleBaseChange.obj TS) := by
    have : IsIso (pullback.snd (𝟙 S) π) :=
      MorphismProperty.pullback_snd (P := MorphismProperty.isomorphisms Scheme.{u}) (𝟙 S) π
        inferInstance
    have : IsIso (π.smallEtaleBaseChange.obj TS).hom :=
      Eq.mp (congrArg IsIso (Over.w (π.smallEtaleBaseChangeCompForgetIso.hom.app TS)))
        (@IsIso.comp_isIso _ _ _ _ _ _ _
          (Comma.leftIso (π.smallEtaleBaseChangeCompForgetIso.app TS)).isIso_hom ‹_›)
    exact IsTerminal.ofUniqueHom (fun W ↦ MorphismProperty.Over.homMk
      (W.hom ≫ inv (π.smallEtaleBaseChange.obj TS).hom) (by simp))
      (fun W f ↦ MorphismProperty.Over.Hom.ext <| (cancel_mono _).mp <|
        (MorphismProperty.Over.w f).trans (by simp))
  let eTerm : π.smallEtaleBaseChange.obj TS ≅ TX := hbc.uniqueUpToIso (Scheme.Etale.mkIdTerminal X)
  let pX := ((X.smallEtaleMu n).obj.mapIso eTerm.symm.op).addCommGroupIsoToAddEquiv
  let eqS := (((sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u}).mapIso eS).app
    (op TS)).addCommGroupIsoToAddEquiv.trans (connectedLocallyConstantAddEquiv S _)
  let eqX := pX.trans ((((sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u}).mapIso eX).app
    (op TX)).addCommGroupIsoToAddEquiv.trans (connectedLocallyConstantAddEquiv X _))
  have hφ_comp : ∀ w : Additive (rootsOfUnity n Ω), eqX (φ (eqS.symm w)) = w := fun w ↦ by
    have hSinv := smallEtaleMuIsoLocallyConstant_inv_const (𝟙 S) n hn TS w
    have hXinv : eqX.symm w = pX.symm (Additive.ofMul (restrictRootsOfUnity
        (((TX.hom ≫ π).appTop.hom).comp (Scheme.ΓSpecIso (.of Ω)).inv.hom) n w.toMul)) :=
      congrArg pX.symm (smallEtaleMuIsoLocallyConstant_inv_const π n hn TX w)
    have hφ_eq : pX (φ (eqS.symm w)) = Additive.ofMul (restrictRootsOfUnity
        (((TX.hom ≫ π).appTop.hom).comp (Scheme.ΓSpecIso (.of Ω)).inv.hom) n w.toMul) := by
      rw [show eqS.symm w = _ from hSinv]
      apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
      let p1 : (π.smallEtaleBaseChange.obj TS).left ⟶ S :=
        (Comma.leftIso (π.smallEtaleBaseChangeCompForgetIso.app TS)).hom ≫ pullback.fst (𝟙 S) π
      have hp1 : eTerm.inv.left ≫ p1 = TX.hom ≫ π := by
        have hpc : p1 = (π.smallEtaleBaseChange.obj TS).hom ≫ π :=
          (congrArg ((Comma.leftIso (π.smallEtaleBaseChangeCompForgetIso.app TS)).hom ≫ ·)
            ((Category.comp_id (pullback.fst (𝟙 S) π)).symm.trans pullback.condition)).trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ π) (Over.w (π.smallEtaleBaseChangeCompForgetIso.hom.app TS))))
        rw [hpc, ← Category.assoc, MorphismProperty.Over.w eTerm.inv]
      change eTerm.inv.left.appTop (p1.appTop ((𝟙 S ≫ 𝟙 S).appTop
          ((Scheme.ΓSpecIso (.of Ω)).inv w.toMul.1.1))) =
        (TX.hom ≫ π).appTop ((Scheme.ΓSpecIso (.of Ω)).inv w.toMul.1.1)
      rw [Category.comp_id, Scheme.Hom.id_appTop, ConcreteCategory.id_apply,
        ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, hp1]
    exact eqX.symm.injective ((eqX.symm_apply_apply _).trans
      (hXinv.symm ▸ (pX.injective ((pX.apply_symm_apply _).trans hφ_eq.symm).symm)))
  have hφ_bij : Function.Bijective φ := (Function.Bijective.of_comp_iff' eqX.bijective _).mp
    ((Function.Bijective.of_comp_iff (⇑eqX ∘ ⇑φ) eqS.symm.bijective).mp
      ((funext hφ_comp : ⇑eqX ∘ ⇑φ ∘ ⇑eqS.symm = id) ▸ Function.bijective_id))
  have hH_bij : Function.Bijective (Sheaf.H.map (smallEtaleMuPushforwardHom π n) 0) := by
    let e0S := Sheaf.H.equiv₀ (S.smallEtaleMu n) hTS
    let e0P := Sheaf.H.equiv₀ ((π.smallEtalePushforward AddCommGrpCat.{u}).obj (X.smallEtaleMu n))
      hTS
    exact (Function.Bijective.of_comp_iff' e0P.bijective _).mp
      ((funext fun z ↦ (Sheaf.H.equiv₀_naturality hTS _ z).symm :
        ⇑e0P ∘ ⇑(Sheaf.H.map (smallEtaleMuPushforwardHom π n) 0) = ⇑φ ∘ ⇑e0S) ▸
        hφ_bij.comp e0S.bijective)
  exact (π.bijective_smallEtaleLerayEdge_zero (X.smallEtaleMu n)).comp hH_bij
/-- For every connected scheme $X$ over a separably closed field $\Omega$ with
$n \in \Omega^\times$, pullback on $H^0_{\mathrm{ét}}$ of $\mu_n^{\otimes i}$ along
$\pi : X \to \mathrm{Spec}(\Omega)$ is bijective for every $i \in \mathbb{Z}$. -/
theorem bijective_smallEtaleTateTwistCohomologyPullback_zero_of_connected {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] {X : Scheme.{u}} [ConnectedSpace X] (π : X ⟶ Spec (.of Ω))
    (n : ℕ) [NeZero n] (hn : IsUnit (n : Ω)) (i : ℤ) :
    Function.Bijective (smallEtaleTateTwistCohomologyPullback π n (isUnitSpecOfField hn) i 0) := by
  let S := Spec (.of Ω); let Λ := ZModLift.{u} n
  let eX := ((Sheaf.functorH X.smallEtaleTopology 0).mapIso
    (smallEtaleTateTwistIsoMu π n hn i)).addCommGroupIsoToAddEquiv
  let eS := ((Sheaf.functorH S.smallEtaleTopology 0).mapIso
    ((forgetModSheaf S Λ).mapIso (smallEtaleTateTwistModIsoMuSpec Ω n hn i) ≪≫
      smallEtaleMuModForgetIso S n)).addCommGroupIsoToAddEquiv
  exact (Function.Bijective.of_comp_iff' eX.bijective _).mp
    ((funext fun x ↦ smallEtaleTateTwistCohomologyPullback_isoMu π n hn i 0 x :
      ⇑eX ∘ ⇑(smallEtaleTateTwistCohomologyPullback π n (isUnitSpecOfField hn) i 0) =
        ⇑(smallEtaleMuCohomologyPullback π n 0) ∘ ⇑eS) ▸
      (bijective_smallEtaleMuCohomologyPullback_zero_of_connected π n hn).comp eS.bijective)
/-- Unconditional $H^0_{\mathrm{ét}}$ acyclicity of $\mathbb{A}^d_\Omega$ for all $d \in \mathbb{N}$
and $i \in \mathbb{Z}$ over any separably closed field $\Omega$ with $n \in \Omega^\times$. -/
theorem bijective_affineSpaceToSpec_tateTwist_H0 (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (d n : ℕ) [NeZero n] (hn : IsUnit (n : Ω)) (i : ℤ) :
    Function.Bijective (smallEtaleTateTwistCohomologyPullback (affineSpaceToSpec Ω d) n
      (isUnitSpecOfField hn) i 0) :=
  bijective_smallEtaleTateTwistCohomologyPullback_zero_of_connected (affineSpaceToSpec Ω d) n hn i
/-- Unconditional étale acyclicity of the affine line $\mathbb{A}^1_\Omega$ over any separably
closed field $\Omega$ with $n \in \Omega^\times$. -/
theorem isEtaleAffineAcyclic_one (Ω : Type u) [Field Ω] [IsSepClosed Ω] (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Ω)) : IsEtaleAffineAcyclic Ω 1 n hn := by
  refine ⟨fun i q ↦ ?_, bijective_affineSpaceToSpec_tateTwist_H0 Ω 1 n hn⟩
  let e1 := smallEtaleTateTwistIsoMu (affineSpaceToSpec Ω 1) n hn i ≪≫
    smallEtaleMuIsoTwistOne (affineSpaceToSpec Ω 1) n hn
  exact @Equiv.subsingleton _ _
    ((Sheaf.functorH (affineSpaceScheme Ω 1).smallEtaleTopology (q + 1)).mapIso
      e1).addCommGroupIsoToAddEquiv.toEquiv
    (subsingleton_affineSpace_H_succ_muTwist_of_le_one Ω (le_refl 1) n hn 1 q)
end SepClosedTateTriv
/-! ### 2. Mayer–Vietoris Torsor Bridge and Unconditional $d = 0, 1$ Hyperplane Gysin -/
section MayerVietorisTorsorAndLowDim
/-- **Mayer–Vietoris torsor comparison**: for any abelian sheaf `F` on a site `(C, J)`, any
Mayer–Vietoris square `mv` with terminal covered object `mv.X₄`, and any `F`-torsor `P` with
local sections `p₂` over `mv.X₂` and `p₃` over `mv.X₃` satisfying `p₂|_{X₁} = g • p₃|_{X₁}`, the
cohomology class `equivSheafH F (mk P) ∈ H¹(F)` coincides with the Mayer–Vietoris connecting
class of `g`. -/
theorem mayerVietorisSectionClass_eq_equivSheafH_of_torsor {C : Type*} [Category.{u} C]
    {J : GrothendieckTopology C} [HasWeakSheafify J (Type u)] [HasSheafify J AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf J AddCommGrpCat.{u})] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [EnoughInjectives (Sheaf J AddCommGrpCat.{u})]
    (mv : J.MayerVietorisSquare) (hT : IsTerminal mv.X₄)
    (F : Sheaf J AddCommGrpCat.{u})
    (P : Sheaf.Torsor ((abelianSheafToGrpSheaf J).obj F))
    (p₂ : P.sheaf.obj.obj (op mv.X₂)) (p₃ : P.sheaf.obj.obj (op mv.X₃))
    (g : F.obj.obj (op mv.X₁))
    (hglue : P.sheaf.obj.map mv.f₁₂.op p₂ =
      abelianSheafToGrpSheafObjEquiv F (op mv.X₁) (.ofAdd g) • P.sheaf.obj.map mv.f₁₃.op p₃) :
    (F.cohomologyPresheafObjIsoH 1 hT).hom (mayerVietorisSectionClass mv F g) =
      Sheaf.NonabelianH1.equivSheafH F (Sheaf.NonabelianH1.mk P) := by
  let S := TauCeti.injectiveCokernelSequence F
  let hS := TauCeti.injectiveCokernelSequence_shortExact F
  obtain ⟨q₀, hq₀⟩ := Sheaf.H.δ_surjective hS 0 1 rfl inferInstance
    (Sheaf.NonabelianH1.equivSheafH F (Sheaf.NonabelianH1.mk P))
  let q := Sheaf.H.zeroMulEquivSections S.X₃ (.ofAdd q₀)
  have hmk : Sheaf.NonabelianH1.mk P = Sheaf.NonabelianH1.mk (hS.isGroupExtension.lifts q) := by
    apply (Sheaf.NonabelianH1.equivSheafH F).injective
    have hc := Sheaf.NonabelianH1.equivSheafH_connecting hS q
    rw [Sheaf.NonabelianH1.connecting_def] at hc
    rw [hc, MulEquiv.symm_apply_apply, toAdd_ofAdd, hq₀]
  obtain ⟨e⟩ := (Sheaf.NonabelianH1.mk_eq_mk_iff).mp hmk
  let lEq := hS.isGroupExtension.liftsObjEquiv q
  let b₂G := (lEq (op mv.X₂) (e.hom.hom.hom.app (op mv.X₂) p₂)).1
  let b₃G := (lEq (op mv.X₃) (e.hom.hom.hom.app (op mv.X₃) p₃)).1
  let eG (U : C) := abelianSheafToGrpSheafObjEquiv S.X₂ (op U)
  let b₂ : S.X₂.obj.obj (op mv.X₂) := ((eG mv.X₂).symm b₂G).toAdd
  let b₃ : S.X₂.obj.obj (op mv.X₃) := ((eG mv.X₃).symm b₃G).toAdd
  let qSec : S.X₃.obj.obj (op mv.X₄) := Sheaf.H.equiv₀ S.X₃ hT q₀
  have hqSec_eq (U : C) : ((abelianSheafToGrpSheafObjEquiv S.X₃ (op U)).symm (q.1 (op U))).toAdd =
      S.X₃.obj.map (hT.from U).op qSec := by
    let α := (sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv _ S.X₃ (Ext.addEquiv₀ q₀)
    have h1 : ((abelianSheafToGrpSheafObjEquiv S.X₃ (op U)).symm (q.1 (op U))).toAdd =
        α.app (op U) (ULift.up 1) := by
      rw [Sheaf.H.zeroMulEquivSections_apply_coe, MulEquiv.symm_apply_apply, toAdd_ofAdd]; rfl
    have hn := ConcreteCategory.congr_hom (α.naturality (hT.from U).op) (ULift.up 1)
    rw [Functor.const_obj_map] at hn
    change α.app (op U) ((𝟙 (AddCommGrpCat.of (ULift.{u} ℤ))) (ULift.up 1)) = _ at hn
    rw [ConcreteCategory.id_apply] at hn; exact h1.trans hn
  have hb_diff : S.X₂.obj.map mv.f₁₂.op b₂ - S.X₂.obj.map mv.f₁₃.op b₃ =
      S.f.hom.app (op mv.X₁) g := by
    have hmapG : ((abelianSheafToGrpSheaf J).obj S.X₂).obj.map mv.f₁₂.op b₂G =
        ((abelianSheafToGrpSheaf J).map S.f).hom.app (op mv.X₁)
          (abelianSheafToGrpSheafObjEquiv F (op mv.X₁) (.ofAdd g)) *
        ((abelianSheafToGrpSheaf J).obj S.X₂).obj.map mv.f₁₃.op b₃G := by
      have hn2 := congrArg (fun x ↦ (lEq (op mv.X₁) x).1)
        (NatTrans.naturality_apply e.hom.hom.hom mv.f₁₂.op p₂)
      have hn3 := congrArg (fun x ↦ (lEq (op mv.X₁) x).1)
        (NatTrans.naturality_apply e.hom.hom.hom mv.f₁₃.op p₃)
      have hgl := congrArg (fun x ↦ (lEq (op mv.X₁) (e.hom.hom.hom.app (op mv.X₁) x)).1) hglue
      rw [e.hom.map_smul, hS.isGroupExtension.liftsObjEquiv_smul] at hgl
      rw [hS.isGroupExtension.liftsObjEquiv_map] at hn2 hn3
      exact hn2.symm.trans (hgl.trans (congrArg (_ * ·) hn3))
    have htoAdd := congrArg (fun x ↦ ((eG mv.X₁).symm x).toAdd) hmapG
    rw [map_mul, toAdd_mul, abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv,
      MulEquiv.symm_apply_apply, toAdd_ofAdd] at htoAdd
    have hm12 := abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv S.X₂ mv.f₁₂.op
      ((eG mv.X₂).symm b₂G)
    have hm13 := abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv S.X₂ mv.f₁₃.op
      ((eG mv.X₃).symm b₃G)
    rw [MulEquiv.apply_symm_apply] at hm12 hm13
    rw [hm12, hm13, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, toAdd_ofAdd,
      toAdd_ofAdd] at htoAdd; exact sub_eq_of_eq_add htoAdd
  have hπ {U : C} (fU : U ⟶ mv.X₄) (pU : P.sheaf.obj.obj (op U)) :
      S.g.hom.app (op U) (((eG U).symm (lEq (op U) (e.hom.hom.hom.app (op U) pU)).1).toAdd) =
        S.X₃.obj.map fU.op qSec := by
    have h1 := abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv S.g (op U)
      ((eG U).symm (lEq (op U) (e.hom.hom.hom.app (op U) pU)).1)
    rw [MulEquiv.apply_symm_apply, (lEq (op U) _).2] at h1
    have h2 := congrArg (fun x ↦ ((abelianSheafToGrpSheafObjEquiv S.X₃ (op U)).symm x).toAdd) h1
    rw [MulEquiv.symm_apply_apply, toAdd_ofAdd] at h2
    rw [← h2, hqSec_eq U, hT.hom_ext (hT.from U) fU]
  let τ₁ := (freeYonedaSheafSectionsEquiv J mv.X₁ F).symm g
  let s₂ := (freeYonedaSheafSectionsEquiv J mv.X₂ S.X₂).symm b₂
  let s₃ := (freeYonedaSheafSectionsEquiv J mv.X₃ S.X₂).symm b₃
  let τ₃ := (freeYonedaSheafSectionsEquiv J mv.X₄ S.X₃).symm qSec
  let fY := freeYonedaSheafFunctor J; let secEq := freeYonedaSheafSectionsEquiv J
  let Φ : mv.shortComplex ⟶ S :=
    { τ₁, τ₂ := biprod.desc s₂ s₃, τ₃
      comm₁₂ := (secEq mv.X₁ S.X₂).injective <| by
        change secEq mv.X₁ S.X₂ (τ₁ ≫ S.f) = secEq mv.X₁ S.X₂
          (biprod.lift (fY.map mv.f₁₂) (-fY.map mv.f₁₃) ≫ biprod.desc s₂ s₃)
        rw [freeYonedaSheafSectionsEquiv_naturality_right, AddEquiv.apply_symm_apply,
          biprod.lift_desc, Preadditive.neg_comp, map_add, map_neg,
          freeYonedaSheafSectionsEquiv_naturality_left,
          freeYonedaSheafSectionsEquiv_naturality_left, AddEquiv.apply_symm_apply,
          AddEquiv.apply_symm_apply, ← sub_eq_add_neg, hb_diff]
      comm₂₃ := biprod.hom_ext' _ _ ((secEq mv.X₂ S.X₃).injective <| by
          change secEq mv.X₂ S.X₃ (biprod.inl ≫ biprod.desc s₂ s₃ ≫ S.g) =
            secEq mv.X₂ S.X₃ (biprod.inl ≫ biprod.desc (fY.map mv.f₂₄) (fY.map mv.f₃₄) ≫ τ₃)
          rw [biprod.inl_desc_assoc, biprod.inl_desc_assoc,
            freeYonedaSheafSectionsEquiv_naturality_right,
            freeYonedaSheafSectionsEquiv_naturality_left, AddEquiv.apply_symm_apply,
            AddEquiv.apply_symm_apply, hπ mv.f₂₄ p₂])
        ((secEq mv.X₃ S.X₃).injective <| by
          change secEq mv.X₃ S.X₃ (biprod.inr ≫ biprod.desc s₂ s₃ ≫ S.g) =
            secEq mv.X₃ S.X₃ (biprod.inr ≫ biprod.desc (fY.map mv.f₂₄) (fY.map mv.f₃₄) ≫ τ₃)
          rw [biprod.inr_desc_assoc, biprod.inr_desc_assoc,
            freeYonedaSheafSectionsEquiv_naturality_right,
            freeYonedaSheafSectionsEquiv_naturality_left, AddEquiv.apply_symm_apply,
            AddEquiv.apply_symm_apply, hπ mv.f₃₄ p₃]) }
  have hnat := ShortComplex.ShortExact.extClass_naturality mv.shortComplex_shortExact hS Φ
  have hτ3 : hT.freeYonedaSheafIsoConstant.inv ≫ τ₃ = Ext.addEquiv₀ q₀ :=
    ((constantSheafAdj J AddCommGrpCat.{u} hT).homEquiv _ _).injective <|
      (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective <|
        (hT.freeYonedaSheafSectionsEquiv_inv_comp S.X₃ τ₃).trans (AddEquiv.apply_symm_apply _ _)
  have hτ1 : (cohomologyZeroSectionsEquiv F mv.X₁).symm g = Ext.mk₀ τ₁ :=
    (cohomologyZeroSectionsEquiv F mv.X₁).injective <|
      (AddEquiv.apply_symm_apply _ g).trans <|
        ((freeYonedaSheafSectionsEquiv J mv.X₁ F).apply_symm_apply g).symm.trans <|
          (congrArg (freeYonedaSheafSectionsEquiv J mv.X₁ F) (show Ext.addEquiv₀ (Ext.mk₀ τ₁) = τ₁
            from Ext.addEquiv₀.apply_symm_apply τ₁).symm).trans
            (cohomologyZeroSectionsEquiv_apply F mv.X₁ (Ext.mk₀ τ₁)).symm
  rw [← hq₀, Sheaf.cohomologyPresheafObjIsoH_hom_apply, mayerVietorisSectionClass_apply, hτ1]
  simp only [Sheaf.H.δ, AddMonoidHom.flip_apply, Ext.bilinearComp_apply_apply]
  change (Ext.mk₀ hT.freeYonedaSheafIsoConstant.inv).comp
      (mv.shortComplex_shortExact.extClass.comp (Ext.mk₀ Φ.τ₁) (add_zero 1)) (zero_add 1) =
    q₀.comp hS.extClass (zero_add 1)
  rw [hnat]
  change (Ext.mk₀ hT.freeYonedaSheafIsoConstant.inv).comp
      ((Ext.mk₀ τ₃).comp hS.extClass (zero_add 1)) (zero_add 1) =
    q₀.comp hS.extClass (zero_add 1)
  rw [← Ext.comp_assoc (Ext.mk₀ hT.freeYonedaSheafIsoConstant.inv) (Ext.mk₀ τ₃) hS.extClass
    (zero_add 0) (zero_add 1) (zero_add 1), Ext.mk₀_comp_mk₀, hτ3, Ext.mk₀_addEquiv₀_apply]
section LerayMV
private abbrev Ab := AddCommGrpCat.{u}
variable {C : Type*} [Category.{u} C] {D : Type*} [Category.{u} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasWeakSheafify J (Type u)] [HasWeakSheafify K (Type u)]
  [HasSheafify J Ab.{u}] [HasSheafify K Ab.{u}]
  (u : C ⥤ D) [u.IsContinuous J K] [(u.sheafPushforwardContinuous Ab.{u} J K).IsRightAdjoint]
omit [HasWeakSheafify J (Type u)] [HasWeakSheafify K (Type u)] in
private lemma lerayEdge_mayerVietoris_constIso
    (eZ : (constantSheaf K Ab.{u}).obj (.of (ULift ℤ)) ⟶
      (u.sheafPullback Ab.{u} J K).obj ((constantSheaf J Ab.{u}).obj (.of (ULift ℤ))))
    (heZ : u.sheafPullbackConstantSheafHom Ab.{u} J K (.of (ULift ℤ)) ≫ eZ = 𝟙 _)
    (heZ' : eZ ≫ u.sheafPullbackConstantSheafHom Ab.{u} J K (.of (ULift ℤ)) = 𝟙 _)
    {X₄ : C} {Y₄ : D} (hTC : IsTerminal X₄) (hTD : IsTerminal Y₄) (τ₄ : Y₄ ⟶ u.obj X₄) :
    hTD.freeYonedaSheafIsoConstant.inv ≫
        (freeYonedaSheafFunctor K).map τ₄ ≫ (u.freeYonedaSheafToSheafPullback J K).app X₄ =
      eZ ≫ (u.sheafPullback Ab.{u} J K).map hTC.freeYonedaSheafIsoConstant.inv := by
  let pb := u.sheafPullback Ab.{u} J K; let pf := u.sheafPushforwardContinuous Ab.{u} J K
  let adj := u.sheafAdjunctionContinuous Ab.{u} J K; let c := u.freeYonedaSheafToSheafPullback J K
  let Zk := (constantSheaf K Ab.{u}).obj (.of (ULift ℤ))
  let pHom : pb.obj ((constantSheaf J Ab.{u}).obj (.of (ULift ℤ))) ⟶ Zk :=
    u.sheafPullbackConstantSheafHom Ab.{u} J K (.of (ULift ℤ))
  have : IsIso pHom := ⟨eZ, heZ, heZ'⟩
  have hcomp : ((freeYonedaSheafFunctor K).map τ₄ ≫ c.app X₄) ≫
        pb.map hTC.freeYonedaSheafIsoConstant.hom ≫ pHom = hTD.freeYonedaSheafIsoConstant.hom := by
    apply (freeYonedaSheafSectionsEquiv K Y₄ Zk).injective
    let φ : pb.obj ((freeYonedaSheafFunctor J).obj X₄) ⟶ Zk :=
      pb.map hTC.freeYonedaSheafIsoConstant.hom ≫ pHom
    have hsec : freeYonedaSheafSectionsEquiv K (u.obj X₄) Zk (c.app X₄ ≫ φ) =
        freeYonedaSheafSectionsEquiv J X₄ (pf.obj Zk) (adj.homEquiv _ _ φ) := by
      rw [freeYonedaSheafSectionsEquiv_naturality_right,
        Functor.freeYonedaSheafSectionsEquiv_freeYonedaSheafToSheafPullback_app,
        Adjunction.homEquiv_unit, ← Category.id_comp (adj.unit.app _ ≫ _),
        freeYonedaSheafSectionsEquiv_naturality_right]
      exact (ConcreteCategory.comp_apply _ _ _).symm
    have hLHS : freeYonedaSheafSectionsEquiv K Y₄ Zk
          (((freeYonedaSheafFunctor K).map τ₄ ≫ c.app X₄) ≫ φ) =
        Zk.obj.map τ₄.op (freeYonedaSheafSectionsEquiv J X₄ (pf.obj Zk) (adj.homEquiv _ _ φ)) :=
      (congrArg (freeYonedaSheafSectionsEquiv K Y₄ Zk) (Category.assoc _ _ _)).trans <|
        (freeYonedaSheafSectionsEquiv_naturality_left K τ₄ Zk _).trans
          (congrArg (Zk.obj.map τ₄.op) hsec)
    have hmid : freeYonedaSheafSectionsEquiv J X₄ (pf.obj Zk) (adj.homEquiv _ _ φ) =
        ((sheafificationAdjunction K Ab.{u}).homEquiv ((Functor.const Dᵒᵖ).obj (.of (ULift ℤ))) Zk
          (𝟙 Zk)).app (op (u.obj X₄)) (ULift.up 1) := by
      rw [show adj.homEquiv _ _ φ = hTC.freeYonedaSheafIsoConstant.hom ≫ adj.homEquiv _ _ pHom
            from adj.homEquiv_naturality_left hTC.freeYonedaSheafIsoConstant.hom pHom,
        ← hTC.freeYonedaSheafSectionsEquiv_inv_comp, Iso.inv_hom_id_assoc]
      have hnatC := u.homEquiv_sheafPullbackConstantSheafHom_comp Ab.{u} J K (.of (ULift ℤ)) (𝟙 Zk)
      exact (congrArg (fun g ↦ ((sheafificationAdjunction J Ab.{u}).homEquiv _ _
          (adj.homEquiv _ _ g)).app (op X₄) (ULift.up (1 : ℤ))) (Category.comp_id pHom).symm).trans
        (congrArg (fun α ↦ α.app (op X₄) (ULift.up (1 : ℤ))) hnatC)
    have hRHS : freeYonedaSheafSectionsEquiv K Y₄ Zk hTD.freeYonedaSheafIsoConstant.hom =
        ((sheafificationAdjunction K Ab.{u}).homEquiv ((Functor.const Dᵒᵖ).obj (.of (ULift ℤ))) Zk
          (𝟙 Zk)).app (op Y₄) (ULift.up 1) := by
      rw [← hTD.freeYonedaSheafSectionsEquiv_inv_comp, Iso.inv_hom_id]; rfl
    change freeYonedaSheafSectionsEquiv K Y₄ Zk
        (((freeYonedaSheafFunctor K).map τ₄ ≫ c.app X₄) ≫ φ) = _
    rw [hLHS, hmid, hRHS]
    exact (ConcreteCategory.congr_hom (((sheafificationAdjunction K Ab.{u}).homEquiv
      ((Functor.const Dᵒᵖ).obj (.of (ULift ℤ))) Zk (𝟙 Zk)).naturality τ₄.op) (ULift.up 1)).symm
  rw [← cancel_mono (pb.map hTC.freeYonedaSheafIsoConstant.hom ≫ pHom), Category.assoc,
    Category.assoc]
  exact ((by rw [hcomp, Iso.inv_hom_id] : hTD.freeYonedaSheafIsoConstant.inv ≫
      ((freeYonedaSheafFunctor K).map τ₄ ≫ c.app X₄) ≫
      pb.map hTC.freeYonedaSheafIsoConstant.hom ≫ pHom = 𝟙 _).trans
    (by rw [← pb.map_comp_assoc, Iso.inv_hom_id, pb.map_id, Category.id_comp]; exact heZ' :
      eZ ≫ pb.map hTC.freeYonedaSheafIsoConstant.inv ≫
        pb.map hTC.freeYonedaSheafIsoConstant.hom ≫ pHom = 𝟙 _).symm)
omit [HasWeakSheafify J (Type u)] [HasWeakSheafify K (Type u)] in
private lemma lerayEdge_cohomologyPresheafObjIsoH [HasExt.{u} (Sheaf J Ab.{u})]
    [HasExt.{u} (Sheaf K Ab.{u})] [PreservesFiniteLimits (u.sheafPullback Ab.{u} J K)]
    (eZ : (constantSheaf K Ab.{u}).obj (.of (ULift ℤ)) ⟶
      (u.sheafPullback Ab.{u} J K).obj ((constantSheaf J Ab.{u}).obj (.of (ULift ℤ))))
    {X₄ : C} {Y₄ : D} (hTC : IsTerminal X₄) (hTD : IsTerminal Y₄) (τ₄ : Y₄ ⟶ u.obj X₄)
    (hZ : hTD.freeYonedaSheafIsoConstant.inv ≫
        (freeYonedaSheafFunctor K).map τ₄ ≫ (u.freeYonedaSheafToSheafPullback J K).app X₄ =
      eZ ≫ (u.sheafPullback Ab.{u} J K).map hTC.freeYonedaSheafIsoConstant.inv)
    (G : Sheaf K Ab.{u}) (x : ((u.sheafPushforwardContinuous Ab.{u} J K).obj G).H' 1 X₄) :
    Sheaf.H.lerayEdge (u.sheafAdjunctionContinuous Ab.{u} J K) eZ G 1
        ((((u.sheafPushforwardContinuous Ab.{u} J K).obj G).cohomologyPresheafObjIsoH 1 hTC).hom x)
      = (G.cohomologyPresheafObjIsoH 1 hTD).hom
        (((Sheaf.cohomologyPresheafFunctor K 1).map
            ((u.sheafAdjunctionContinuous Ab.{u} J K).counit.app G)).app (op Y₄)
          (Sheaf.H'.pullback (u.sheafPullback Ab.{u} J K)
            (u.freeYonedaSheafToSheafPullback J K) _ 1 τ₄ x)) := by
  let pb := u.sheafPullback Ab.{u} J K; let pf := u.sheafPushforwardContinuous Ab.{u} J K
  let adj := u.sheafAdjunctionContinuous Ab.{u} J K; let c := u.freeYonedaSheafToSheafPullback J K
  have _ : pb.Additive := adj.left_adjoint_additive
  have _ : PreservesFiniteColimits pb :=
    have : PreservesColimitsOfSize.{0, 0} pb := adj.leftAdjoint_preservesColimits; inferInstance
  let xE : Abelian.Ext ((freeYonedaSheafFunctor J).obj X₄) (pf.obj G) 1 := x
  have hcou_ext : (((Sheaf.cohomologyPresheafFunctor K 1).map (adj.counit.app G)).app (op Y₄)
        (Sheaf.H'.pullback pb c (pf.obj G) 1 τ₄ x) :
        Abelian.Ext ((freeYonedaSheafFunctor K).obj Y₄) G 1) =
      ((Ext.mk₀ ((freeYonedaSheafFunctor K).map τ₄ ≫ c.app X₄)).comp
        (xE.mapExactFunctor pb) (zero_add 1)).comp (Ext.mk₀ (adj.counit.app G)) (add_zero 1) :=
    (Sheaf.cohomologyPresheafFunctor_map_app_apply (adj.counit.app G) 1 Y₄ _).trans <|
      congrArg (·.comp (Ext.mk₀ (adj.counit.app G)) (add_zero 1))
        (Sheaf.H'.pullback_apply pb c (pf.obj G) 1 τ₄ x)
  rw [Sheaf.H.lerayEdge_apply, Sheaf.H.map_apply, Sheaf.H.pullback_apply,
    Sheaf.cohomologyPresheafObjIsoH_hom_apply, Sheaf.cohomologyPresheafObjIsoH_hom_apply]
  change ((Ext.mk₀ eZ).comp (((Ext.mk₀ hTC.freeYonedaSheafIsoConstant.inv).comp xE
      (zero_add 1)).mapExactFunctor pb) (zero_add 1)).comp (Ext.mk₀ (adj.counit.app G))
      (add_zero 1) = (Ext.mk₀ hTD.freeYonedaSheafIsoConstant.inv).comp
      (((Sheaf.cohomologyPresheafFunctor K 1).map (adj.counit.app G)).app (op Y₄)
        (Sheaf.H'.pullback pb c (pf.obj G) 1 τ₄ x)) (zero_add 1)
  rw [hcou_ext, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc (Ext.mk₀ eZ) (Ext.mk₀ (pb.map hTC.freeYonedaSheafIsoConstant.inv)) _
      (zero_add 0) (zero_add 1) (zero_add 1), Ext.mk₀_comp_mk₀, ← hZ,
    ← Ext.mk₀_comp_mk₀ hTD.freeYonedaSheafIsoConstant.inv,
    Ext.comp_assoc (Ext.mk₀ hTD.freeYonedaSheafIsoConstant.inv)
      (Ext.mk₀ ((freeYonedaSheafFunctor K).map τ₄ ≫ c.app X₄)) _ (zero_add 0) (zero_add 1)
      (zero_add 1), Ext.comp_assoc (Ext.mk₀ hTD.freeYonedaSheafIsoConstant.inv) _
      (Ext.mk₀ (adj.counit.app G)) (zero_add 1) (add_zero 1) (zero_add 1)]
/-- **Leray-edge Mayer–Vietoris comparison**: for a continuous functor `u : C ⥤ D` whose sheaf
pullback is exact and preserves the constant sheaf $\mathbb{Z}$, and any morphism of
Mayer–Vietoris squares $\psi : \mathrm{mv}_D \to u(\mathrm{mv}_C)$ between squares with terminal
covered objects, the Leray edge map $H^1(C, u_* G) \to H^1(D, G)$ intertwines the Mayer–Vietoris
connecting homomorphisms. -/
theorem lerayEdge_mayerVietorisSectionClass [HasExt.{u} (Sheaf J Ab.{u})]
    [HasExt.{u} (Sheaf K Ab.{u})] [PreservesFiniteLimits (u.sheafPullback Ab.{u} J K)]
    (eZ : (constantSheaf K Ab.{u}).obj (.of (ULift ℤ)) ⟶
      (u.sheafPullback Ab.{u} J K).obj ((constantSheaf J Ab.{u}).obj (.of (ULift ℤ))))
    (heZ : u.sheafPullbackConstantSheafHom Ab.{u} J K (.of (ULift ℤ)) ≫ eZ = 𝟙 _)
    (heZ' : eZ ≫ u.sheafPullbackConstantSheafHom Ab.{u} J K (.of (ULift ℤ)) = 𝟙 _)
    (mvC : J.MayerVietorisSquare) (mvD : K.MayerVietorisSquare)
    (hTC : IsTerminal mvC.X₄) (hTD : IsTerminal mvD.X₄)
    (ψ : mvD.toSquare ⟶ mvC.toSquare.map u) (G : Sheaf K Ab.{u})
    (g : ((u.sheafPushforwardContinuous Ab.{u} J K).obj G).obj.obj (op mvC.X₁)) :
    Sheaf.H.lerayEdge (u.sheafAdjunctionContinuous Ab.{u} J K) eZ G 1
        ((((u.sheafPushforwardContinuous Ab.{u} J K).obj G).cohomologyPresheafObjIsoH 1 hTC).hom
          (mayerVietorisSectionClass mvC _ g)) =
      (G.cohomologyPresheafObjIsoH 1 hTD).hom
        (mayerVietorisSectionClass mvD G (G.obj.map ψ.τ₁.op g)) := by
  let pb := u.sheafPullback Ab.{u} J K; let pf := u.sheafPushforwardContinuous Ab.{u} J K
  let adj := u.sheafAdjunctionContinuous Ab.{u} J K; let c := u.freeYonedaSheafToSheafPullback J K
  let τ₁ := ψ.τ₁; let τ₄ := ψ.τ₄; have _ : pb.Additive := adj.left_adjoint_additive
  have _ : PreservesFiniteColimits pb :=
    have : PreservesColimitsOfSize.{0, 0} pb := adj.leftAdjoint_preservesColimits; inferInstance
  have hZ := lerayEdge_mayerVietoris_constIso u eZ heZ heZ' hTC hTD τ₄
  refine (lerayEdge_cohomologyPresheafObjIsoH u eZ hTC hTD τ₄ hZ G _).trans ?_
  have hδ := ConcreteCategory.congr_hom
    (Sheaf.H'.δ_comp_pullback pb c mvC mvD ψ (pf.obj G) 0 1 rfl)
    ((cohomologyZeroSectionsEquiv (pf.obj G) mvC.X₁).symm g)
  have hcou : ((Sheaf.cohomologyPresheafFunctor K 0).map (adj.counit.app G)).app (op mvD.X₁)
        (Sheaf.H'.pullback pb c (pf.obj G) 0 τ₁
          ((cohomologyZeroSectionsEquiv (pf.obj G) mvC.X₁).symm g)) =
      (cohomologyZeroSectionsEquiv G mvD.X₁).symm (G.obj.map τ₁.op g) := by
    apply (cohomologyZeroSectionsEquiv G mvD.X₁).injective
    rw [AddEquiv.apply_symm_apply, cohomologyZeroSectionsEquiv_naturality_right]
    change (adj.counit.app G).hom.app (op mvD.X₁) (cohomologyZeroSectionsEquiv (pb.obj (pf.obj G))
      mvD.X₁ (Sheaf.H'.pullback pb c (pf.obj G) 0 τ₁
        ((cohomologyZeroSectionsEquiv (pf.obj G) mvC.X₁).symm g))) = _
    rw [Sheaf.H'.cohomologyZeroSectionsEquiv_pullback_sheafPullback u (pf.obj G) τ₁,
      AddEquiv.apply_symm_apply]
    exact (NatTrans.naturality_apply (adj.counit.app G).hom τ₁.op _).trans
      (congrArg (G.obj.map τ₁.op) (ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (·.hom) (adj.right_triangle_components G)) (op mvC.X₁)) g))
  have hnatR := ConcreteCategory.congr_hom
    (mvD.δ_naturality_right (pb.obj (pf.obj G)) (adj.counit.app G) 0 1 rfl)
    (Sheaf.H'.pullback pb c (pf.obj G) 0 τ₁
      ((cohomologyZeroSectionsEquiv (pf.obj G) mvC.X₁).symm g))
  rw [mayerVietorisSectionClass_apply, mayerVietorisSectionClass_apply]
  exact congrArg (G.cohomologyPresheafObjIsoH 1 hTD).hom <|
    (congrArg (((Sheaf.cohomologyPresheafFunctor K 1).map (adj.counit.app G)).app (op mvD.X₄))
      hδ).trans (hnatR.trans (congrArg (mvD.δ G 0 1 rfl) hcou))
end LerayMV
private lemma nonvanishingLocus_projLine_coord (Ω : Type u) [Field Ω] (i : Fin 2) :
    let U := (projectiveLine.polynomialChartι Ω i).opensRange
    (Proj.twistingSheaf (projSpaceGrading Ω 2) 1).nonvanishingLocus
      (Proj.toTwistingSheaf (projSpaceGrading Ω 2) rfl U
        ⟨projectiveLine.coord Ω i, projectiveLine.coord_mem Ω i⟩) = U := by
  intro U; let 𝒜 := projSpaceGrading Ω 2; let c := projectiveLine.coord Ω i
  have hc := projectiveLine.coord_mem Ω i; have hU := projectiveLine.opensRange_polynomialChartι Ω i
  let s := Proj.toTwistingSheaf 𝒜 rfl U ⟨c, hc⟩
  refine le_antisymm ((Proj.twistingSheaf 𝒜 1).nonvanishingLocus_le s)
    ((Scheme.Modules.le_nonvanishingLocus_iff s (𝟙 U)).mpr fun W j ↦ ?_)
  have hW : W ≤ Proj.basicOpen 𝒜 c := j.le.trans hU.le
  let invSec : Γ(Proj.twistingSheaf 𝒜 (-1), W) := Proj.twistingSheaf.const (i := 1) (j := 0)
    (by norm_num) (1 : SymmetricAlgebra Ω (Fin 2 → Ω)) c SetLike.GradedOne.one_mem hc W hW
  let invFun (m : Γ(Proj.twistingSheaf 𝒜 1, W)) : Γ(Proj 𝒜, W) :=
    (Proj.sectionsLinearEquivTwistingSheafZero 𝒜 W).symm
      (Proj.twistingSheaf.mul 𝒜 W (-1) 1 invSec m)
  have hmul (x : W) : let p : ProjectiveSpectrum 𝒜 := x.1; let _ := p.isPrime
      Localization.mk (1 : SymmetricAlgebra Ω (Fin 2 → Ω))
          (⟨c, hW x.2⟩ : p.asHomogeneousIdeal.toIdeal.primeCompl) * Localization.mk c 1 = 1 :=
    (Localization.mk_mul ..).trans <| by
      let p : ProjectiveSpectrum 𝒜 := x.1; let _ := p.isPrime
      simpa only [one_mul, mul_one] using
        Localization.mk_self (⟨c, hW x.2⟩ : p.asHomogeneousIdeal.toIdeal.primeCompl)
  refine Function.bijective_iff_has_inverse.mpr ⟨invFun, fun r ↦ ?_, fun m ↦ ?_⟩
  · apply (Proj.sectionsLinearEquivTwistingSheafZero 𝒜 W).injective
    rw [LinearEquiv.apply_symm_apply]; refine Proj.twistingSheaf.ext fun x ↦ ?_
    change Localization.mk 1 _ * ((r.1 x).val * Localization.mk c 1) = (r.1 x).val
    rw [mul_left_comm, hmul x, mul_one]
  · refine Proj.twistingSheaf.ext fun x ↦ ?_
    change (((Proj.sectionsLinearEquivTwistingSheafZero 𝒜 W).symm
        (Proj.twistingSheaf.mul 𝒜 W (-1) 1 invSec m)).1 x).val * Localization.mk c 1 = m.1 x
    rw [Proj.sectionsLinearEquivTwistingSheafZero_symm_apply_val]
    change (Localization.mk 1 _ * m.1 x) * Localization.mk c 1 = m.1 x
    rw [mul_right_comm, hmul x, one_mul]
private lemma projLineTransitionUnit_chart (Ω : Type u) [Field Ω]
    (a0 : HomogeneousLocalization.Away (projSpaceGrading Ω 2) (projectiveLine.coord Ω 0))
    (hle0 : (⊤ : (Spec (.of (HomogeneousLocalization.Away (projSpaceGrading Ω 2)
      (projectiveLine.coord Ω 0)))).Opens) ≤
      projectiveLine.awayι Ω 0 ⁻¹ᵁ (projectiveLine.polynomialChartι Ω 0).opensRange) :
    let P1 := projectiveLine Ω; let 𝒜 := projSpaceGrading Ω 2
    let U0 := (projectiveLine.polynomialChartι Ω 0).opensRange
    let f0 : Γ(P1, U0) := P1.presheaf.map
      (eqToHom (projectiveLine.opensRange_polynomialChartι Ω 0)).op
      (Proj.awayToSection 𝒜 (projectiveLine.coord Ω 0) a0)
    (projectiveLine.awayι Ω 0).appLE U0 ⊤ hle0 f0 =
      (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away 𝒜
        (projectiveLine.coord Ω 0)))).inv a0 := by
  intro P1 𝒜 U0 f0
  let R0 := CommRingCat.of (HomogeneousLocalization.Away 𝒜 (projectiveLine.coord Ω 0))
  have hcs := projectiveLine.chartSectionsEquiv_awayToSection Ω 0 a0
  rw [projectiveLine.chartSectionsEquiv_apply] at hcs
  have hinj := (projectiveLine.awayEquivPolynomial Ω 0).injective hcs
  apply (Scheme.ΓSpecIso R0).commRingCatIsoToRingEquiv.injective
  change (Scheme.ΓSpecIso R0).hom ((projectiveLine.awayι Ω 0).appLE U0 ⊤ hle0 f0) =
    (Scheme.ΓSpecIso R0).hom ((Scheme.ΓSpecIso R0).inv a0)
  rw [Iso.inv_hom_id_apply (Scheme.ΓSpecIso R0) a0, ← hinj, Scheme.Hom.appIso_hom']
  have hmap : P1.presheaf.map (eqToHom (projectiveLine.opensRange_polynomialChartι Ω 0)).op ≫
        (projectiveLine.awayι Ω 0).appLE U0 ⊤ hle0 =
      P1.presheaf.map (eqToHom (projectiveLine.image_awayι_top Ω 0)).op ≫
        (projectiveLine.awayι Ω 0).appLE (projectiveLine.awayι Ω 0 ''ᵁ ⊤) ⊤
          (Scheme.Hom.preimage_image_eq _ _).ge := by
    rw [Scheme.Hom.map_appLE', Scheme.Hom.map_appLE']
    exact (projectiveLine.image_awayι_top Ω 0 ▸ (Scheme.Hom.preimage_image_eq _ _).ge)
  exact congrArg (Scheme.ΓSpecIso R0).hom (ConcreteCategory.congr_hom hmap
    (Proj.awayToSection 𝒜 (projectiveLine.coord Ω 0) a0))
private lemma projLineTransitionUnit_rhs (Ω : Type u) [Field Ω]
    (a0 : HomogeneousLocalization.Away (projSpaceGrading Ω 2) (projectiveLine.coord Ω 0))
    (ha0 : projectiveLine.awayEquivPolynomial Ω 0 a0 = Polynomial.X) :
    let P1 := projectiveLine Ω; let 𝒜 := projSpaceGrading Ω 2
    let U0 := (projectiveLine.polynomialChartι Ω 0).opensRange
    let U1 := (projectiveLine.polynomialChartι Ω 1).opensRange
    let L := Localization.Away (Polynomial.X : Polynomial Ω)
    let f0 : Γ(P1, U0) := P1.presheaf.map
      (eqToHom (projectiveLine.opensRange_polynomialChartι Ω 0)).op
      (Proj.awayToSection 𝒜 (projectiveLine.coord Ω 0) a0)
    (projLineOverlapIso Ω).hom.appTop ((U0 ⊓ U1).topIso.inv
        (P1.presheaf.map (homOfLE inf_le_left : U0 ⊓ U1 ⟶ U0).op f0)) =
      (Scheme.ΓSpecIso (.of L)).inv (algebraMap (Polynomial Ω) L Polynomial.X) := by
  intro P1 𝒜 U0 U1 L f0
  let R0 := CommRingCat.of (HomogeneousLocalization.Away 𝒜 (projectiveLine.coord Ω 0))
  let eAw := (projectiveLine.awayEquivPolynomial Ω 0).toRingEquiv.toCommRingCatIso.hom
  have hcomm : (projLineOverlapIso Ω).hom ≫ (U0 ⊓ U1).ι =
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial Ω) L)) ≫
        Spec.map eAw ≫ projectiveLine.awayι Ω 0 := by
    have h := projLineOverlapIso_hom_comp Ω
    change (projLineOverlapIso Ω).hom ≫ (U0 ⊓ U1).ι =
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial Ω) L)) ≫
        projectiveLine.polynomialChartι Ω 0 at h
    rw [projectiveLine.polynomialChartι_def] at h; exact h
  have hle0 : (⊤ : (Spec R0).Opens) ≤ projectiveLine.awayι Ω 0 ⁻¹ᵁ U0 := by
    dsimp only [U0]; rw [projectiveLine.opensRange_polynomialChartι Ω 0,
      ← projectiveLine.image_awayι_top]; exact (Scheme.Hom.preimage_image_eq _ _).ge
  have hle_pre : (⊤ : (Spec (.of L)).Opens) ≤ ((projLineOverlapIso Ω).hom ≫ (U0 ⊓ U1).ι) ⁻¹ᵁ U0 :=
    fun p _ ↦ ((projLineOverlapIso Ω).hom p).2.1
  have hcomp2 : P1.presheaf.map (homOfLE inf_le_left : U0 ⊓ U1 ⟶ U0).op ≫
      (U0 ⊓ U1).topIso.inv ≫ (projLineOverlapIso Ω).hom.appTop =
      ((projLineOverlapIso Ω).hom ≫ (U0 ⊓ U1).ι).appLE U0 ⊤ hle_pre :=
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ (projLineOverlapIso Ω).hom.appTop) (by
        simp only [Scheme.Opens.topIso_inv]; rfl)).trans
      ((congrArg (((U0 ⊓ U1).ι.appLE U0 ⊤ (fun p _ ↦ p.2.1)) ≫ ·)
        (Scheme.Hom.appLE_eq_app (projLineOverlapIso Ω).hom).symm).trans
        (Scheme.Hom.appLE_comp_appLE (projLineOverlapIso Ω).hom (U0 ⊓ U1).ι U0 ⊤ ⊤
          (fun p _ ↦ p.2.1) le_top))
  have hstep1 : ((projLineOverlapIso Ω).hom ≫ (U0 ⊓ U1).ι).appLE U0 ⊤ hle_pre f0 =
      (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial Ω) L))).appTop
        ((Spec.map eAw).appTop ((projectiveLine.awayι Ω 0).appLE U0 ⊤ hle0 f0)) := by
    let gL := Spec.map (CommRingCat.ofHom (algebraMap (Polynomial Ω) L)) ≫ Spec.map eAw
    have hcong : ∀ {u v : Spec (.of L) ⟶ P1} (huv : u = v) (hu : (⊤ : (Spec (.of L)).Opens) ≤
        u ⁻¹ᵁ U0), u.appLE U0 ⊤ hu = v.appLE U0 ⊤ (huv ▸ hu) := by rintro _ _ rfl _; rfl
    have h2 : (gL ≫ projectiveLine.awayι Ω 0).appLE U0 ⊤ (hcomm ▸ hle_pre) =
        (projectiveLine.awayι Ω 0).appLE U0 ⊤ hle0 ≫ gL.appLE ⊤ ⊤ le_top :=
      (Scheme.Hom.appLE_comp_appLE gL (projectiveLine.awayι Ω 0) U0 ⊤ ⊤ hle0 le_top).symm
    have h3 : gL.appLE ⊤ ⊤ le_top = (Spec.map eAw).appTop ≫
        (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial Ω) L))).appTop := by
      rw [show gL.appLE ⊤ ⊤ le_top = gL.appTop from Scheme.Hom.appLE_eq_app _]
      exact Scheme.Hom.comp_appTop _ _
    exact ConcreteCategory.congr_hom ((hcong hcomm hle_pre).trans (h2.trans (congrArg _ h3))) f0
  change (P1.presheaf.map (homOfLE inf_le_left : U0 ⊓ U1 ⟶ U0).op ≫
      (U0 ⊓ U1).topIso.inv ≫ (projLineOverlapIso Ω).hom.appTop) f0 = _
  rw [hcomp2, hstep1, projLineTransitionUnit_chart Ω a0 hle0]
  have h1 := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality eAw) a0
  have h2 := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap (Polynomial Ω) L)))
      (projectiveLine.awayEquivPolynomial Ω 0 a0)
  rw [← CommRingCat.comp_apply (Scheme.ΓSpecIso R0).inv (Spec.map eAw).appTop, ← h1]
  change (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial Ω) L))).appTop
    ((Scheme.ΓSpecIso (.of (Polynomial Ω))).inv (projectiveLine.awayEquivPolynomial Ω 0 a0)) = _
  rw [← CommRingCat.comp_apply (Scheme.ΓSpecIso (.of (Polynomial Ω))).inv, ← h2, ha0]; rfl
private lemma projLineTransitionUnit_rest (Ω : Type u) [Field Ω] :
    let P1 := projectiveLine Ω; let 𝒜 := projSpaceGrading Ω 2
    let U0 := (projectiveLine.polynomialChartι Ω 0).opensRange
    let U1 := (projectiveLine.polynomialChartι Ω 1).opensRange
    let gZ : (zariskiGm P1).obj.obj (op (U0 ⊓ U1)) := projLineTransitionUnit Ω
    let a0 : HomogeneousLocalization.Away 𝒜 (projectiveLine.coord Ω 0) :=
      HomogeneousLocalization.Away.mk 𝒜 (projectiveLine.coord_mem Ω 0) 1
        (projectiveLine.coord Ω 1) (by rw [one_smul]; exact projectiveLine.coord_mem Ω 1)
    let f0 : Γ(P1, U0) := P1.presheaf.map
      (eqToHom (projectiveLine.opensRange_polynomialChartι Ω 0)).op
      (Proj.awayToSection 𝒜 (projectiveLine.coord Ω 0) a0)
    (U0 ⊓ U1).topIso.hom (gZ.toMul.val) =
      P1.presheaf.map (homOfLE inf_le_left : U0 ⊓ U1 ⟶ U0).op f0 := by
  intro P1 𝒜 U0 U1 gZ a0 f0; let L := Localization.Away (Polynomial.X : Polynomial Ω)
  have hLHS : (projLineOverlapIso Ω).hom.appTop ((U0 ⊓ U1).topIso.inv
      ((U0 ⊓ U1).topIso.hom gZ.toMul.val)) =
      (Scheme.ΓSpecIso (.of L)).inv (algebraMap (Polynomial Ω) L Polynomial.X) := by
    rw [show (U0 ⊓ U1).topIso.inv ((U0 ⊓ U1).topIso.hom gZ.toMul.val) = gZ.toMul.val from by
      change ((U0 ⊓ U1).topIso.hom ≫ (U0 ⊓ U1).topIso.inv) gZ.toMul.val = _
      rw [Iso.hom_inv_id]; rfl]
    dsimp only [gZ]; rw [projLineTransitionUnit_eq]
    change (projLineOverlapIso Ω).hom.appTop (((Scheme.ΓSpecIso (.of L)).inv ≫
      (projLineOverlapIso Ω).inv.appTop) (algebraMap (Polynomial Ω) L Polynomial.X)) = _
    rw [← ConcreteCategory.comp_apply, Category.assoc, ← Scheme.Hom.comp_appTop,
      Iso.hom_inv_id, Scheme.Hom.id_appTop, Category.comp_id]
  have ha0 : projectiveLine.awayEquivPolynomial Ω 0 a0 = Polynomial.X := by
    dsimp only [a0]; rw [projectiveLine.awayEquivPolynomial_mk,
      show projectiveLine.coord Ω 1 = projectiveLine.coord Ω (0 : Fin 2).rev from rfl,
      projectiveLine.dehomogenize_coord_rev]
  have hinj1 : Function.Injective (projLineOverlapIso Ω).hom.appTop :=
    ((ConcreteCategory.isIso_iff_bijective _).mp
      ((Scheme.Γ.mapIso (projLineOverlapIso Ω).op).isIso_hom)).1
  have hinj2 : Function.Injective (U0 ⊓ U1).topIso.inv :=
    ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).1
  exact hinj2 (hinj1 (hLHS.trans (projLineTransitionUnit_rhs Ω a0 ha0).symm))
private lemma projLineTransitionUnit_val (Ω : Type u) [Field Ω]
    (x : ((projectiveLine.polynomialChartι Ω 0).opensRange ⊓
      (projectiveLine.polynomialChartι Ω 1).opensRange : (projectiveLine Ω).Opens)) :
    let P1 := projectiveLine Ω
    let U0 := (projectiveLine.polynomialChartι Ω 0).opensRange
    let U1 := (projectiveLine.polynomialChartι Ω 1).opensRange
    let gZ : (zariskiGm P1).obj.obj (op (U0 ⊓ U1)) := projLineTransitionUnit Ω
    (((zariskiGmToUnit (U0 ⊓ U1) (abelianSheafToGrpSheafObjEquiv (zariskiGm P1)
      (op (U0 ⊓ U1)) (.ofAdd gZ))).val).1 x).val =
      Localization.mk (projectiveLine.coord Ω 1)
        ⟨projectiveLine.coord Ω 0, (projectiveLine.opensRange_polynomialChartι Ω 0).le x.2.1⟩ := by
  intro P1 U0 U1 gZ; let 𝒜 := projSpaceGrading Ω 2
  have hU0 : U0 = Proj.basicOpen 𝒜 (projectiveLine.coord Ω 0) :=
    projectiveLine.opensRange_polynomialChartι Ω 0
  let a0 : HomogeneousLocalization.Away 𝒜 (projectiveLine.coord Ω 0) :=
    HomogeneousLocalization.Away.mk 𝒜 (projectiveLine.coord_mem Ω 0) 1
      (projectiveLine.coord Ω 1) (by rw [one_smul]; exact projectiveLine.coord_mem Ω 1)
  rw [zariskiGmToUnit_ofAdd, projLineTransitionUnit_rest Ω]
  refine (ProjectiveSpectrum.Proj.awayToSection_apply 𝒜 (projectiveLine.coord Ω 0) a0
    ⟨x.1, hU0.le x.2.1⟩).trans ?_
  simp only [a0, HomogeneousLocalization.Away.val_mk, pow_one, Localization.mk_eq_mk',
    IsLocalization.map_mk', RingHom.id_apply]
/-- The étale $\mathbb{G}_m$-torsor class of $\mathcal{O}_{\mathbb{P}^1_\Omega}(1)$ equals the
negative of the Mayer–Vietoris cocycle class `projLineO1Class Ω`. -/
theorem lineBundleToEtaleGmH1_projLineO1 (Ω : Type u) [Field Ω] :
    lineBundleToEtaleGmH1 (projectiveLine Ω)
        (Additive.ofMul (LineBundleClass.mk (projSpaceO1Scheme Ω 2))) =
      -projLineO1Class Ω := by
  let P1 := projectiveLine Ω; let 𝒜 := projSpaceGrading Ω 2
  let U0 : P1.Opens := (projectiveLine.polynomialChartι Ω 0).opensRange
  let U1 : P1.Opens := (projectiveLine.polynomialChartι Ω 1).opensRange
  have hU0 : U0 = Proj.basicOpen 𝒜 (projectiveLine.coord Ω 0) :=
    projectiveLine.opensRange_polynomialChartι Ω 0
  have hU1 : U1 = Proj.basicOpen 𝒜 (projectiveLine.coord Ω 1) :=
    projectiveLine.opensRange_polynomialChartι Ω 1
  let sqZ : Square P1.Opens := Square.mk (homOfLE inf_le_left : U0 ⊓ U1 ⟶ U0)
    (homOfLE inf_le_right : U0 ⊓ U1 ⟶ U1) (homOfLE le_top : U0 ⟶ ⊤) (homOfLE le_top : U1 ⟶ ⊤)
    (Subsingleton.elim _ _)
  have hpbZ : sqZ.IsPullback := Square.IsPullback.mk sqZ <| PullbackCone.IsLimit.mk _
    (fun s ↦ homOfLE (le_inf s.fst.le s.snd.le)) (fun _ ↦ Subsingleton.elim _ _)
    (fun _ ↦ Subsingleton.elim _ _) (fun _ _ _ _ ↦ Subsingleton.elim _ _)
  have hcovZ : Sieve.ofTwoArrows sqZ.f₂₄ sqZ.f₃₄ ∈ Opens.grothendieckTopology P1 sqZ.X₄ := by
    intro p _
    have hsup : U0 ⊔ U1 = ⊤ := by rw [hU0, hU1]; exact projectiveLine.basicOpen_coord_sup_eq_top Ω
    rcases Opens.mem_sup.mp (hsup ▸ trivial : p ∈ U0 ⊔ U1) with h0 | h1
    · exact ⟨U0, homOfLE le_top, Sieve.ofArrows_mk _ _ WalkingPair.left, h0⟩
    · exact ⟨U1, homOfLE le_top, Sieve.ofArrows_mk _ _ WalkingPair.right, h1⟩
  let mvZ := GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback sqZ hpbZ hcovZ
  have hTZ : IsTerminal mvZ.X₄ := IsTerminal.ofUniqueHom (fun _ ↦ homOfLE le_top)
    (fun _ _ ↦ Subsingleton.elim _ _)
  let s0 : (lineBundleZariskiTorsor (projSpaceO1Scheme Ω 2)).sheaf.obj.obj (op U0) :=
    ⟨Proj.toTwistingSheaf 𝒜 rfl U0 ⟨projectiveLine.coord Ω 0, projectiveLine.coord_mem Ω 0⟩,
      nonvanishingLocus_projLine_coord Ω 0⟩
  let s1 : (lineBundleZariskiTorsor (projSpaceO1Scheme Ω 2)).sheaf.obj.obj (op U1) :=
    ⟨Proj.toTwistingSheaf 𝒜 rfl U1 ⟨projectiveLine.coord Ω 1, projectiveLine.coord_mem Ω 1⟩,
      nonvanishingLocus_projLine_coord Ω 1⟩
  let gZ : (zariskiGm P1).obj.obj (op (U0 ⊓ U1)) := projLineTransitionUnit Ω
  have hglue :
      (lineBundleZariskiTorsor (projSpaceO1Scheme Ω 2)).sheaf.obj.map mvZ.f₁₂.op s0 =
        abelianSheafToGrpSheafObjEquiv (zariskiGm P1) (op mvZ.X₁) (.ofAdd (-gZ)) •
          (lineBundleZariskiTorsor (projSpaceO1Scheme Ω 2)).sheaf.obj.map mvZ.f₁₃.op s1 := by
    change (lineBundleZariskiTorsor (projSpaceO1Scheme Ω 2)).sheaf.obj.map
        (homOfLE inf_le_left : U0 ⊓ U1 ⟶ U0).op s0 =
      abelianSheafToGrpSheafObjEquiv (zariskiGm P1) (op (U0 ⊓ U1)) (.ofAdd (-gZ)) •
        (lineBundleZariskiTorsor (projSpaceO1Scheme Ω 2)).sheaf.obj.map
          (homOfLE inf_le_right : U0 ⊓ U1 ⟶ U1).op s1
    have hinv : abelianSheafToGrpSheafObjEquiv (zariskiGm P1) (op (U0 ⊓ U1)) (.ofAdd (-gZ)) =
        (abelianSheafToGrpSheafObjEquiv (zariskiGm P1) (op (U0 ⊓ U1)) (.ofAdd gZ))⁻¹ := by
      rw [← map_inv]; rfl
    rw [hinv, eq_inv_smul_iff]; apply Subtype.ext; refine Proj.twistingSheaf.ext fun x ↦ ?_
    change (((zariskiGmToUnit (U0 ⊓ U1) (abelianSheafToGrpSheafObjEquiv (zariskiGm P1)
        (op (U0 ⊓ U1)) (.ofAdd gZ))).val).1 x).val * Localization.mk (projectiveLine.coord Ω 0) 1 =
      Localization.mk (projectiveLine.coord Ω 1) 1
    rw [projLineTransitionUnit_val Ω x, Localization.mk_mul, mul_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one]; ring⟩
  have hZar := mayerVietorisSectionClass_eq_equivSheafH_of_torsor mvZ hTZ (zariskiGm P1)
    (lineBundleZariskiTorsor (projSpaceO1Scheme Ω 2)) s0 s1 (-gZ) hglue
  let mvE := projLineMVSquare Ω
  have hTopE : IsTerminal (P1.opensToEtale.obj ⊤) := IsTerminal.ofUniqueHom
    (fun U ↦ (Scheme.Etale.forgetFullyFaithful P1).preimage <| Over.homMk (U.hom ≫ P1.topIso.inv)
      (by change U.hom ≫ P1.topIso.inv ≫ (⊤ : P1.Opens).ι = U.hom
          rw [← P1.topIso_hom, Iso.inv_hom_id, Category.comp_id]))
    (fun U m ↦ (Scheme.Etale.forget P1).map_injective <| Over.OverMorphism.ext <| by
      simp only [Functor.FullyFaithful.map_preimage]
      have : IsIso (P1.opensToEtale.obj ⊤).hom := by
        change IsIso (⊤ : P1.Opens).ι; rw [← P1.topIso_hom]; infer_instance
      apply (cancel_mono (P1.opensToEtale.obj ⊤).hom).mp
      exact (Over.w ((Scheme.Etale.forget P1).map m)).trans (by
        change U.hom = (U.hom ≫ P1.topIso.inv) ≫ (⊤ : P1.Opens).ι
        rw [← P1.topIso_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]))
  let ψ : mvE.toSquare ⟶ mvZ.toSquare.map P1.opensToEtale :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := 𝟙 _,
      τ₄ := ((Scheme.Etale.mkIdTerminal P1).uniqueUpToIso hTopE).hom
      comm₁₂ := (Scheme.Etale.forget P1).map_injective <| Over.OverMorphism.ext <| by
        change (mvE.f₁₂).left ≫ 𝟙 _ = 𝟙 _ ≫ (P1.opensToEtale.map mvZ.f₁₂).left
        rw [Category.comp_id, Category.id_comp]; rfl
      comm₁₃ := (Scheme.Etale.forget P1).map_injective <| Over.OverMorphism.ext <| by
        change (mvE.f₁₃).left ≫ 𝟙 _ = 𝟙 _ ≫ (P1.opensToEtale.map mvZ.f₁₃).left
        rw [Category.comp_id, Category.id_comp]; rfl
      comm₂₄ := hTopE.hom_ext _ _, comm₃₄ := hTopE.hom_ext _ _ }
  have hLer := lerayEdge_mayerVietorisSectionClass P1.opensToEtale
    (opensToSmallEtaleConstantSheafIso P1).inv
    (by rw [← Functor.sheafPullbackConstantSheafIso_hom]; exact Iso.hom_inv_id _)
    (by rw [← Functor.sheafPullbackConstantSheafIso_hom]; exact Iso.inv_hom_id _)
    mvZ mvE hTZ (Scheme.Etale.mkIdTerminal P1) ψ P1.smallEtaleGm (-gZ)
  change zariskiToEtaleGmH1 P1 (lineBundleToZariskiGmH1 P1
    (Additive.ofMul (LineBundleClass.mk (projSpaceO1Scheme Ω 2)))) = -projLineO1Class Ω
  rw [lineBundleToZariskiGmH1_mk, ← hZar]; refine hLer.trans ?_
  have hg_id : P1.smallEtaleGm.obj.map ψ.τ₁.op (-gZ) = -projLineTransitionUnit Ω := by
    change P1.smallEtaleGm.obj.map (𝟙 _) (-gZ) = _; rw [P1.smallEtaleGm.obj.map_id]; rfl
  rw [hg_id, map_neg, map_neg]; exact congrArg Neg.neg (projLineO1Class_eq Ω).symm
/-- On $\mathbb{P}^1_\Omega$, the hyperplane class `projSpaceHyperplaneClassScheme Ω 2 n hn`
equals `-projLineChernClass Ω n hn`. -/
theorem projSpaceHyperplaneClassScheme_two_eq_neg_projLineChernClass (Ω : Type u) [Field Ω]
    (n : ℕ) (hn : IsUnit (n : Ω)) :
    projSpaceHyperplaneClassScheme Ω 2 n hn = -projLineChernClass Ω n hn := by
  have hnP1 := isUnit_natCast_of_hom (projSpaceToSpec Ω 2) (isUnitSpecOfField hn)
  change smallEtaleKummerDeltaOne (projectiveLine Ω) n hnP1
      (lineBundleToEtaleGmH1 (projectiveLine Ω)
        (Additive.ofMul (LineBundleClass.mk (projSpaceO1Scheme Ω 2)))) =
    -projLineChernClass Ω n hn
  rw [lineBundleToEtaleGmH1_projLineO1, map_neg]; rfl
private lemma exists_zmodEquiv_tateTwistH0 (Ω : Type u) [Field Ω] (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Ω)) (k : ℤ) (ζ₀ : rootsOfUnity n Ω) (hprim : IsPrimitiveRoot (ζ₀.1 : Ω) n) :
    let S := Spec (.of Ω); let Λ := ZModLift.{u} n
    let e1 := smallEtaleUnitIsoMuModSpec n hn ζ₀ hprim
    let eBase : 𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) ≅ smallEtaleTateTwistMod S n k :=
      (sheafTensorPowerTrivIso e1 (tateTwistExponent n k)).symm
    let a0 : (smallEtaleTateTwist S n k).H 0 :=
      forgetModuleExtAddEquiv S Λ (smallEtaleTateTwistMod S n k) 0 (Ext.mk₀ eBase.hom)
    ∃ e : ZMod n ≃+ (smallEtaleTateTwist S n k).H 0, ∀ m : ℤ, e (m : ZMod n) = m • a0 := by
  intro S Λ e1 eBase a0; let _ := rootsOfUnityZModModule Ω n
  let L := presheafToSheaf S.smallEtaleTopology (ModuleCat.{u} Λ)
  let adjS := sheafificationAdjunction S.smallEtaleTopology (ModuleCat.{u} Λ)
  let T := Scheme.Etale.mk (𝟙 S); let hT := Scheme.Etale.mkIdTerminal S
  let toPre (x : (smallEtaleTateTwist S n k).H 0) :
      𝟙_ (S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) ⟶ (smallEtaleMuMod S n).obj :=
    adjS.homEquiv _ _ ((Functor.Monoidal.εIso L).inv ≫
      Ext.addEquiv₀ ((forgetModuleExtAddEquiv S Λ _ 0).symm x) ≫ eBase.inv ≫ e1.hom)
  let toRoots (x : (smallEtaleTateTwist S n k).H 0) : Additive (rootsOfUnity n Ω) :=
    Additive.ofMul (restrictRootsOfUnity (Scheme.ΓSpecIso (.of Ω)).hom.hom n
      ((toPre x).app (op T) (1 : Λ)).toMul)
  let ev : (smallEtaleTateTwist S n k).H 0 →+ ZMod n :=
    { toFun := fun x ↦ ((rootsOfUnityFreeIso n ζ₀ hprim).inv (toRoots x)).down
      map_zero' := by
        have h0 : toPre 0 = 0 := by
          dsimp only [toPre]
          have h0x : (forgetModuleExtAddEquiv S Λ (smallEtaleTateTwistMod S n k) 0).symm
              (0 : (smallEtaleTateTwist S n k).H 0) = 0 := map_zero _
          change adjS.homEquiv _ _ ((Functor.Monoidal.εIso L).inv ≫ Ext.addEquiv₀
            ((forgetModuleExtAddEquiv S Λ _ 0).symm (0 : (smallEtaleTateTwist S n k).H 0)) ≫
            eBase.inv ≫ e1.hom) = 0
          rw [h0x, (Ext.addEquiv₀ (C := Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))).map_zero,
            Limits.zero_comp, Limits.comp_zero, adjS.homEquiv_unit]; simp
        have hr0 : toRoots 0 = 0 := Additive.toMul.injective <| Subtype.ext <| Units.ext <| by
          dsimp only [toRoots]; rw [h0]; exact map_one _
        rw [hr0, map_zero]; rfl
      map_add' := fun x y ↦ by
        have haddx : (forgetModuleExtAddEquiv S Λ (smallEtaleTateTwistMod S n k) 0).symm (x + y) =
            (forgetModuleExtAddEquiv S Λ _ 0).symm x + (forgetModuleExtAddEquiv S Λ _ 0).symm y :=
          map_add _ x y
        have hadd : toPre (x + y) = toPre x + toPre y := by
          dsimp only [toPre]
          rw [haddx, (Ext.addEquiv₀ (C := Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))).map_add,
            Preadditive.add_comp, Preadditive.comp_add, adjS.homEquiv_unit, adjS.homEquiv_unit,
            adjS.homEquiv_unit, Functor.map_add, Preadditive.comp_add]
        have hradd : toRoots (x + y) = toRoots x + toRoots y := Additive.toMul.injective <|
          Subtype.ext <| Units.ext <| by dsimp only [toRoots]; rw [hadd]; exact map_mul _ _ _
        rw [hradd, map_add]; rfl }
  have hev_inj : Function.Injective ev := (injective_iff_map_eq_zero ev).mpr fun x hx ↦ by
    have hrt0 : toRoots x = 0 := (rootsOfUnityFreeIso n ζ₀ hprim).toLinearEquiv.symm.injective <|
      by rw [map_zero]; exact ULift.ext hx
    have hT0 : (toPre x).app (op T) (1 : Λ) = 0 := by
      apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
      have h1 : ((Scheme.ΓSpecIso (.of Ω)).hom ≫ (Scheme.ΓSpecIso (.of Ω)).inv)
          ((toPre x).app (op T) (1 : Λ)).toMul.1.1 = (Scheme.ΓSpecIso (.of Ω)).inv 1 :=
        congrArg (fun v : Additive (rootsOfUnity n Ω) ↦ (Scheme.ΓSpecIso (.of Ω)).inv v.toMul.1.1)
          hrt0
      rw [Iso.hom_inv_id] at h1; exact h1.trans (map_one _)
    have hpre0 : toPre x = 0 := NatTrans.ext <| funext fun U ↦ ModuleCat.hom_ext <|
      LinearMap.ext fun r ↦ by
        have hnat := ConcreteCategory.congr_hom ((toPre x).naturality (hT.from U.unop).op) (1 : Λ)
        have hU1 : (toPre x).app U (1 : Λ) = 0 := by
          change (toPre x).app U (1 : Λ) =
            (smallEtaleMuMod S n).obj.map (hT.from U.unop).op ((toPre x).app (op T) (1 : Λ)) at hnat
          rw [hnat, hT0, map_zero]
        let r' : Λ := r; change (toPre x).app U r' = 0
        rw [show r' = r' • (1 : Λ) from (mul_one r').symm, map_smul, hU1, smul_zero]
    have hf0 : (Functor.Monoidal.εIso L).inv ≫
        Ext.addEquiv₀ ((forgetModuleExtAddEquiv S Λ _ 0).symm x) ≫ eBase.inv ≫ e1.hom = 0 :=
      (adjS.homEquiv _ _).injective (hpre0.trans (by rw [adjS.homEquiv_unit]; simp))
    have hf1 : Ext.addEquiv₀ ((forgetModuleExtAddEquiv S Λ _ 0).symm x) = 0 := by
      simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id,
        Category.comp_id, Limits.comp_zero, Limits.zero_comp] using
        congrArg ((Functor.Monoidal.εIso L).hom ≫ · ≫ e1.inv ≫ eBase.hom) hf0
    exact (forgetModuleExtAddEquiv S Λ _ 0).symm.injective
      (Ext.addEquiv₀.injective (hf1.trans (map_zero _).symm) |>.trans (map_zero _).symm)
  have hev_a0 : ev a0 = 1 := by
    have hpre_a0 : toPre a0 = smallEtaleUnitToMuModSpecPre n ζ₀ := by
      dsimp only [toPre, a0]
      rw [AddEquiv.symm_apply_apply,
        show Ext.addEquiv₀ (Ext.mk₀ eBase.hom) = eBase.hom from Ext.addEquiv₀.apply_symm_apply _,
        Iso.hom_inv_id_assoc]
      change adjS.homEquiv _ _ ((Functor.Monoidal.εIso L).inv ≫
        (Functor.Monoidal.εIso L).hom ≫ (adjS.homEquiv _ _).symm _) = _
      rw [Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
    have hrt_a0 : toRoots a0 = Additive.ofMul ζ₀ := by
      dsimp only [toRoots]; rw [hpre_a0]
      apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
      have h1 : (smallEtaleUnitToMuModSpecPre n ζ₀).app (op T) (1 : Λ) = Additive.ofMul
          (restrictRootsOfUnity (((𝟙 S : S ⟶ S).appTop.hom).comp (Scheme.ΓSpecIso _).inv.hom)
            n ζ₀) := by
        let _ := rootsOfUnityZModModule Γ(T.left, ⊤) n
        exact LinearMap.toSpanSingleton_apply_one Λ (Additive (rootsOfUnity n Γ(T.left, ⊤))) _
      rw [h1]; change (Scheme.ΓSpecIso (.of Ω)).hom
        ((𝟙 S : S ⟶ S).appTop ((Scheme.ΓSpecIso (.of Ω)).inv ζ₀.1.1)) = ζ₀.1.1
      rw [Scheme.Hom.id_appTop]; change ((Scheme.ΓSpecIso (.of Ω)).inv ≫
        (Scheme.ΓSpecIso (.of Ω)).hom) ζ₀.1.1 = ζ₀.1.1; rw [Iso.inv_hom_id]; rfl
    change ((rootsOfUnityFreeIso n ζ₀ hprim).inv (toRoots a0)).down = 1; rw [hrt_a0]
    apply Equiv.ulift.symm.injective; apply (rootsOfUnityFreeIso n ζ₀ hprim).toLinearEquiv.injective
    exact ((rootsOfUnityFreeIso n ζ₀ hprim).toLinearEquiv.apply_symm_apply _).trans
      (LinearMap.toSpanSingleton_apply_one Λ (Additive (rootsOfUnity n Ω)) _).symm
  have hna0 : (n : ℤ) • a0 = 0 := hev_inj <| by
    rw [map_zsmul, hev_a0, zsmul_one, map_zero, Int.cast_natCast, ZMod.natCast_self]
  let g0 : { g : ℤ →+ (smallEtaleTateTwist S n k).H 0 // g n = 0 } :=
    ⟨AddMonoidHom.mk' (fun m : ℤ ↦ m • a0) (fun _ _ ↦ add_zsmul _ _ _), hna0⟩
  let f : ZMod n →+ (smallEtaleTateTwist S n k).H 0 := ZMod.lift n g0
  have hcomp : ⇑ev ∘ ⇑f = id := funext fun z ↦ by
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z; change ev (f (m : ZMod n)) = (m : ZMod n)
    rw [show f (m : ZMod n) = m • a0 from ZMod.lift_coe n g0 m, map_zsmul, hev_a0, zsmul_one]
  exact ⟨AddEquiv.ofBijective f ⟨Function.LeftInverse.injective (congrFun hcomp),
    fun x ↦ ⟨ev x, hev_inj (congrFun hcomp (ev x))⟩⟩, fun m ↦ ZMod.lift_coe n g0 m⟩
private lemma etaleTateCup_zero_triv_eq_two {X : Scheme.{u}} (n : ℕ) [NeZero n]
    (hnX : IsUnit (n : Γ(X, ⊤))) (k₁ k₂ : ℤ)
    (u0 : 𝟙_ (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZModLift.{u} n))) ≅
      smallEtaleTateTwistMod X n k₁)
    (α : (smallEtaleTateTwist X n k₁).H 0)
    (hα : (forgetModuleExtAddEquiv X (ZModLift.{u} n) (smallEtaleTateTwistMod X n k₁) 0).symm α =
      Ext.mk₀ u0.hom)
    (β : (smallEtaleTateTwist X n k₂).H 2) :
    let Λ := ZModLift.{u} n
    let M₁ := smallEtaleTateTwistMod X n k₁; let M₂ := smallEtaleTateTwistMod X n k₂
    let σ : 𝟭 (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ≅ tensorLeft M₁ :=
      NatIso.ofComponents (fun G ↦ (λ_ G).symm ≪≫ whiskerRightIso u0 G) (fun {G₁ G₂} f ↦ by
        change f ≫ (λ_ G₂).inv ≫ (u0.hom ▷ G₂) = (λ_ G₁).inv ≫ (u0.hom ▷ G₁) ≫ (M₁ ◁ f)
        rw [← Category.assoc f, leftUnitor_inv_naturality, Category.assoc,
          ← MonoidalCategory.whisker_exchange])
    let ψIso : M₂ ≅ smallEtaleTateTwistMod X n (k₁ + k₂) :=
      σ.app M₂ ≪≫ smallEtaleTateTwistModAddIso X n hnX k₁ k₂
    etaleTateCup X n hnX k₁ k₂ 0 2 α β =
      Sheaf.H.map ((forgetModSheaf X Λ).map ψIso.hom) 2 β := by
  intro Λ M₁ M₂ σ ψIso
  let M₁₂ := smallEtaleTateTwistMod X n (k₁ + k₂)
  have _ := preservesFiniteLimits_tensorLeft_tateTwist X n hnX k₁
  have _ := preservesFiniteColimits_tensorLeft_tateTwist X n hnX k₁
  have _ : (tensorLeft M₁).Additive := preservesFiniteLimits_le_additiveFunctor _ _ _
    ((ObjectProperty.preservesFiniteLimits_iff _).mpr inferInstance)
  apply (forgetModuleExtAddEquiv X Λ M₁₂ (0 + 2)).symm.injective
  rw [etaleTateCup_eq, hα]
  let x := (forgetModuleExtAddEquiv X Λ M₂ 2).symm β
  have hRHS : (forgetModuleExtAddEquiv X Λ M₁₂ (0 + 2)).symm
        (Sheaf.H.map ((forgetModSheaf X Λ).map ψIso.hom) 2 β) =
      x.comp (Ext.mk₀ ψIso.hom) (add_zero 2) := by
    apply (forgetModuleExtAddEquiv X Λ M₁₂ 2).injective
    rw [AddEquiv.apply_symm_apply, forgetModuleExtAddEquiv_comp_mk₀,
      (forgetModuleExtAddEquiv X Λ M₂ 2).apply_symm_apply β]
  rw [hRHS]
  have hσ1 : σ.hom.app (𝟙_ _) = u0.hom ≫ (ρ_ M₁).inv := by
    change (λ_ (𝟙_ _)).inv ≫ (u0.hom ▷ 𝟙_ _) = u0.hom ≫ (ρ_ M₁).inv
    rw [unitors_inv_equal, ← rightUnitor_inv_naturality]
  have hnat := Ext.mapExactFunctor_comp_mk₀_natTransApp x σ.hom
  rw [Ext.id_mapExactFunctor] at hnat
  let α0 := Ext.mk₀ u0.hom; let γ0 := Ext.mk₀ (smallEtaleTateTwistModAddIso X n hnX k₁ k₂).hom
  let xT := x.mapExactFunctor (tensorLeft M₁)
  change α0.comp (((Ext.mk₀ (ρ_ M₁).inv).comp xT (zero_add 2)).comp γ0 (add_zero 2)) rfl =
    x.comp (Ext.mk₀ ψIso.hom) (add_zero 2)
  rw [← Ext.comp_assoc α0 ((Ext.mk₀ (ρ_ M₁).inv).comp xT (zero_add 2)) γ0 (zero_add 2)
      (add_zero 2) rfl,
    ← Ext.comp_assoc α0 (Ext.mk₀ (ρ_ M₁).inv) xT (zero_add 0) (zero_add 2) (zero_add 2),
    Ext.mk₀_comp_mk₀, ← hσ1, ← hnat,
    Ext.comp_assoc x (Ext.mk₀ (σ.hom.app M₂)) γ0 (add_zero 2) (zero_add 0) (add_zero 2),
    Ext.mk₀_comp_mk₀]; rfl
private lemma projSpaceCohomologyTermMap_two_one_pullback (Ω : Type u) [Field Ω]
    (n : ℕ) [NeZero n] (hn : IsUnit (n : Ω)) (i : ℤ)
    (a : (smallEtaleTateTwist (Spec (.of Ω)) n (i - 1)).H 0) :
    let S := Spec (.of Ω); let hnS := isUnitSpecOfField hn
    let P1 := projectiveLine Ω; let eIso := projSpaceSchemeIsoOver Ω 2
    let hnP := isUnit_natCast_of_hom (projSpaceProj S 2) hnS
    let hnP1 := isUnit_natCast_of_hom (projSpaceToSpec Ω 2) hnS
    smallEtaleTateTwistCohomologyPullback eIso.hom n hnP i 2
        (projSpaceCohomologyTermMap S 2 n hnS i 1 0 a) =
      Sheaf.H.map (eqToHom (congrArg (smallEtaleTateTwist P1 n) (show (i - 1) + 1 = i by omega))) 2
        (etaleTateCup P1 n hnP1 (i - 1) 1 0 2
          (smallEtaleTateTwistCohomologyPullback (projSpaceToSpec Ω 2) n hnS (i - 1) 0 a)
          (projSpaceHyperplaneClassSchemeTate Ω 2 n hn)) := by
  intro S hnS P1 eIso hnP hnP1; let P := projSpaceOver S 2
  have hcast : ∀ {k₁ k₂ : ℤ} (hk : k₁ = k₂) (x : (smallEtaleTateTwist P n k₁).H (0 + 2 * 1)),
      smallEtaleTateTwistCohomologyPullback eIso.hom n hnP k₂ (0 + 2 * 1)
          (Sheaf.H.map (eqToHom (by rw [hk])) (0 + 2 * 1) x) =
        Sheaf.H.map (eqToHom (by rw [hk])) (0 + 2 * 1)
          (smallEtaleTateTwistCohomologyPullback eIso.hom n hnP k₁ (0 + 2 * 1) x) := by
    rintro _ _ rfl _; simp
  have h0 := hcast (show (i - (1 : ℕ)) + (1 : ℕ) = i by omega)
    (etaleTateCup P n hnP (i - (1 : ℕ)) (1 : ℕ) 0 (2 * 1)
      (smallEtaleTateTwistCohomologyPullback (projSpaceProj S 2) n hnS (i - (1 : ℕ)) 0 a)
      (projSpaceHyperplanePow S 2 n hnS 1))
  change smallEtaleTateTwistCohomologyPullback eIso.hom n hnP i (0 + 2 * 1)
      (Sheaf.H.map (eqToHom (by congr 1; omega)) (0 + 2 * 1) (etaleTateCup P n hnP (i - (1 : ℕ))
        (1 : ℕ) 0 (2 * 1)
        (smallEtaleTateTwistCohomologyPullback (projSpaceProj S 2) n hnS (i - (1 : ℕ)) 0 a)
        (projSpaceHyperplanePow S 2 n hnS 1))) = _
  refine h0.trans ?_
  have hpow1 : smallEtaleTateTwistCohomologyPullback eIso.hom n hnP 1 2
        (projSpaceHyperplanePow S 2 n hnS 1) =
      projSpaceHyperplaneClassSchemeTate Ω 2 n hn :=
    (projSpaceHyperplanePow_spec_eq Ω 2 n hn 1).trans
      (etaleTateCup_one_left P1 n hnP1 1 2 (projSpaceHyperplaneClassSchemeTate Ω 2 n hn))
  rw [etaleTateCup_pullback, ← smallEtaleTateTwistCohomologyPullback_comp,
    projSpaceSchemeIsoOver_hom_proj]
  change Sheaf.H.map (eqToHom _) 2 (etaleTateCup P1 n hnP1 (i - 1) 1 0 2
      (smallEtaleTateTwistCohomologyPullback (projSpaceToSpec Ω 2) n hnS (i - 1) 0 a)
      (smallEtaleTateTwistCohomologyPullback eIso.hom n hnP 1 2
        (projSpaceHyperplanePow S 2 n hnS 1))) = _
  rw [hpow1]
/-- Over a separably closed field $\Omega$ with $n \in \Omega^\times$, the degree-$1$ Leray–Hirsch
cup-product map $a \mapsto \pi^*(a) \smile \xi : H^0_{\mathrm{ét}}(\mathrm{Spec}(\Omega),
\mu_n^{\otimes (i - 1)}) \to H^2_{\mathrm{ét}}(\mathbb{P}^1_\Omega, \mu_n^{\otimes i})$ is
bijective for every $i \in \mathbb{Z}$. -/
theorem bijective_projSpaceCohomologyTermMap_two_one (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (n : ℕ) [NeZero n] (hn : IsUnit (n : Ω)) (i : ℤ) :
    Function.Bijective
      (projSpaceCohomologyTermMap (Spec (.of Ω)) 2 n (isUnitSpecOfField hn) i 1 0) := by
  let S := Spec (.of Ω); let hnS := isUnitSpecOfField hn; let Λ := ZModLift.{u} n
  let P := projSpaceOver S 2; let P1 := projectiveLine Ω; let eIso := projSpaceSchemeIsoOver Ω 2
  let hnP := isUnit_natCast_of_hom (projSpaceProj S 2) hnS
  let hnP1 := isUnit_natCast_of_hom (projSpaceToSpec Ω 2) hnS
  have hpull_bij := bijective_smallEtaleTateTwistCohomologyPullback_of_isThickening eIso.hom n
    hnP i 2
  suffices hSch : Function.Bijective (fun a : (smallEtaleTateTwist S n (i - 1)).H 0 ↦
      Sheaf.H.map (eqToHom (congrArg (smallEtaleTateTwist P1 n) (show (i - 1) + 1 = i by omega)) :
        smallEtaleTateTwist P1 n ((i - 1) + 1) ⟶ smallEtaleTateTwist P1 n i) 2
        (etaleTateCup P1 n hnP1 (i - 1) 1 0 2
          (smallEtaleTateTwistCohomologyPullback (projSpaceToSpec Ω 2) n hnS (i - 1) 0 a)
          (projSpaceHyperplaneClassSchemeTate Ω 2 n hn))) by
    exact (Function.Bijective.of_comp_iff' hpull_bij _).mp
      ((funext (projSpaceCohomologyTermMap_two_one_pullback Ω n hn i) :
        ⇑(smallEtaleTateTwistCohomologyPullback eIso.hom n hnP i 2) ∘
          ⇑(projSpaceCohomologyTermMap S 2 n hnS i 1 0) = _) ▸ hSch)
  let hζ := exists_isPrimitiveRoot_of_isSepClosed n hn
  let ζ₀ : rootsOfUnity n Ω := ⟨Units.mk0 hζ.choose (hζ.choose_spec.ne_zero (NeZero.ne n)),
    (mem_rootsOfUnity' n _).mpr hζ.choose_spec.pow_eq_one⟩
  have hprim : IsPrimitiveRoot (ζ₀.1 : Ω) n := hζ.choose_spec
  let e1 := smallEtaleUnitIsoMuModSpec n hn ζ₀ hprim
  let eBase : 𝟙_ (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) ≅
      smallEtaleTateTwistMod S n (i - 1) :=
    (sheafTensorPowerTrivIso e1 (tateTwistExponent n (i - 1))).symm
  let a0 : (smallEtaleTateTwist S n (i - 1)).H 0 :=
    forgetModuleExtAddEquiv S Λ (smallEtaleTateTwistMod S n (i - 1)) 0 (Ext.mk₀ eBase.hom)
  obtain ⟨eZMod, heZMod⟩ := exists_zmodEquiv_tateTwistH0 Ω n hn (i - 1) ζ₀ hprim
  let π := projSpaceToSpec Ω 2; let pb := π.smallEtalePullback (ModuleCat.{u} Λ)
  let M_a := smallEtaleTateTwistMod P1 n (i - 1); let M_1 := smallEtaleTateTwistMod P1 n 1
  let u0 : 𝟙_ (Sheaf P1.smallEtaleTopology (ModuleCat.{u} Λ)) ≅ M_a :=
    Functor.Monoidal.εIso pb ≪≫ pb.mapIso eBase ≪≫ smallEtaleTateTwistModPullbackIso π n hnS (i - 1)
  have hπa0 : (forgetModuleExtAddEquiv P1 Λ M_a 0).symm
        (smallEtaleTateTwistCohomologyPullback π n hnS (i - 1) 0 a0) = Ext.mk₀ u0.hom := by
    rw [forgetModuleExtAddEquiv_smallEtaleTateTwistPullback]; dsimp only [a0]
    rw [AddEquiv.symm_apply_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]; rfl
  let σ : 𝟭 (Sheaf P1.smallEtaleTopology (ModuleCat.{u} Λ)) ≅ tensorLeft M_a :=
    NatIso.ofComponents (fun G ↦ (λ_ G).symm ≪≫ whiskerRightIso u0 G) (fun {G₁ G₂} f ↦ by
      change f ≫ (λ_ G₂).inv ≫ (u0.hom ▷ G₂) = (λ_ G₁).inv ≫ (u0.hom ▷ G₁) ≫ (M_a ◁ f)
      rw [← Category.assoc f, leftUnitor_inv_naturality, Category.assoc,
        ← MonoidalCategory.whisker_exchange])
  let ψIso : M_1 ≅ smallEtaleTateTwistMod P1 n ((i - 1) + 1) :=
    σ.app M_1 ≪≫ smallEtaleTateTwistModAddIso P1 n hnP1 (i - 1) 1
  have hcup_eq (β : (smallEtaleTateTwist P1 n 1).H 2) :=
    etaleTateCup_zero_triv_eq_two n hnP1 (i - 1) 1 u0 _ hπa0 β
  let hTi : smallEtaleTateTwist P1 n ((i - 1) + 1) = smallEtaleTateTwist P1 n i :=
    congrArg (smallEtaleTateTwist P1 n) (show (i - 1) + 1 = i by omega)
  let Fmap : (smallEtaleTateTwist S n (i - 1)).H 0 →+ (smallEtaleTateTwist P1 n i).H 2 :=
    { toFun := fun a ↦ Sheaf.H.map (eqToHom hTi) 2 (etaleTateCup P1 n hnP1 (i - 1) 1 0 2
        (smallEtaleTateTwistCohomologyPullback π n hnS (i - 1) 0 a)
        (projSpaceHyperplaneClassSchemeTate Ω 2 n hn))
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp }
  change Function.Bijective Fmap
  refine (Function.Bijective.of_comp_iff (⇑Fmap) eZMod.bijective).mp ?_
  let eTopIso : (P1.smallEtaleMu n).H 2 ≃+ (smallEtaleTateTwist P1 n i).H 2 :=
    ((Sheaf.functorH P1.smallEtaleTopology 2).mapIso ((smallEtaleTateTwistOneIso P1 n).symm ≪≫
      (forgetModSheaf P1 Λ).mapIso ψIso ≪≫ eqToIso hTi)).addCommGroupIsoToAddEquiv
  let eChern := (AddEquiv.neg (ZMod n)).trans (projLineH2MuAddEquiv Ω n hn).symm
  have hcomp_eq : ⇑Fmap ∘ ⇑eZMod = ⇑(eChern.trans eTopIso) := funext fun z ↦ by
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
    change Fmap (eZMod (m : ZMod n)) = eTopIso (eChern (m : ZMod n))
    rw [heZMod m, map_zsmul Fmap m a0]
    have hFa0 : Fmap a0 = eTopIso (-projLineChernClass Ω n hn) := by
      dsimp only [Fmap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [hcup_eq, ← projSpaceHyperplaneClassScheme_two_eq_neg_projLineChernClass Ω n hn]
      change Sheaf.H.map (eqToHom hTi) 2 (Sheaf.H.map ((forgetModSheaf P1 Λ).map ψIso.hom) 2
          (Sheaf.H.map (smallEtaleTateTwistOneIso P1 n).inv 2 _)) =
        Sheaf.H.map ((smallEtaleTateTwistOneIso P1 n).inv ≫
          (forgetModSheaf P1 Λ).map ψIso.hom ≫ eqToHom hTi) 2 _
      exact (Sheaf.H.map_comp_apply ((forgetModSheaf P1 Λ).map ψIso.hom) (eqToHom hTi)
          (Sheaf.H.map (smallEtaleTateTwistOneIso P1 n).inv 2 _)).symm.trans
        (Sheaf.H.map_comp_apply (smallEtaleTateTwistOneIso P1 n).inv
          ((forgetModSheaf P1 Λ).map ψIso.hom ≫ eqToHom hTi) _).symm
    rw [hFa0, ← map_zsmul eTopIso m]; congr 1; dsimp only [eChern, AddEquiv.trans_apply]
    rw [AddEquiv.neg_apply, show -(m : ZMod n) = (-m : ℤ) • (1 : ZMod n) by simp, map_zsmul,
      ← projLineH2MuAddEquiv_chernClass Ω n hn, AddEquiv.symm_apply_apply, neg_zsmul, ← smul_neg]
  rw [hcomp_eq]; exact (eChern.trans eTopIso).bijective
/-- Unconditional geometric hyperplane purity and Gysin isomorphism for $d = 0$
($\mathbb{P}^{-1}_\Omega = \varnothing \hookrightarrow \mathbb{P}^0_\Omega$). -/
theorem hasHyperplaneGysin_zero (Ω : Type u) [Field Ω] (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Ω)) : HasHyperplaneGysin Ω 0 n hn := by
  let S := Spec (.of Ω); let hnS := isUnitSpecOfField hn
  let P := projSpaceOver S 1; let j := projSpaceOpenComplementEtaleHom Ω 0
  have hIncl : IsIso (projSpaceOpenComplementIncl Ω 0) := by
    have hcomp : projSpaceOpenComplementIncl Ω 0 ≫ projSpaceProj S 1 = affineSpaceToSpec Ω 0 :=
      projSpaceOpenComplementIncl_proj Ω 0
    have : IsIso (affineSpaceToSpec Ω 0) := by rw [← affineSpaceZeroIso_hom_eq]; infer_instance
    have : IsIso (projSpaceOpenComplementIncl Ω 0 ≫ projSpaceProj S 1) := hcomp.symm ▸ ‹_›
    exact IsIso.of_isIso_comp_right (projSpaceOpenComplementIncl Ω 0) (projSpaceProj S 1)
  let eIncl := @asIso _ _ _ _ (projSpaceOpenComplementIncl Ω 0) hIncl
  have hj_iso : IsIso j := by
    refine ⟨MorphismProperty.Over.homMk eIncl.inv (by
      change eIncl.inv ≫ projSpaceOpenComplementIncl Ω 0 = 𝟙 P; exact eIncl.inv_hom_id), ?_, ?_⟩
    · apply (Scheme.Etale.forget P).map_injective; ext1
      have hjL : j.left = eIncl.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w j)
      exact (congrArg (· ≫ eIncl.inv) hjL).trans eIncl.hom_inv_id
    · exact (Scheme.Etale.mkIdTerminal P).hom_ext _ _
  have hEmpty : IsEmpty (projSpaceOver S 0) := by
    have hE0 : IsEmpty (projSpaceScheme Ω 0) := ⟨fun x ↦ by
      obtain ⟨p, hp⟩ := IsConcreteLE.not_le_iff_exists.mp x.not_irrelevant_le
      have hbot : HomogeneousIdeal.irrelevant (projSpaceGrading Ω 0) = ⊥ := by
        apply HomogeneousIdeal.ext; ext a
        have ha0 : a ∈ projSpaceGrading Ω 0 0 := by
          induction a using SymmetricAlgebra.induction with
          | algebraMap c =>
              rw [Algebra.algebraMap_eq_smul_one]
              exact Submodule.smul_mem _ c SetLike.GradedOne.one_mem
          | ι v => rw [Subsingleton.elim v 0, map_zero]; exact zero_mem _
          | add _ _ ha hb => exact add_mem ha hb
          | mul _ _ ha hb => exact SetLike.GradedMul.mul_mem (A := projSpaceGrading Ω 0) ha hb
        refine ⟨fun ha ↦ ?_, fun ha ↦ (Ideal.mem_bot.mp ha) ▸ zero_mem _⟩
        have ha' : a ∈ HomogeneousIdeal.irrelevant (projSpaceGrading Ω 0) := ha
        rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
          DirectSum.decompose_of_mem_same (projSpaceGrading Ω 0) ha0] at ha'
        exact Ideal.mem_bot.mpr ha'
      rw [hbot] at hp; exact hp.2 ((Ideal.mem_bot.mp hp.1) ▸ x.asHomogeneousIdeal.zero_mem)⟩
    exact (projSpaceSchemeIsoOver Ω 0).inv.homeomorph.isEmpty
  have heq0 : ∀ {F : Sheaf P.smallEtaleTopology AddCommGrpCat.{u}} {a b : ℕ} (h : a = b),
      eqToHom (congrArg F.H h) (0 : F.H a) = 0 := by rintro _ _ _ rfl; rfl
  intro i
  refine ⟨Sheaf.relativeH'.subsingleton_of_isIso _ j 0,
    Sheaf.relativeH'.subsingleton_of_isIso _ j 1, fun r ↦ ?_⟩
  have _ : Subsingleton ((smallEtaleTateTwist (projSpaceOver S 0) n (i - 1)).H r) :=
    subsingleton_smallEtaleH_of_isEmpty (smallEtaleTateTwist (projSpaceOver S 0) n (i - 1)) r
  have _ : Subsingleton ((smallEtaleTateTwist P n i).relativeH' j (r + 2)) :=
    Sheaf.relativeH'.subsingleton_of_isIso _ j (r + 2)
  refine ⟨{ toFun := fun _ ↦ 0, invFun := fun _ ↦ 0, left_inv := fun _ ↦ Subsingleton.elim _ _,
            right_inv := fun _ ↦ Subsingleton.elim _ _,
            map_add' := fun _ _ ↦ (add_zero 0).symm }, fun k _ a ↦ ?_⟩
  dsimp only [AddEquiv.coe_mk, Equiv.coe_fn_mk]; rw [map_zero, map_zero]
  have hRHS : projSpaceCohomologyTermMap S 1 n hnS i (k + 1) 0 a = 0 := by
    change Sheaf.H.map (eqToHom _) _ (etaleTateCup P n _ _ _ _ _ _
      (projSpaceHyperplanePow S 1 n hnS (k + 1))) = 0
    rw [projSpaceHyperplanePow_zero_eq_zero S n hnS k, map_zero, map_zero]
  rw [hRHS, heq0 (show 0 + 2 * (k + 1) = r + 2 by omega)]
private lemma bijective_projLine_H0_restrict (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (n : ℕ) [NeZero n] (hn : IsUnit (n : Ω)) (i : ℤ) :
    Function.Bijective
      (((smallEtaleTateTwist (projSpaceOver (Spec (.of Ω)) 2) n i).cohomologyPresheaf 0).map
        (projSpaceOpenComplementEtaleHom Ω 1).op) := by
  let S := Spec (.of Ω); let P := projSpaceOver S 2; let F := smallEtaleTateTwist P n i
  let incl := projSpaceOpenComplementIncl Ω 1; let j := projSpaceOpenComplementEtaleHom Ω 1
  let A := Additive (rootsOfUnity n Ω)
  have _ : ConnectedSpace P := (projSpaceSchemeIsoOver Ω 2).hom.homeomorph.connectedSpace_iff.mp
    (inferInstanceAs (ConnectedSpace (projectiveLine Ω)))
  have _ : ConnectedSpace (affineSpaceScheme Ω 1) :=
    inferInstanceAs (ConnectedSpace (affineSpace Ω 1))
  let eLC : F ≅ P.smallEtaleLocallyConstantAb A :=
    smallEtaleTateTwistIsoMu (projSpaceProj S 2) n hn i ≪≫
      smallEtaleMuIsoLocallyConstant (projSpaceProj S 2) n hn
  let T := Scheme.Etale.mk (𝟙 P); let U := Scheme.Etale.mk incl
  let e0T := cohomologyZeroSectionsEquiv F T; let e0U := cohomologyZeroSectionsEquiv F U
  suffices hsec : Function.Bijective (F.obj.map j.op) from
    (Function.Bijective.of_comp_iff' e0U.bijective _).mp
      ((funext fun x ↦ cohomologyZeroSectionsEquiv_naturality_left F j x :
        ⇑e0U ∘ ⇑((F.cohomologyPresheaf 0).map j.op) = ⇑(F.obj.map j.op) ∘ ⇑e0T) ▸
        hsec.comp e0T.bijective)
  let eLT := (((sheafToPresheaf P.smallEtaleTopology AddCommGrpCat.{u}).mapIso eLC).app
    (op T)).addCommGroupIsoToAddEquiv
  let eLU := (((sheafToPresheaf P.smallEtaleTopology AddCommGrpCat.{u}).mapIso eLC).app
    (op U)).addCommGroupIsoToAddEquiv
  refine (Function.Bijective.of_comp_iff' eLU.bijective _).mp
    ((funext fun x ↦ ConcreteCategory.congr_hom (eLC.hom.hom.naturality j.op) x :
      ⇑eLU ∘ ⇑(F.obj.map j.op) = ⇑((P.smallEtaleLocallyConstantAb A).obj.map j.op) ∘ ⇑eLT) ▸ ?_)
  let evP := connectedLocallyConstantAddEquiv P A
  let evU := connectedLocallyConstantAddEquiv (affineSpaceScheme Ω 1) A
  exact ((Function.Bijective.of_comp_iff' evU.bijective _).mp <|
    (Function.Bijective.of_comp_iff _ evP.symm.bijective).mp
      ((funext fun _ ↦ rfl : ⇑evU ∘ ⇑((P.smallEtaleLocallyConstantAb A).obj.map j.op) ∘
        ⇑evP.symm = id) ▸ Function.bijective_id)).comp eLT.bijective
private lemma hasHyperplaneGysin_one_zero (Ω : Type u) [Field Ω] [IsSepClosed Ω] (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Ω)) (i : ℤ)
    (htoH'_bij : Function.Bijective (Sheaf.relativeH'.toH'
      (smallEtaleTateTwist (projSpaceOver (Spec (.of Ω)) 2) n i)
      (projSpaceOpenComplementEtaleHom Ω 1) 2)) :
    let S := Spec (.of Ω); let hnS := isUnitSpecOfField hn
    let j := projSpaceOpenComplementEtaleHom Ω 1
    let F := smallEtaleTateTwist (projSpaceOver S 2) n i
    ∃ (gysin : (smallEtaleTateTwist (projSpaceOver S 1) n (i - 1)).H 0 ≃+ F.relativeH' j 2),
      ∀ (k : ℕ) (hk : 0 = 2 * k) (a : (smallEtaleTateTwist S n (i - (k + 1 : ℕ))).H 0),
        (F.cohomologyPresheafObjIsoH 2 (Scheme.Etale.mkIdTerminal (projSpaceOver S 2))).hom
          (Sheaf.relativeH'.toH' F j 2 (gysin (eqToHom (congrArg
              (smallEtaleTateTwist (projSpaceOver S 1) n (i - 1)).H
              (show 0 + 2 * k = 0 by omega))
            (projSpaceCohomologyTermMap S 1 n hnS (i - 1) k 0
              (Sheaf.H.map (eqToHom (by congr 1; omega)) 0 a))))) =
        eqToHom (congrArg F.H (show 0 + 2 * (k + 1) = 2 by omega))
          (projSpaceCohomologyTermMap S 2 n hnS i (k + 1) 0 a) := by
  intro S hnS j F; let hT := Scheme.Etale.mkIdTerminal (projSpaceOver S 2)
  let eBase := (projSpaceZeroEtaleCohomologyAddEquiv S n hnS (i - 1) 0).symm
  let eTerm := AddEquiv.ofBijective (projSpaceCohomologyTermMap S 2 n hnS i 1 0)
    (bijective_projSpaceCohomologyTermMap_two_one Ω n hn i)
  let eRel := (F.cohomologyPresheafObjIsoH 2 hT).addCommGroupIsoToAddEquiv.symm.trans
    (AddEquiv.ofBijective _ htoH'_bij).symm
  refine ⟨eBase.trans (eTerm.trans eRel), fun k hk a ↦ ?_⟩; obtain rfl : k = 0 := by omega
  have ha_eq : eBase (eqToHom (congrArg (smallEtaleTateTwist (projSpaceOver S 1) n (i - 1)).H
        (show 0 + 2 * 0 = 0 by omega)) (projSpaceCohomologyTermMap S 1 n hnS (i - 1) 0 0
          (Sheaf.H.map (eqToHom (by congr 1; omega)) 0 a))) = a := by
    rw [eqToHom_refl, types_id_apply, projSpaceCohomologyTermMap_zero]; dsimp only [eBase]
    rw [← projSpaceZeroEtaleCohomologyAddEquiv_apply, AddEquiv.symm_apply_apply,
      ← Sheaf.H.map_comp_apply, show (eqToHom (by congr 1; omega) ≫ eqToHom (by congr 1; omega) :
        smallEtaleTateTwist S n (i - (0 + 1 : ℕ)) ⟶ smallEtaleTateTwist S n (i - 1)) = 𝟙 _ from
        (eqToHom_trans _ _).trans (eqToHom_refl _ rfl), Sheaf.H.map_id_apply]
  have hLHS (x : (smallEtaleTateTwist (projSpaceOver S 1) n (i - 1)).H 0) :
      (F.cohomologyPresheafObjIsoH 2 hT).hom
          (Sheaf.relativeH'.toH' F j 2 ((eBase.trans (eTerm.trans eRel)) x)) = eTerm (eBase x) := by
    dsimp only [AddEquiv.trans_apply, eRel]
    change (F.cohomologyPresheafObjIsoH 2 hT).hom ((AddEquiv.ofBijective _ htoH'_bij)
      ((AddEquiv.ofBijective _ htoH'_bij).symm
        ((F.cohomologyPresheafObjIsoH 2 hT).addCommGroupIsoToAddEquiv.symm _))) = _
    rw [AddEquiv.apply_symm_apply]
    exact (F.cohomologyPresheafObjIsoH 2 hT).addCommGroupIsoToAddEquiv.apply_symm_apply _
  rw [hLHS, ha_eq, eqToHom_refl, types_id_apply]; exact AddEquiv.ofBijective_apply _ _ a
/-- Unconditional geometric hyperplane purity and Gysin isomorphism for $d = 1$
($\mathbb{P}^0_\Omega \hookrightarrow \mathbb{P}^1_\Omega$, complement $\mathbb{A}^1_\Omega$). -/
theorem hasHyperplaneGysin_one (Ω : Type u) [Field Ω] [IsSepClosed Ω] (n : ℕ) [NeZero n]
    (hn : IsUnit (n : Ω)) : HasHyperplaneGysin Ω 1 n hn := by
  let S := Spec (.of Ω); let hnS := isUnitSpecOfField hn
  let P := projSpaceOver S 2; let j := projSpaceOpenComplementEtaleHom Ω 1
  let incl := projSpaceOpenComplementIncl Ω 1; let hT := Scheme.Etale.mkIdTerminal P
  have hnP : IsUnit (n : Γ(P, ⊤)) := isUnit_natCast_of_hom (projSpaceProj S 2) hnS
  have hAff := isEtaleAffineAcyclic_one Ω n hn
  have hOpenSub (i : ℤ) (r : ℕ) :
      Subsingleton ((smallEtaleTateTwist P n i).H' (r + 1) (Scheme.Etale.mk incl)) :=
    have := hAff.1 i r
    (openImmersionTateTwistH'AddEquiv incl n hnP i (r + 1)).injective.subsingleton
  have hP1Van (i : ℤ) {q : ℕ} (hq0 : q ≠ 0) (hq2 : q ≠ 2) :
      Subsingleton ((smallEtaleTateTwist P n i).H q) :=
    @Equiv.subsingleton _ _ ((smallEtaleTateTwistCohomologyPullbackAddEquivOfThickening
      (projSpaceSchemeIsoOver Ω 2).hom n hnP i q).trans (((Sheaf.functorH
        (projectiveLine Ω).smallEtaleTopology q).mapIso (smallEtaleTateTwistIsoMu
          (projSpaceToSpec Ω 2) n hn i)).addCommGroupIsoToAddEquiv)).toEquiv
      (subsingleton_projLine_H_mu_of_ne_zero_ne_two Ω n hn hq0 hq2)
  intro i; let F := smallEtaleTateTwist P n i
  have hH0_bij := bijective_projLine_H0_restrict Ω n hn i
  have _ := hP1Van i (q := 1) (by decide) (by decide)
  have _ : Subsingleton (F.H' 1 (Scheme.Etale.mk (𝟙 P))) :=
    (F.cohomologyPresheafObjIsoH 1 hT).addCommGroupIsoToAddEquiv.injective.subsingleton
  have hR0 : Subsingleton (F.relativeH' j 0) := subsingleton_of_forall_eq 0 fun x ↦ by
    have h2 : Sheaf.relativeH'.toH' F j 0 x = 0 := hH0_bij.1
      (((Sheaf.relativeH'.exact_toH'_cohomologyPresheaf_map F j 0 _).mpr ⟨x, rfl⟩).trans
        (map_zero _).symm)
    have h3 : (Sheaf.relativeH'.zeroEquiv F j x : F.obj.obj (op (Scheme.Etale.mk (𝟙 P)))) = 0 := by
      rw [← Sheaf.relativeH'.freeYonedaSheafSectionsEquiv_addEquiv₀_toH' F j x, h2,
        map_zero, map_zero, map_zero]
    exact (Sheaf.relativeH'.zeroEquiv F j).injective <| Subtype.ext <|
      h3.trans (congrArg Subtype.val (map_zero (Sheaf.relativeH'.zeroEquiv F j))).symm
  have hR1 : Subsingleton (F.relativeH' j 1) := subsingleton_of_forall_eq 0 fun x ↦ by
    obtain ⟨u, hu⟩ :=
      (Sheaf.relativeH'.exact_δ_toH' F j (show 1 + 0 = 1 by rfl) x).mp (Subsingleton.elim _ _)
    obtain ⟨v, rfl⟩ := hH0_bij.2 u
    exact hu.symm.trans
      ((Sheaf.relativeH'.exact_cohomologyPresheaf_map_δ F j (show 1 + 0 = 1 by rfl) _).mpr ⟨v, rfl⟩)
  have htoH'_bij (r : ℕ) : Function.Bijective (Sheaf.relativeH'.toH' F j (r + 2)) := by
    have _ := hOpenSub i r; have _ := hOpenSub i (r + 1)
    refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun y ↦
      (Sheaf.relativeH'.exact_toH'_cohomologyPresheaf_map F j (r + 2) y).mp (Subsingleton.elim _ _)⟩
    obtain ⟨u, hu⟩ :=
      (Sheaf.relativeH'.exact_δ_toH' F j (show 1 + (r + 1) = r + 2 by omega) x).mp hx
    rw [Subsingleton.elim u 0, map_zero] at hu; exact hu.symm
  refine ⟨hR0, hR1, fun r ↦ ?_⟩
  cases r with
  | zero => exact hasHyperplaneGysin_one_zero Ω n hn i (htoH'_bij 0)
  | succ r =>
      have _ : Subsingleton ((smallEtaleTateTwist S n (i - 1)).H (r + 1)) := inferInstance
      have _ : Subsingleton ((smallEtaleTateTwist (projSpaceOver S 1) n (i - 1)).H (r + 1)) :=
        (projSpaceZeroEtaleCohomologyAddEquiv S n hnS (i - 1) (r + 1)).symm.injective.subsingleton
      have _ : Subsingleton (F.H (r + 3)) := hP1Van i (by omega) (by omega)
      have _ : Subsingleton (F.H' (r + 3) (Scheme.Etale.mk (𝟙 P))) :=
        (F.cohomologyPresheafObjIsoH (r + 3) hT).addCommGroupIsoToAddEquiv.injective.subsingleton
      have _ : Subsingleton (F.relativeH' j (r + 3)) := (htoH'_bij (r + 1)).1.subsingleton
      refine ⟨{ toFun := fun _ ↦ 0, invFun := fun _ ↦ 0, left_inv := fun _ ↦ Subsingleton.elim _ _,
                right_inv := fun _ ↦ Subsingleton.elim _ _,
                map_add' := fun _ _ ↦ (add_zero 0).symm }, fun _ _ _ ↦ Subsingleton.elim _ _⟩
end MayerVietorisTorsorAndLowDim
/-! ### 3. Ground Witnesses and Characteristic-$p$ Sharpness -/
section GroundWitnesses
/-- $2$ is a unit in `SeparableClosure ℚ`. -/
lemma isUnit_two_sepClosure_rat : IsUnit (2 : SeparableClosure ℚ) := isUnit_iff_ne_zero.mpr <| by
  simpa only [map_ofNat, map_zero] using
    (algebraMap ℚ (SeparableClosure ℚ)).injective.ne (show (2 : ℚ) ≠ 0 by norm_num)
/-- $2$ is a unit in `SeparableClosure (ZMod 3)`. -/
lemma isUnit_two_sepClosure_zmod3 : IsUnit (2 : SeparableClosure (ZMod 3)) :=
  isUnit_iff_ne_zero.mpr <| by simpa only [map_ofNat, map_zero] using
    (algebraMap (ZMod 3) (SeparableClosure (ZMod 3))).injective.ne (by decide : (2 : ZMod 3) ≠ 0)
/-- Concrete ground witness: `HasHyperplaneGysin` for $d = 0$, $n = 2$ over `SeparableClosure ℚ`. -/
theorem hasHyperplaneGysin_zero_sepClosure_rat :
    HasHyperplaneGysin (SeparableClosure ℚ) 0 2 isUnit_two_sepClosure_rat :=
  hasHyperplaneGysin_zero (SeparableClosure ℚ) 2 isUnit_two_sepClosure_rat
/-- Concrete ground witness: `HasHyperplaneGysin` for $d = 1$, $n = 2$ over `SeparableClosure ℚ`. -/
theorem hasHyperplaneGysin_one_sepClosure_rat :
    HasHyperplaneGysin (SeparableClosure ℚ) 1 2 isUnit_two_sepClosure_rat :=
  hasHyperplaneGysin_one (SeparableClosure ℚ) 2 isUnit_two_sepClosure_rat
/-- Positive-characteristic witness: `HasHyperplaneGysin` for $d = 1$, $n = 2$ over `𝔽₃ˢ`. -/
theorem hasHyperplaneGysin_one_sepClosure_zmod3 :
    HasHyperplaneGysin (SeparableClosure (ZMod 3)) 1 2 isUnit_two_sepClosure_zmod3 :=
  hasHyperplaneGysin_one (SeparableClosure (ZMod 3)) 2 isUnit_two_sepClosure_zmod3
/-- Concrete witness: unconditional étale acyclicity of $\mathbb{A}^1_{\mathbb{Q}^s}$ ($n = 2$). -/
theorem isEtaleAffineAcyclic_one_sepClosure_rat :
    IsEtaleAffineAcyclic (SeparableClosure ℚ) 1 2 isUnit_two_sepClosure_rat :=
  isEtaleAffineAcyclic_one (SeparableClosure ℚ) 2 isUnit_two_sepClosure_rat
/-- Characteristic-$p$ sharpness: in characteristic $2$, no primitive $2$-nd root of unity exists,
so the coprimality hypothesis `IsUnit (n : Ω)` cannot be dropped. -/
theorem not_isPrimitiveRoot_two_zmod2 (ζ : ZMod 2) : ¬ IsPrimitiveRoot ζ 2 := by
  intro h; have h2 : (2 : ℕ) ∣ 1 := h.dvd_of_pow_eq_one 1 <| by
    have hpow := h.pow_eq_one; fin_cases ζ <;> [exact absurd hpow (by decide); decide]
  omega
end GroundWitnesses
end PaperLib
