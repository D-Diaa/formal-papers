/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Properties
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.ProjClosedChart
public import PaperLib.RingTheory.CompleteIntersection.ConormalFreeLocus
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Finite Local Freeness of Conormal Sheaves for Flat Proper Deformations

Over any Noetherian local ring `(R, 𝔪_R)`, this module proves finite local freeness of the conormal
sheaf `f^* ℐ` (`(Scheme.Modules.pullback f).obj f.ker.sheaf`) for flat proper closed immersions
`f : X ↪ Y` over `Spec R` whose special fiber is locally a complete intersection, together with its
specialization to arbitrary projective closed subschemes `Proj (R[Z₀, …, Zᵣ] / J) ↪ ℙʳ_R`:

1. **Openness over local schemes** (`eq_top_of_mem_closedPoint_spec`): every open subset of `Spec R`
   containing the closed point `𝔪_R` equals `⊤`.
2. **General proper flat closed immersions** (`isFiniteLocallyFree_conormal_of_proper_flat_lci`):
   if `Y ⟶ Spec R` is flat and locally Noetherian, `f : X ↪ Y` is a closed immersion over `Spec R`
   with `X ⟶ Spec R` flat and proper, and `{V_j}_{j ∈ ι}` is any family of affine opens of `Y`
   covering `X` on which the special-fiber chart ideal `I_j mod 𝔪_R` is locally regular, then
   `f^* ℐ` is finite locally free on `X`.
3. **Projective subschemes** (`isFiniteLocallyFree_pullback_ker_sheaf_of_ideal`,
   `isFiniteLocallyFree_pullback_ker_sheaf_of_ideal_univ`): specialization to
   `Proj (R[Z₀, …, Zᵣ] / J) ↪ ℙʳ_R` over any Noetherian local ring `R`, any residue map
   `κ : R →+* k` with `ker κ = 𝔪_R`, and any covering collection `S ⊆ Fin (r + 1)` of standard
   affine charts (in particular `S = Set.univ` with no cover hypothesis).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace MvPolynomial Module IsLocalRing
open PaperLib.RingTheory.CompleteIntersection
open scoped _root_.AlgebraicGeometry TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace PaperLib.AlgebraicGeometry.BrillNoetherModuli

open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry (tildeFunctorCompPullbackIso isFiniteLocallyFree_tilde)
open TauCeti.AlgebraicGeometry.BrillNoetherModuli

universe u

section LocalSchemeOpen

/-- Over any local ring `R`, an open subset of `Spec R` containing the closed point `maximalIdeal R`
is the whole space `⊤`. -/
theorem eq_top_of_mem_closedPoint_spec {R : Type u} [CommRing R] [IsLocalRing R]
    (W : (Spec (.of R)).Opens)
    (hmem : (⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩ :
      PrimeSpectrum R) ∈ W) :
    W = ⊤ := by
  obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hs_mem, hs_sub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hmem W.isOpen
  have hs_unit : IsUnit s := IsLocalRing.notMem_maximalIdeal.mp hs_mem
  apply le_antisymm le_top
  intro p _
  exact hs_sub (fun hs => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hs hs_unit))

end LocalSchemeOpen

section ConormalLocallyFree

private def openIsoCommRingIso {X : Scheme.{u}} {U : X.Opens} {B : CommRingCat.{u}}
    (e : (U : Scheme) ≅ Spec B) : B ≅ Γ(X, U) :=
  (Scheme.ΓSpecIso B).symm ≪≫ Scheme.Γ.mapIso e.op ≪≫ U.topIso

private lemma openIso_inv_ι_eq_specMap_fromSpec {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {B : CommRingCat.{u}} (e : (U : Scheme) ≅ Spec B) :
    e.inv ≫ U.ι = Spec.map (openIsoCommRingIso e).inv ≫ hU.fromSpec := by
  rw [← hU.isoSpec_hom_fromSpec, ← Category.assoc]
  refine congrArg (· ≫ hU.fromSpec) ?_
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso Γ(X, U)).inv]
  rw [Scheme.Hom.comp_appTop, hU.isoSpec_hom_appTop, ← Category.assoc, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp, ← Scheme.ΓSpecIso_inv_naturality]
  simp only [openIsoCommRingIso, Iso.trans_inv, Iso.symm_inv,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change _ = U.topIso.inv ≫ Scheme.Γ.map e.inv.op
  rw [Scheme.Γ_map_op]
  rfl

private lemma cotangent_cast_smul {P : Type u} [CommRing P]
    (Γ : CommRingCat.{u}) (M : ModuleCat.{u} Γ)
    {I₁ I₂ : Ideal P} (h : I₁ = I₂)
    (e₀ : I₁.Cotangent ≃+ M) (eB : (P ⧸ I₂) ≃+* Γ)
    (hsmul : ∀ (b : P ⧸ I₁) (z : I₁.Cotangent),
      e₀ (b • z) = eB (Ideal.quotEquivOfEq h b) • e₀ z)
    (b : P ⧸ I₂) (z : I₂.Cotangent) :
    (h ▸ e₀ : I₂.Cotangent ≃+ M) (b • z) = eB b • (h ▸ e₀ : I₂.Cotangent ≃+ M) z := by
  subst h
  have h1 : Ideal.quotEquivOfEq rfl b = b := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    rfl
  simpa only [h1] using hsmul b z

private def extendScalarsIsoCotangent {P : Type u} [CommRing P] (I : Ideal P)
    (Γ : CommRingCat.{u}) (M : ModuleCat.{u} Γ)
    (eB : (P ⧸ I) ≃+* Γ) (φ : Γ ⟶ CommRingCat.of (P ⧸ I))
    (hφ : ∀ s : Γ, φ.hom s = eB.symm s)
    (eCon : I.Cotangent ≃+ M)
    (heCon_smul : ∀ (b : P ⧸ I) (z : I.Cotangent), eCon (b • z) = eB b • eCon z) :
    (ModuleCat.extendScalars φ.hom).obj M ≅ ModuleCat.of (P ⧸ I) I.Cotangent := by
  let B := P ⧸ I
  let _ : Algebra Γ B := φ.hom.toAlgebra
  let _ : Module Γ I.Cotangent := Module.compHom I.Cotangent φ.hom
  have _ : IsScalarTower Γ B I.Cotangent := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have heCon_symm_smul : ∀ (s : Γ) (w : M), eCon.symm (s • w) = eB.symm s • eCon.symm w :=
    fun s w => eCon.injective (by
      rw [heCon_smul, eB.apply_symm_apply, eCon.apply_symm_apply, eCon.apply_symm_apply])
  let toFunLin : (B ⊗[Γ] M) →ₗ[B] I.Cotangent :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun b =>
          { toFun := fun w => b • eCon.symm w
            map_add' := fun x y => by rw [map_add, smul_add]
            map_smul' := fun s w => by
              change b • eCon.symm (s • w) = φ.hom s • (b • eCon.symm w)
              rw [hφ s, heCon_symm_smul, smul_smul, smul_smul, mul_comm] }
        map_add' := fun b₁ b₂ => LinearMap.ext fun w => add_smul b₁ b₂ _
        map_smul' := fun b₁ b₂ => LinearMap.ext fun w => by
          change (b₁ * b₂) • eCon.symm w = b₁ • (b₂ • eCon.symm w)
          rw [mul_smul] }
  let invFunLin : I.Cotangent →ₗ[B] (B ⊗[Γ] M) :=
    { toFun := fun z => (1 : B) ⊗ₜ[Γ] eCon z
      map_add' := fun x y => by rw [map_add, TensorProduct.tmul_add]
      map_smul' := fun b z => by
        rw [heCon_smul]
        change (1 : B) ⊗ₜ[Γ] (eB b • eCon z) = b • ((1 : B) ⊗ₜ[Γ] eCon z)
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]
        change (φ.hom (eB b) * 1) ⊗ₜ[Γ] eCon z = (b * 1) ⊗ₜ[Γ] eCon z
        rw [hφ, eB.symm_apply_apply] }
  let eMod : (B ⊗[Γ] M) ≃ₗ[B] I.Cotangent :=
    LinearEquiv.ofLinearMap toFunLin invFunLin
      (LinearMap.ext fun z => by
        change (1 : B) • eCon.symm (eCon z) = z
        rw [eCon.symm_apply_apply, one_smul])
      (LinearMap.ext fun t => by
        refine TensorProduct.inductionOn t (fun b w => ?_) (fun x y hx hy => by
          rw [map_add, hx, hy, map_add])
        change (1 : B) ⊗ₜ[Γ] eCon (b • eCon.symm w) = b ⊗ₜ[Γ] w
        rw [heCon_smul, eCon.apply_symm_apply, ← TensorProduct.smul_tmul, Algebra.smul_def]
        change (φ.hom (eB b) * 1) ⊗ₜ[Γ] w = b ⊗ₜ[Γ] w
        rw [hφ, eB.symm_apply_apply, mul_one])
  exact ModuleCat.extendScalarsAlgebraMapIso (S := B) M ≪≫ eMod.toModuleIso

private def pullback_openIso_conormal_iso_tilde
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]
    {V : Y.Opens} (hV : IsAffineOpen V) {U : X.Opens} (hU : IsAffineOpen U)
    (hpre : f ⁻¹ᵁ V = U)
    {P : Type u} [CommRing P] (I : Ideal P)
    (eV : P ≃+* Γ(Y, V))
    (e : (U : Scheme) ≅ Spec (.of (P ⧸ I)))
    (hcomp : ∀ p : P,
      (openIsoCommRingIso e).commRingCatIsoToRingEquiv (Ideal.Quotient.mk I p) =
        X.presheaf.map (eqToHom hpre.symm).op (f.app V (eV p))) :
    (Scheme.Modules.pullback (e.inv ≫ U.ι)).obj
        ((Scheme.Modules.pullback f).obj f.ker.sheaf) ≅
      tilde (ModuleCat.of (P ⧸ I) I.Cotangent) := by
  let B := P ⧸ I
  let M_con : X.Modules := (Scheme.Modules.pullback f).obj f.ker.sheaf
  have _ : M_con.IsQuasicoherent := inferInstance
  let eComm : CommRingCat.of B ≅ Γ(X, U) := openIsoCommRingIso e
  let eB : B ≃+* Γ(X, U) := eComm.commRingCatIsoToRingEquiv
  let π_j : P →+* Γ(X, U) := eB.toRingHom.comp (Ideal.Quotient.mk I)
  have hπ_surj : Function.Surjective π_j := eB.surjective.comp Ideal.Quotient.mk_surjective
  have hker_eq : RingHom.ker π_j = I := by
    ext p
    rw [RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      map_eq_zero_iff _ eB.injective, Ideal.Quotient.eq_zero_iff_mem]
  let eCon0 : (RingHom.ker π_j).Cotangent ≃+ Γ(M_con, U) :=
    chartConormalEquiv f hV hU hpre eV π_j hcomp hπ_surj
  have heB_eq : RingHom.quotientKerEquivOfSurjective hπ_surj =
      (Ideal.quotEquivOfEq hker_eq).trans eB := by
    ext x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  let φ : Γ(X, U) ⟶ .of B := eComm.inv
  have hg_eq : e.inv ≫ U.ι = Spec.map φ ≫ hU.fromSpec := openIso_inv_ι_eq_specMap_fromSpec hU e
  have _ : (M_con.restrict hU.fromSpec).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor hU.fromSpec M_con
  have _ : IsIso (M_con.restrict hU.fromSpec).fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (M_con.restrict hU.fromSpec)
  let MU : ModuleCat.{u} Γ(X, U) := ModuleCat.of Γ(X, U) Γ(M_con, U)
  let eTildeU : M_con.restrict hU.fromSpec ≅ tilde MU :=
    (asIso (M_con.restrict hU.fromSpec).fromTildeΓ).symm ≪≫
      (tilde.functor Γ(X, U)).mapIso (M_con.fromSpecSectionsEquiv hU).toModuleIso.symm
  let ePull1 : (Scheme.Modules.pullback (e.inv ≫ U.ι)).obj M_con ≅
      tilde ((ModuleCat.extendScalars φ.hom).obj MU) :=
    (Scheme.Modules.pullbackCongr hg_eq).app M_con ≪≫
      ((Scheme.Modules.pullbackComp (Spec.map φ) hU.fromSpec).app M_con).symm ≪≫
      (Scheme.Modules.pullback (Spec.map φ)).mapIso
        (((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app M_con).symm ≪≫ eTildeU) ≪≫
      (tildeFunctorCompPullbackIso φ).app MU
  let eCon : I.Cotangent ≃+ MU := hker_eq ▸ eCon0
  have heCon_smul : ∀ (b : B) (z : I.Cotangent), eCon (b • z) = eB b • eCon z :=
    cotangent_cast_smul Γ(X, U) MU hker_eq eCon0 eB fun b z => by
      have h := chartConormalEquiv_smul f hV hU hpre eV π_j hcomp hπ_surj b z
      rw [heB_eq] at h
      exact h
  exact ePull1 ≪≫ (tilde.functor (.of B)).mapIso
    (extendScalarsIsoCotangent I Γ(X, U) MU eB φ (fun _ => rfl) eCon heCon_smul)

private lemma isFiniteLocallyFree_pullback_specMap_of_iso_tilde
    {X : Scheme.{u}} (M : X.Modules)
    {R S : CommRingCat.{u}} (φ : R ⟶ S) (N : ModuleCat.{u} R) (P : ModuleCat.{u} S)
    (g : Spec R ⟶ X)
    (e : (Scheme.Modules.pullback g).obj M ≅ tilde N)
    (eExt : (ModuleCat.extendScalars φ.hom).obj N ≅ P)
    [Module.Finite S P] [Module.Projective S P] :
    Scheme.Modules.isFiniteLocallyFree (Spec S)
      ((Scheme.Modules.pullback (Spec.map φ ≫ g)).obj M) := by
  let ePull : (Scheme.Modules.pullback (Spec.map φ ≫ g)).obj M ≅ tilde P :=
    ((Scheme.Modules.pullbackComp (Spec.map φ) g).app M).symm ≪≫
      (Scheme.Modules.pullback (Spec.map φ)).mapIso e ≪≫
      (tildeFunctorCompPullbackIso φ).app N ≪≫
      (tilde.functor S).mapIso eExt
  exact (Scheme.Modules.isFiniteLocallyFree _).prop_of_iso ePull.symm
    (isFiniteLocallyFree_tilde P)

private lemma isFiniteLocallyFree_pullback_localization_of_iso_tilde
    {X : Scheme.{u}} (M : X.Modules)
    {B : Type u} [CommRing B] {N : Type u} [AddCommGroup N] [Module B N] [Module.Finite B N]
    (g : Spec (.of B) ⟶ X)
    (e : (Scheme.Modules.pullback g).obj M ≅ tilde (ModuleCat.of B N))
    (f : B)
    (hproj : Module.Projective (Localization.Away f) (LocalizedModule.Away f N)) :
    Scheme.Modules.isFiniteLocallyFree (Spec (.of (Localization.Away f)))
      ((Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away f))) ≫ g)).obj M) := by
  have _ : Module.Projective (Localization.Away f) (LocalizedModule.Away f N) := hproj
  exact isFiniteLocallyFree_pullback_specMap_of_iso_tilde M
    (CommRingCat.ofHom (algebraMap B (Localization.Away f)))
    (ModuleCat.of B N)
    (ModuleCat.of (Localization.Away f) (LocalizedModule.Away f N))
    g e ((ModuleCat.of B N).extendScalarsLocalizationIso (Submonoid.powers f))

private lemma fromSpec_comp_over_eq_specMap {R : Type u} [CommRing R]
    {Z : Scheme.{u}} [Z.Over (Spec (.of R))] {U : Z.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ (Z ↘ Spec (.of R)) =
      Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ (Z ↘ Spec (.of R)).appLE ⊤ U (by simp)) := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of R)).inv, ← cancel_mono (Scheme.ΓSpecIso Γ(Z, U)).hom]
  rw [← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  congr 1
  have hle : (⊤ : (Spec Γ(Z, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U := by
    rw [hU.fromSpec_preimage_self]
  have happTop :
      (hU.fromSpec ≫ (Z ↘ Spec (.of R))).appTop =
        (hU.fromSpec ≫ (Z ↘ Spec (.of R))).appLE ⊤ ⊤ (by simp) := by
    simp [Scheme.Hom.appTop, Scheme.Hom.appLE]
  rw [happTop, ← Scheme.Hom.appLE_comp_appLE hU.fromSpec (Z ↘ Spec (.of R)) ⊤ U ⊤ (by simp) hle,
    Category.assoc]
  have hfrom : hU.fromSpec.appLE U ⊤ hle ≫ (Scheme.ΓSpecIso Γ(Z, U)).hom = 𝟙 _ := by
    simp only [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc]
    rw [← Category.assoc ((Spec Γ(Z, U)).presheaf.map _), ← CategoryTheory.Functor.map_comp,
      ← op_comp]
    have heq : homOfLE hle ≫ eqToHom hU.fromSpec_preimage_self = 𝟙 (⊤ : (Spec Γ(Z, U)).Opens) :=
      Subsingleton.elim _ _
    rw [heq, op_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  rw [hfrom, Category.comp_id]

private lemma openIsoCommRingIso_isoSpec_trans {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {B : Type u} [CommRing B] (eB : B ≃+* Γ(X, U)) :
    openIsoCommRingIso (hU.isoSpec ≪≫ Scheme.Spec.mapIso eB.toCommRingCatIso.op) =
      eB.toCommRingCatIso := by
  apply Iso.ext
  change (Scheme.ΓSpecIso (.of B)).inv ≫
      ((hU.isoSpec.hom ≫ Spec.map eB.toCommRingCatIso.hom).appTop ≫ U.topIso.hom) =
    eB.toCommRingCatIso.hom
  rw [Scheme.Hom.comp_appTop, hU.isoSpec_hom_appTop, ← Category.assoc, ← Category.assoc,
    ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **Finite local freeness of the conormal sheaf for flat proper closed immersions.**
Over any Noetherian local ring `(R, 𝔪_R)`, let `Y ⟶ Spec R` be flat and locally Noetherian, and let
`f : X ↪ Y` be a closed immersion over `Spec R` such that `X ⟶ Spec R` is flat and proper. If
`{V_j}_{j ∈ ι}` is any family of affine open subschemes of `Y` covering `X` such that for each `j`,
the special-fiber chart ideal `ker (f.app (V j)) mod 𝔪_R` is locally regular, then the conormal
sheaf `(Scheme.Modules.pullback f).obj f.ker.sheaf` is finite locally free on `X`. -/
theorem isFiniteLocallyFree_conormal_of_proper_flat_lci
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))]
    (f : X ⟶ Y) [IsClosedImmersion f] [f.IsOver (Spec (.of R))]
    [IsProper (X ↘ Spec (.of R))] [Flat (X ↘ Spec (.of R))]
    [IsLocallyNoetherian Y] [Flat (Y ↘ Spec (.of R))]
    {ι : Type*} (V : ι → Y.Opens) (hV : ∀ j, IsAffineOpen (V j))
    (hcov : ⨆ j, f ⁻¹ᵁ (V j) = ⊤)
    (hlci : ∀ j,
      let φY : CommRingCat.of R ⟶ Γ(Y, V j) :=
        (Scheme.ΓSpecIso (.of R)).inv ≫ (Y ↘ Spec (.of R)).appLE ⊤ (V j) (by simp)
      let _ : Algebra R Γ(Y, V j) := φY.hom.toAlgebra
      IsLocallyRegularIdeal
        ((RingHom.ker (f.app (V j)).hom).map
          (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R Γ(Y, V j)))))) :
    Scheme.Modules.isFiniteLocallyFree X
      ((Scheme.Modules.pullback f).obj f.ker.sheaf) := by
  let π : X ⟶ Spec (.of R) := X ↘ Spec (.of R)
  let M_con : X.Modules := (Scheme.Modules.pullback f).obj f.ker.sheaf
  let U : ι → X.Opens := fun j => f ⁻¹ᵁ (V j)
  have hU : ∀ j, IsAffineOpen (U j) := fun j => (hV j).preimage f
  have hsurj : ∀ j, Function.Surjective (f.app (V j)).hom := fun j =>
    Scheme.Hom.app_surjective f (V j) (hV j)
  let P : ι → Type u := fun j => Γ(Y, V j)
  let I : ∀ j, Ideal (P j) := fun j => RingHom.ker (f.app (V j)).hom
  let B : ι → Type u := fun j => P j ⧸ I j
  let eB : ∀ j, B j ≃+* Γ(X, U j) := fun j => RingHom.quotientKerEquivOfSurjective (hsurj j)
  let eU : ∀ j, (U j : Scheme.{u}) ≅ Spec (.of (B j)) := fun j =>
    (hU j).isoSpec ≪≫ Scheme.Spec.mapIso (eB j).toCommRingCatIso.op
  let g : ∀ j, Spec (.of (B j)) ⟶ X := fun j => (eU j).inv ≫ (U j).ι
  have hφY_spec : ∀ j,
      (hV j).fromSpec ≫ (Y ↘ Spec (.of R)) =
        Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ (Y ↘ Spec (.of R)).appLE ⊤ (V j) (by simp)) :=
    fun j => fromSpec_comp_over_eq_specMap (hV j)
  have hφX_eq : ∀ j,
      (Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ (U j) (by simp) =
        ((Scheme.ΓSpecIso (.of R)).inv ≫ (Y ↘ Spec (.of R)).appLE ⊤ (V j) (by simp)) ≫
          f.app (V j) := fun j => by
    rw [Category.assoc]
    congr 1
    have h1 := Scheme.Hom.appLE_comp_appLE f (Y ↘ Spec (.of R)) ⊤ (V j) (U j) (by simp) le_rfl
    have h2 : f.appLE (V j) (U j) le_rfl = f.app (V j) := by
      simp only [Scheme.Hom.appLE, homOfLE_refl, op_id]
      rw [X.presheaf.map_id, Category.comp_id]
    rw [h2] at h1
    have hcomp : f ≫ (Y ↘ Spec (.of R)) = X ↘ Spec (.of R) := comp_over f (Spec (.of R))
    have h3 : (f ≫ (Y ↘ Spec (.of R))).appLE ⊤ (U j) (by simp) =
        (X ↘ Spec (.of R)).appLE ⊤ (U j) (by simp) := by
      simp only [hcomp]
    exact h3.symm.trans h1.symm
  have hg_over : ∀ j,
      let φY : CommRingCat.of R ⟶ Γ(Y, V j) :=
        (Scheme.ΓSpecIso (.of R)).inv ≫ (Y ↘ Spec (.of R)).appLE ⊤ (V j) (by simp)
      let _ : Algebra R (P j) := φY.hom.toAlgebra
      g j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap R (B j))) := fun j => by
    let φY : CommRingCat.of R ⟶ Γ(Y, V j) :=
      (Scheme.ΓSpecIso (.of R)).inv ≫ (Y ↘ Spec (.of R)).appLE ⊤ (V j) (by simp)
    let _ : Algebra R (P j) := φY.hom.toAlgebra
    dsimp only [g, π, eU]
    rw [Iso.trans_inv, Category.assoc, Category.assoc, ← Category.assoc (hU j).isoSpec.inv,
      (hU j).isoSpec_inv_ι, fromSpec_comp_over_eq_specMap (hU j)]
    change Spec.map (eB j).toCommRingCatIso.inv ≫
        Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appLE ⊤ (U j) (by simp)) =
      Spec.map (CommRingCat.ofHom (algebraMap R (B j)))
    rw [← Spec.map_comp, hφX_eq j]
    congr 1
    ext r
    change (eB j).symm (f.app (V j) (φY.hom r)) = Ideal.Quotient.mk (I j) (φY.hom r)
    exact (eB j).symm_apply_apply (Ideal.Quotient.mk (I j) (φY.hom r))
  have hnoeth : ∀ j, IsNoetherianRing (P j) := fun j =>
    IsLocallyNoetherian.component_noetherian ⟨V j, hV j⟩
  have hflatP : ∀ j,
      let φY : CommRingCat.of R ⟶ Γ(Y, V j) :=
        (Scheme.ΓSpecIso (.of R)).inv ≫ (Y ↘ Spec (.of R)).appLE ⊤ (V j) (by simp)
      let _ : Algebra R (P j) := φY.hom.toAlgebra
      Module.Flat R (P j) := fun j => by
    let φY : CommRingCat.of R ⟶ Γ(Y, V j) :=
      (Scheme.ΓSpecIso (.of R)).inv ≫ (Y ↘ Spec (.of R)).appLE ⊤ (V j) (by simp)
    let _ : Algebra R (P j) := φY.hom.toAlgebra
    have hfl : Flat ((hV j).fromSpec ≫ (Y ↘ Spec (.of R))) := inferInstance
    rw [hφY_spec j, Flat.SpecMap_iff] at hfl
    exact RingHom.flat_algebraMap_iff.mp hfl
  have hflatB : ∀ j,
      let φY : CommRingCat.of R ⟶ Γ(Y, V j) :=
        (Scheme.ΓSpecIso (.of R)).inv ≫ (Y ↘ Spec (.of R)).appLE ⊤ (V j) (by simp)
      let _ : Algebra R (P j) := φY.hom.toAlgebra
      Module.Flat R (B j) := fun j => by
    let φY : CommRingCat.of R ⟶ Γ(Y, V j) :=
      (Scheme.ΓSpecIso (.of R)).inv ≫ (Y ↘ Spec (.of R)).appLE ⊤ (V j) (by simp)
    let _ : Algebra R (P j) := φY.hom.toAlgebra
    have hfl : Flat (g j ≫ π) := inferInstance
    rw [hg_over j, Flat.SpecMap_iff] at hfl
    exact RingHom.flat_algebraMap_iff.mp hfl
  have hg_free_open : ∀ j, IsOpen (g j '' Module.freeLocus (B j) (I j).Cotangent) := fun j => by
    have _ : IsNoetherianRing (P j) := hnoeth j
    have _ : Module.FinitePresentation (B j) (I j).Cotangent :=
      cotangent_finitePresentation_of_noetherian (I j)
    exact (g j).isOpenEmbedding.isOpenMap _ Module.isOpen_freeLocus
  let F : ι → X.Opens := fun j => ⟨g j '' Module.freeLocus (B j) (I j).Cotangent, hg_free_open j⟩
  have hF_top : ⨆ j, F j = ⊤ := by
    let Z : Set X := ((⨆ j, F j : X.Opens) : Set X)ᶜ
    have hπZ_cl : IsClosed (π '' Z) := π.isClosedMap Z (⨆ j, F j).isOpen.isClosed_compl
    let W : (Spec (.of R)).Opens := ⟨(π '' Z)ᶜ, hπZ_cl.isOpen_compl⟩
    have hcl_mem :
        (⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩ :
          PrimeSpectrum R) ∈ W := by
      rintro ⟨y, hyZ, hπy⟩
      have hy_cov : y ∈ ⨆ j, U j := by
        rw [hcov]
        trivial
      rw [Opens.mem_iSup] at hy_cov
      obtain ⟨j, hyU⟩ := hy_cov
      let φY : CommRingCat.of R ⟶ Γ(Y, V j) :=
        (Scheme.ΓSpecIso (.of R)).inv ≫ (Y ↘ Spec (.of R)).appLE ⊤ (V j) (by simp)
      let _ : Algebra R (P j) := φY.hom.toAlgebra
      have _ : IsNoetherianRing (P j) := hnoeth j
      have _ : Module.Flat R (P j) := hflatP j
      let yU : (U j : Scheme) := ⟨y, hyU⟩
      let p : PrimeSpectrum (B j) := (eU j).hom yU
      have hgp : g j p = y := by
        change ((eU j).inv ≫ (U j).ι) ((eU j).hom yU) = y
        rw [Scheme.Hom.comp_apply]
        have hinv : (eU j).inv ((eU j).hom yU) = yU := by
          rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
          rfl
        rw [hinv]
        rfl
      have hp_over : (IsLocalRing.maximalIdeal R).map (algebraMap R (B j)) ≤ p.asIdeal := by
        have hπp : (g j ≫ π) p =
            (⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩ :
              PrimeSpectrum R) := by
          rw [Scheme.Hom.comp_apply, hgp, hπy]
        rw [hg_over j] at hπp
        have hcomap : p.asIdeal.comap (algebraMap R (B j)) = IsLocalRing.maximalIdeal R :=
          congrArg PrimeSpectrum.asIdeal hπp
        rw [Ideal.map_le_iff_le_comap, hcomap]
      have hp_free : p ∈ Module.freeLocus (B j) (I j).Cotangent :=
        mem_freeLocus_cotangent_of_flat_quotient_lci
          (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R).map (algebraMap R (P j))))
          Ideal.Quotient.mk_surjective Ideal.mk_ker (I j) (hflatB j) (hlci j) p hp_over
      exact hyZ (Opens.mem_iSup.mpr ⟨j, ⟨p, hp_free, hgp⟩⟩)
    have hW_top : W = ⊤ := eq_top_of_mem_closedPoint_spec W hcl_mem
    apply le_antisymm le_top
    intro y _
    by_contra hy
    have hmemW : π y ∈ (W : Set (Spec (.of R))) := by
      rw [hW_top]
      trivial
    exact hmemW ⟨y, hy, rfl⟩
  have hexists : ∀ x : X,
      ∃ (j : ι) (h : B j),
        (∃ w : Spec (.of (Localization.Away h)),
          (Spec.map (CommRingCat.ofHom (algebraMap (B j) (Localization.Away h))) ≫ g j) w = x) ∧
        Module.Projective (Localization.Away h) (LocalizedModule.Away h (I j).Cotangent) := by
    intro x
    have hxF : x ∈ ⨆ j, F j := by
      rw [hF_top]
      trivial
    rw [Opens.mem_iSup] at hxF
    obtain ⟨j, ⟨p, hp_free, hgp⟩⟩ := hxF
    have _ : IsNoetherianRing (P j) := hnoeth j
    have _ : Module.FinitePresentation (B j) (I j).Cotangent :=
      cotangent_finitePresentation_of_noetherian (I j)
    obtain ⟨_, ⟨_, ⟨h, rfl⟩, rfl⟩, hp_h, hh_sub⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp_free Module.isOpen_freeLocus
    have hproj : Module.Projective (Localization.Away h) (LocalizedModule.Away h (I j).Cotangent) :=
      Module.basicOpen_subset_freeLocus_iff.mp hh_sub
    obtain ⟨w, hw⟩ : p ∈ Set.range
        (Spec.map (CommRingCat.ofHom (algebraMap (B j) (Localization.Away h)))) := by
      rw [← Scheme.Hom.coe_opensRange]
      exact (Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (B j)) h).symm ▸ hp_h
    exact ⟨j, h, ⟨w, by rw [Scheme.Hom.comp_apply, hw, hgp]⟩, hproj⟩
  choose j_of h_of hcov_of hproj_of using hexists
  let 𝒰 : X.OpenCover :=
    Scheme.Cover.mkOfCovers X
      (fun x => Spec (.of (Localization.Away (h_of x))))
      (fun x =>
        Spec.map (CommRingCat.ofHom (algebraMap (B (j_of x)) (Localization.Away (h_of x)))) ≫
          g (j_of x))
      (fun x => let ⟨w, hw⟩ := hcov_of x; ⟨x, w, hw⟩)
      (fun _ => inferInstance)
  rw [Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback 𝒰 M_con]
  intro (x : X)
  have _ : IsNoetherianRing (P (j_of x)) := hnoeth (j_of x)
  have _ : Module.Finite (B (j_of x)) (I (j_of x)).Cotangent :=
    cotangent_finite_of_noetherian (I (j_of x))
  have hcomp_j : ∀ p : P (j_of x),
      (openIsoCommRingIso (eU (j_of x))).commRingCatIsoToRingEquiv
          (Ideal.Quotient.mk (I (j_of x)) p) =
        X.presheaf.map (eqToHom rfl).op (f.app (V (j_of x)) ((RingEquiv.refl _) p)) := by
    intro p
    rw [openIsoCommRingIso_isoSpec_trans (hU (j_of x)) (eB (j_of x))]
    change (eB (j_of x)) (Ideal.Quotient.mk (I (j_of x)) p) =
      X.presheaf.map (𝟙 _) (f.app (V (j_of x)) p)
    rw [CategoryTheory.Functor.map_id]
    rfl
  exact isFiniteLocallyFree_pullback_localization_of_iso_tilde M_con _
    (pullback_openIso_conormal_iso_tilde f (hV (j_of x)) (hU (j_of x)) rfl
      (I (j_of x)) (RingEquiv.refl _) (eU (j_of x)) hcomp_j)
    (h_of x) (hproj_of x)

/-- **Finite local freeness of the conormal sheaf on `Proj (R[Z]/J) ↪ ℙʳ_R`.**
Over any Noetherian local ring `(R, 𝔪_R)` with residue map `κ : R →+* k` (`ker κ = 𝔪_R`), if
`Proj (R[Z]/J) ⟶ Spec R` is flat and covered by a subset `S ⊆ Fin (r + 1)` of standard affine charts
whose special-fiber chart ideals `(J|_{Z_j = 1}) mod 𝔪_R` are locally regular, then the conormal
sheaf `(projClosedImmersion J)^* ℐ` is finite locally free on `Proj (R[Z]/J)`. -/
theorem isFiniteLocallyFree_pullback_ker_sheaf_of_ideal
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {k : Type*} [CommRing k]
    (κ : R →+* k) (hκ_surj : Function.Surjective κ)
    (hκ_ker : RingHom.ker κ = IsLocalRing.maximalIdeal R)
    {r : ℕ}
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R))
    (hflat : Flat (Proj J.quotientGrading ↘ Spec (.of R)))
    (S : Set (Fin (r + 1)))
    (hcov : ⨆ j ∈ S,
      Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j)) = ⊤)
    (hlci : ∀ j ∈ S, IsLocallyRegularIdeal
      ((J.toIdeal.map (TauCeti.dehomogenize j)).map (MvPolynomial.map κ))) :
    Scheme.Modules.isFiniteLocallyFree (Proj J.quotientGrading)
      ((Scheme.Modules.pullback (projClosedImmersion J)).obj
        (projClosedImmersion J).ker.sheaf) := by
  let 𝒳 := Proj J.quotientGrading
  let π : 𝒳 ⟶ Spec (.of R) := 𝒳 ↘ Spec (.of R)
  have _ : Flat π := hflat
  have _ : IsProper π := inferInstance
  let U : Fin (r + 1) → 𝒳.Opens := fun j =>
    Proj.basicOpen J.quotientGrading (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j))
  let I_ch : Fin (r + 1) → Ideal (MvPolynomial (Fin r) R) := fun j =>
    J.toIdeal.map (TauCeti.dehomogenize j)
  let B_ch : Fin (r + 1) → Type u := fun j => MvPolynomial (Fin r) R ⧸ I_ch j
  let g_ch : ∀ j : Fin (r + 1), Spec (.of (B_ch j)) ⟶ 𝒳 := fun j =>
    (projChartIsoSpec J j).inv ≫ (U j).ι
  have hg_flat : ∀ j : Fin (r + 1), Module.Flat R (B_ch j) := fun j => by
    have hfl : Flat (g_ch j ≫ π) := inferInstance
    dsimp only [g_ch, π] at hfl
    rw [Category.assoc, projChartIsoSpec_hom_over J j, Flat.SpecMap_iff] at hfl
    exact RingHom.flat_algebraMap_iff.mp hfl
  have hker_map :
      RingHom.ker (MvPolynomial.map κ : MvPolynomial (Fin r) R →+* MvPolynomial (Fin r) k) =
        (IsLocalRing.maximalIdeal R).map (algebraMap R (MvPolynomial (Fin r) R)) := by
    apply le_antisymm
    · intro p hp
      rw [RingHom.mem_ker] at hp
      have hcoeff : ∀ s : Fin r →₀ ℕ, p.coeff s ∈ IsLocalRing.maximalIdeal R := fun s => by
        rw [← hκ_ker, RingHom.mem_ker]
        have h1 := congrArg (fun q : MvPolynomial (Fin r) k => q.coeff s) hp
        rwa [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at h1
      rw [p.as_sum]
      refine Ideal.sum_mem _ fun s _ => ?_
      rw [MvPolynomial.monomial_eq, mul_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem (algebraMap R _) (hcoeff s))
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change MvPolynomial.map κ (MvPolynomial.C a) = 0
      have hka : κ a = 0 := RingHom.mem_ker.mp (hκ_ker.symm ▸ ha)
      rw [MvPolynomial.map_C, hka, map_zero]
  have hmap_surj : Function.Surjective
      (MvPolynomial.map κ : MvPolynomial (Fin r) R →+* MvPolynomial (Fin r) k) :=
    MvPolynomial.map_surjective κ hκ_surj
  have hg_free_open : ∀ j : Fin (r + 1),
      IsOpen (g_ch j '' Module.freeLocus (B_ch j) (I_ch j).Cotangent) := fun j => by
    have _ : Module.FinitePresentation (B_ch j) (I_ch j).Cotangent :=
      cotangent_finitePresentation_of_noetherian (I_ch j)
    exact (g_ch j).isOpenEmbedding.isOpenMap _ Module.isOpen_freeLocus
  let F_ch : Fin (r + 1) → 𝒳.Opens := fun j =>
    ⟨g_ch j '' Module.freeLocus (B_ch j) (I_ch j).Cotangent, hg_free_open j⟩
  have hF_top : ⨆ j ∈ S, F_ch j = ⊤ := by
    let Z : Set 𝒳 := ((⨆ j ∈ S, F_ch j : 𝒳.Opens) : Set 𝒳)ᶜ
    have hπZ_cl : IsClosed (π '' Z) := π.isClosedMap Z (⨆ j ∈ S, F_ch j).isOpen.isClosed_compl
    let W : (Spec (.of R)).Opens := ⟨(π '' Z)ᶜ, hπZ_cl.isOpen_compl⟩
    have hcl_mem :
        (⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩ :
          PrimeSpectrum R) ∈ W := by
      rintro ⟨y, hyZ, hπy⟩
      have hy_cov : y ∈ ⨆ j ∈ S, U j := by
        rw [hcov]
        trivial
      rw [Opens.mem_iSup] at hy_cov
      obtain ⟨j, hy_j⟩ := hy_cov
      rw [Opens.mem_iSup] at hy_j
      obtain ⟨hjS, hyU⟩ := hy_j
      let yU : (U j : Scheme) := ⟨y, hyU⟩
      let p : PrimeSpectrum (B_ch j) := (projChartIsoSpec J j).hom yU
      have hgp : g_ch j p = y := by
        change ((projChartIsoSpec J j).inv ≫ (U j).ι) ((projChartIsoSpec J j).hom yU) = y
        rw [Scheme.Hom.comp_apply]
        have hinv : (projChartIsoSpec J j).inv ((projChartIsoSpec J j).hom yU) = yU := by
          rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
          rfl
        rw [hinv]
        rfl
      have hp_over : (IsLocalRing.maximalIdeal R).map (algebraMap R (B_ch j)) ≤ p.asIdeal := by
        have hπp : (g_ch j ≫ π) p =
            (⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩ :
              PrimeSpectrum R) := by
          rw [Scheme.Hom.comp_apply, hgp, hπy]
        have hcomp : g_ch j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap R (B_ch j))) := by
          dsimp only [g_ch, π]
          rw [Category.assoc, projChartIsoSpec_hom_over J j]
        rw [hcomp] at hπp
        have hcomap : p.asIdeal.comap (algebraMap R (B_ch j)) = IsLocalRing.maximalIdeal R :=
          congrArg PrimeSpectrum.asIdeal hπp
        rw [Ideal.map_le_iff_le_comap, hcomap]
      have hp_free : p ∈ Module.freeLocus (B_ch j) (I_ch j).Cotangent :=
        mem_freeLocus_cotangent_of_flat_quotient_lci (MvPolynomial.map κ) hmap_surj hker_map
          (I_ch j) (hg_flat j) (hlci j hjS) p hp_over
      exact hyZ (Opens.mem_iSup.mpr ⟨j, Opens.mem_iSup.mpr ⟨hjS, ⟨p, hp_free, hgp⟩⟩⟩)
    have hW_top : W = ⊤ := eq_top_of_mem_closedPoint_spec W hcl_mem
    apply le_antisymm le_top
    intro y _
    by_contra hy
    have hmemW : π y ∈ (W : Set (Spec (.of R))) := by
      rw [hW_top]
      trivial
    exact hmemW ⟨y, hy, rfl⟩
  have hexists : ∀ x : 𝒳,
      ∃ (j : Fin (r + 1)) (f : B_ch j),
        (∃ w : Spec (.of (Localization.Away f)),
          (Spec.map (CommRingCat.ofHom (algebraMap (B_ch j) (Localization.Away f))) ≫
            g_ch j) w = x) ∧
        Module.Projective (Localization.Away f) (LocalizedModule.Away f (I_ch j).Cotangent) := by
    intro x
    have hxF : x ∈ ⨆ j ∈ S, F_ch j := by
      rw [hF_top]
      trivial
    rw [Opens.mem_iSup] at hxF
    obtain ⟨j, hxF_j⟩ := hxF
    rw [Opens.mem_iSup] at hxF_j
    obtain ⟨_, ⟨p, hp_free, hgp⟩⟩ := hxF_j
    have _ : Module.FinitePresentation (B_ch j) (I_ch j).Cotangent :=
      cotangent_finitePresentation_of_noetherian (I_ch j)
    obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hp_f, hf_sub⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp_free Module.isOpen_freeLocus
    have hproj :
        Module.Projective (Localization.Away f) (LocalizedModule.Away f (I_ch j).Cotangent) :=
      Module.basicOpen_subset_freeLocus_iff.mp hf_sub
    obtain ⟨w, hw⟩ : p ∈ Set.range
        (Spec.map (CommRingCat.ofHom (algebraMap (B_ch j) (Localization.Away f)))) := by
      rw [← Scheme.Hom.coe_opensRange]
      exact (Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (B_ch j)) f).symm ▸ hp_f
    exact ⟨j, f, ⟨w, by rw [Scheme.Hom.comp_apply, hw, hgp]⟩, hproj⟩
  let M_con : 𝒳.Modules :=
    (Scheme.Modules.pullback (projClosedImmersion J)).obj (projClosedImmersion J).ker.sheaf
  choose j_of f_of hcov_of hproj_of using hexists
  let 𝒰 : 𝒳.OpenCover :=
    Scheme.Cover.mkOfCovers 𝒳
      (fun x => Spec (.of (Localization.Away (f_of x))))
      (fun x =>
        Spec.map (CommRingCat.ofHom (algebraMap (B_ch (j_of x)) (Localization.Away (f_of x)))) ≫
          g_ch (j_of x))
      (fun x => let ⟨w, hw⟩ := hcov_of x; ⟨x, w, hw⟩)
      (fun _ => inferInstance)
  rw [Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback 𝒰 M_con]
  intro x
  have _ : Module.Finite (B_ch (j_of x)) (I_ch (j_of x)).Cotangent :=
    cotangent_finite_of_noetherian (I_ch (j_of x))
  exact isFiniteLocallyFree_pullback_localization_of_iso_tilde M_con _
    (pullback_openIso_conormal_iso_tilde (projClosedImmersion J)
      (isAffineOpen_projectiveSpaceBasicOpen R r (j_of x))
      (Proj.isAffineOpen_basicOpen J.quotientGrading _ (J.mk_X_mem_quotientGrading (j_of x))
        one_pos)
      (projClosedImmersion_preimage_basicOpen J (j_of x))
      (I_ch (j_of x))
      (projSpaceChartRingEquiv R r (j_of x))
      (projChartIsoSpec J (j_of x))
      fun p => (projClosedImmersion_app_projSpaceChartRingEquiv J (j_of x) p).symm)
    (f_of x) (hproj_of x)

/-- **Unconditional all-charts projective conormal local-freeness theorem.**
Over any Noetherian local ring `(R, 𝔪_R)` with residue map `κ : R →+* k` (`ker κ = 𝔪_R`), if
`Proj (R[Z]/J) ⟶ Spec R` is flat and every standard chart's special-fiber ideal
`(J|_{Z_j = 1}) mod 𝔪_R` is locally regular, then `(projClosedImmersion J)^* ℐ` is finite locally
free on `Proj (R[Z]/J)` (with no special chart-cover restriction). -/
theorem isFiniteLocallyFree_pullback_ker_sheaf_of_ideal_univ
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {k : Type*} [CommRing k]
    (κ : R →+* k) (hκ_surj : Function.Surjective κ)
    (hκ_ker : RingHom.ker κ = IsLocalRing.maximalIdeal R)
    {r : ℕ}
    (J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) R))
    (hflat : Flat (Proj J.quotientGrading ↘ Spec (.of R)))
    (hlci : ∀ j : Fin (r + 1), IsLocallyRegularIdeal
      ((J.toIdeal.map (TauCeti.dehomogenize j)).map (MvPolynomial.map κ))) :
    Scheme.Modules.isFiniteLocallyFree (Proj J.quotientGrading)
      ((Scheme.Modules.pullback (projClosedImmersion J)).obj
        (projClosedImmersion J).ker.sheaf) := by
  refine isFiniteLocallyFree_pullback_ker_sheaf_of_ideal κ hκ_surj hκ_ker J hflat Set.univ ?_
    (fun j _ => hlci j)
  apply le_antisymm le_top
  intro x _
  have hmem : (projClosedImmersion J) x ∈ ⨆ j : Fin (r + 1), projectiveSpaceBasicOpen R r j := by
    rw [iSup_projectiveSpaceBasicOpen R r]
    trivial
  rw [Opens.mem_iSup] at hmem
  obtain ⟨j, hj⟩ := hmem
  have hxU : x ∈ Proj.basicOpen J.quotientGrading
      (Ideal.Quotient.mk J.toIdeal (MvPolynomial.X j)) := by
    rw [← projClosedImmersion_preimage_basicOpen J j]
    exact hj
  exact Opens.mem_iSup.mpr ⟨j, Opens.mem_iSup.mpr ⟨Set.mem_univ j, hxU⟩⟩

end ConormalLocallyFree

end PaperLib.AlgebraicGeometry.BrillNoetherModuli
