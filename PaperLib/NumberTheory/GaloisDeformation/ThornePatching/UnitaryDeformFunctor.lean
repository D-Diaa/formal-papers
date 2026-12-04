/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Trunc
public import PaperLib.NumberTheory.GaloisDeformation.CentralizerRigidity
public import PaperLib.NumberTheory.GaloisDeformation.Obstruction
public import PaperLib.NumberTheory.GaloisDeformation.PolarizedGroup
public import PaperLib.NumberTheory.GaloisDeformation.PolarizedGroupDeformation
public import PaperLib.NumberTheory.GaloisDeformation.SelmerCondition
public import PaperLib.NumberTheory.GaloisDeformation.Subfunctor
public import PaperLib.NumberTheory.GaloisDeformation.ThornePatching.UnitaryInnerRigidity
public import PaperLib.NumberTheory.GaloisDeformation.UnitarySelmerBridge

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPowerSeries.Ideal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Polarized Deformation Functors, Tangent Duality, Framing Isomorphisms, and Obstructions

Builds atop `PolarizedGroup`, `PolarizedGroupDeformation`, `UnitaryInnerRigidity`,
`UnitarySelmerBridge`, `Schlessinger`, `TangentSpace`, `Subfunctor`, `SelmerCondition`, and
`Obstruction`: (1) polarized local-global constrained subfunctors, Schlessinger `(H_0)`–`(H_4)`,
and `polarizedSelmerTangentEquiv`; (2) `proCorepFunctor`, Zariski cotangent duality
`proCorepTangentEquiv`, power-series splitting `mvPowerSeriesProCorepNatIso`, adic completeness of
`MvPowerSeries`, and pro-Yoneda `proCorepNatIsoAlgEquiv`; (3) global-to-local `S`-framing ring
isomorphisms `R_S^□ ≃ₐ[Λ] R_S[[x_1, …, x_m]]` for `m = 4|S| - 1` (`GL₂`), `m = |n|²|S| - 1`
(`GL_n`), and `m = 9|S|` (polarized `𝒢₃`); (4) tangent-obstruction bounds, `liftingObstruction`
compatibility, and the odd-prime `U(3)` GMA bridge; (5) rank-3 realizations and sharpness.

## References
* Clozel–Harris–Taylor (2008); Thorne (2012); Mazur (1989); Schlessinger (1968).
-/

public section

open CategoryTheory IsLocalRing TauCeti.Deformation DualNumber TrivSqZeroExt
open GaloisDeformation PaperLib.GaloisDeformation
open Matrix (GeneralLinearGroup)
open scoped Matrix PaperLib.GaloisDeformation

universe uG uH uΛ uk uR uV
namespace PaperLib.NumberTheory.GaloisDeformation.ThornePatching

/-! ### Section 1: Polarized Local-Global Subfunctors and Schlessinger `(H_0)–(H_4)` -/
section PolarizedRestrictionAndSelmer
variable {Λ : Type uΛ} [CommRing Λ] {k : Type uk} [Field k] [Algebra Λ k]
  {Γ : Type uG} [Group Γ] {n : Type} [DecidableEq n] [Fintype n]

/-- Restrict a polarized framed lifting along `ι : H →* Γ`. -/
@[expose] def restrictPolarizedFramedLift {H : Type uH} [Group H] {r₀ : Γ →* CHTGroup n k}
    {χ : Γ →* Λˣ} {A : ArtinLocalAlg Λ k} (ι : H →* Γ) (r : PolarizedFramedLift r₀ χ A) :
    PolarizedFramedLift (r₀.comp ι) (χ.comp ι) A :=
  ⟨r.hom.comp ι, fun h ↦ r.augmentation_map (ι h), fun h ↦ r.multiplier_map (ι h)⟩

/-- Restriction of polarized strict equivalence classes along `ι : H →* Γ`. -/
@[expose] def restrictPolarizedDeformation {H : Type uH} [Group H] {r₀ : Γ →* CHTGroup n k}
    {χ : Γ →* Λˣ} {A : ArtinLocalAlg Λ k} (ι : H →* Γ) :
    PolarizedDeformation r₀ χ A → PolarizedDeformation (r₀.comp ι) (χ.comp ι) A :=
  Quotient.map (restrictPolarizedFramedLift ι) fun _ _ ⟨u, hu⟩ ↦
    ⟨u, by rw [← hu]; exact PolarizedFramedLift.ext_mat fun _ ↦ rfl⟩

/-- Natural transformation restricting polarized deformations along `ι : H →* Γ`. -/
@[expose] def restrictPolarizedDeformationNatTrans {H : Type uG} [Group H]
    (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ) (ι : H →* Γ) :
    polarizedDeformationFunctor (Λ := Λ) r₀ χ ⟶
      polarizedDeformationFunctor (Λ := Λ) (r₀.comp ι) (χ.comp ι) where
  app _ := TypeCat.ofHom (restrictPolarizedDeformation ι)
  naturality _ _ _ := by
    ext x; obtain ⟨_, rfl⟩ := PolarizedDeformation.mk_surjective x
    exact congrArg PolarizedDeformation.mk (PolarizedFramedLift.ext_mat fun _ ↦ rfl)

/-- `k`-linear cohomology restriction `H¹(Γ, ad(r₀)) →ₗ[k] H¹(H, ad(r₀ ∘ ι))`. -/
noncomputable def restrictPolarizedAdjointH1 {H : Type uH} [Group H]
    (r₀ : Γ →* CHTGroup n k) (ι : H →* Γ) :
    NumberTheory.FirstCohomology Γ (PolarizedAdjointModule r₀) →ₗ[k]
      NumberTheory.FirstCohomology H (PolarizedAdjointModule (r₀.comp ι)) :=
  firstCohomologyMapLinear k ι
    { toFun := fun X ↦ ⟨X.toMatrix⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    fun _ _ ↦ rfl

/-- Tangent-space compatibility of `restrictPolarizedDeformationNatTrans` and
`restrictPolarizedAdjointH1` under `polarizedDeformationTangentEquiv`. -/
theorem tangentLinearMap_restrictPolarizedDeformation_comp {H : Type uG} [Group H]
    (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ) (ι : H →* Γ)
    [hχ : Fact ((Units.map (algebraMap Λ k).toMonoidHom).comp χ = CHTGroup.multiplier.comp r₀)] :
    let _ : Fact ((Units.map (algebraMap Λ k).toMonoidHom).comp (χ.comp ι) =
        CHTGroup.multiplier.comp (r₀.comp ι)) :=
      ⟨MonoidHom.ext fun h ↦ DFunLike.congr_fun hχ.out (ι h)⟩
    (tangentLinearMap (restrictPolarizedDeformationNatTrans (Λ := Λ) r₀ χ ι)).comp
        (polarizedDeformationTangentEquiv (Λ := Λ) r₀ χ).toLinearMap =
      (polarizedDeformationTangentEquiv (Λ := Λ) (r₀.comp ι) (χ.comp ι)).toLinearMap.comp
        (restrictPolarizedAdjointH1 r₀ ι) := by
  intro _; ext ξ
  obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective
    (R := k) (G := Γ) (M := PolarizedAdjointModule r₀) ξ
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, polarizedDeformationTangentEquiv_apply_mk,
    restrictPolarizedAdjointH1, firstCohomologyMapLinear_apply_mk,
    polarizedDeformationTangentEquiv_apply_mk]
  exact congrArg PolarizedDeformation.mk (PolarizedFramedLift.ext_mat fun _ ↦ rfl)

variable {V : Type uV} {Gv : V → Type uG} [∀ v, Group (Gv v)]
  (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ) (ι : ∀ v : V, Gv v →* Γ)
  (D : ∀ v : V, Subfunctor (polarizedDeformationFunctor (Λ := Λ) (r₀.comp (ι v)) (χ.comp (ι v))))

/-- Global locally constrained polarized deformation subfunctor `⋂_v (ι_v^*)⁻¹(𝒟_v)`. -/
@[expose] def globalPolarizedConstrainedSubfunctor :
    Subfunctor (polarizedDeformationFunctor (Λ := Λ) r₀ χ) :=
  ⨅ v : V, (D v).preimage (restrictPolarizedDeformationNatTrans (Λ := Λ) r₀ χ (ι v))

/-- `globalPolarizedConstrainedSubfunctor` is a deformation condition when each `D v` is. -/
instance instIsDeformationConditionGlobalPolarizedConstrained
    [hχ : Fact ((Units.map (algebraMap Λ k).toMonoidHom).comp χ = CHTGroup.multiplier.comp r₀)]
    [∀ v, IsDeformationCondition (D v)] :
    IsDeformationCondition (globalPolarizedConstrainedSubfunctor r₀ χ ι D) := by
  have _ : ∀ v : V, IsDeformationCondition
      ((D v).preimage (restrictPolarizedDeformationNatTrans (Λ := Λ) r₀ χ (ι v))) := fun v ↦
    let _ : Fact ((Units.map (algebraMap Λ k).toMonoidHom).comp (χ.comp (ι v)) =
        CHTGroup.multiplier.comp (r₀.comp (ι v))) :=
      ⟨MonoidHom.ext fun h ↦ DFunLike.congr_fun hχ.out (ι v h)⟩
    inferInstance
  change IsDeformationCondition (⨅ v : V, (D v).preimage _); infer_instance

/-- **Schlessinger `(H_4)` for Global Constrained Polarized Deformation Functors**. -/
theorem satisfiesH4_globalPolarizedConstrained_of_polarizedCentralizerTrivial
    (hr₀ : PolarizedCentralizerTrivial r₀)
    [Fact ((Units.map (algebraMap Λ k).toMonoidHom).comp χ = CHTGroup.multiplier.comp r₀)]
    [∀ v, IsDeformationCondition (D v)] :
    SatisfiesH4 (globalPolarizedConstrainedSubfunctor r₀ χ ι D).toFunctor := by
  let _ := satisfiesH4_polarizedDeformationFunctor_of_polarizedCentralizerTrivial (Λ := Λ) χ hr₀
  infer_instance

/-- `k`-linear Selmer structure `ℱ_𝒟` on local polarized adjoint cohomology cut out by `D`. -/
noncomputable def polarizedSelmerStructure
    [hχ : Fact ((Units.map (algebraMap Λ k).toMonoidHom).comp χ = CHTGroup.multiplier.comp r₀)]
    [∀ v, IsDeformationCondition (D v)] :
    NumberTheory.SelmerStructure k
      (fun v : V ↦ NumberTheory.FirstCohomology (Gv v) (PolarizedAdjointModule (r₀.comp (ι v)))) :=
  ⟨fun v ↦
    let _ : Fact ((Units.map (algebraMap Λ k).toMonoidHom).comp (χ.comp (ι v)) =
        CHTGroup.multiplier.comp (r₀.comp (ι v))) :=
      ⟨MonoidHom.ext fun h ↦ DFunLike.congr_fun hχ.out (ι v h)⟩
    (deformationTangentSubmodule (D v)).comap
      (polarizedDeformationTangentEquiv (Λ := Λ) (r₀.comp (ι v)) (χ.comp (ι v))).toLinearMap⟩

/-- **Polarized Mazur–Rubin Selmer Tangent Isomorphism**: `H¹_{ℱ_𝒟}(Γ, ad(r₀))` identifies
over `k` with `TangentSpace (globalPolarizedConstrainedSubfunctor r₀ χ ι D)`. -/
private noncomputable def polarizedSelmerTangentEquiv
    [hχ : Fact ((Units.map (algebraMap Λ k).toMonoidHom).comp χ = CHTGroup.multiplier.comp r₀)]
    [∀ v, IsDeformationCondition (D v)] :
    NumberTheory.selmerModule (fun v ↦ restrictPolarizedAdjointH1 r₀ (ι v))
        (polarizedSelmerStructure r₀ χ ι D) ≃ₗ[k]
      TangentSpace (globalPolarizedConstrainedSubfunctor r₀ χ ι D).toFunctor :=
  (((polarizedDeformationTangentEquiv (Λ := Λ) r₀ χ).submoduleMap _).trans
    (LinearEquiv.ofEq _ _ ((show (deformationTangentSubmodule
        (globalPolarizedConstrainedSubfunctor r₀ χ ι D)).comap
        (polarizedDeformationTangentEquiv (Λ := Λ) r₀ χ).toLinearMap =
        NumberTheory.selmerModule (fun v ↦ restrictPolarizedAdjointH1 r₀ (ι v))
          (polarizedSelmerStructure r₀ χ ι D) by
      ext ξ
      rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, mem_deformationTangentSubmodule_iff,
        NumberTheory.mem_selmerModule_iff]
      change _ ∈ (⨅ v : V, (D v).preimage _).obj _ ↔ _; rw [Subfunctor.iInf_obj, Set.mem_iInter]
      refine forall_congr' fun v ↦ ?_
      let _ : Fact ((Units.map (algebraMap Λ k).toMonoidHom).comp (χ.comp (ι v)) =
          CHTGroup.multiplier.comp (r₀.comp (ι v))) :=
        ⟨MonoidHom.ext fun h ↦ DFunLike.congr_fun hχ.out (ι v h)⟩
      exact Iff.of_eq (congrArg (· ∈ (D v).obj _) <| congrArg TangentSpace.val <|
        LinearMap.congr_fun
          (tangentLinearMap_restrictPolarizedDeformation_comp (Λ := Λ) r₀ χ (ι v)) ξ)) ▸
      Submodule.map_comap_eq_of_surjective
        (polarizedDeformationTangentEquiv (Λ := Λ) r₀ χ).surjective _))).trans
    (subfunctorTangentLinearEquiv (globalPolarizedConstrainedSubfunctor r₀ χ ι D)).symm

end PolarizedRestrictionAndSelmer

/-! ### Section 2: Pro-Representability, Zariski Cotangent Duality, and `MvPowerSeries` -/
section ProRepresentability
section BasicProCorep
variable {Λ : Type uΛ} [CommRing Λ] {k : Type uk} [Field k] [Algebra Λ k]

/-- Augmented `Λ`-algebra homomorphisms from `(R, πR)` into `A : ArtinLocalAlg Λ k`. -/
abbrev LocalAugHom {R : Type uR} [CommRing R] [Algebra Λ R]
    (πR : R →ₐ[Λ] k) (A : ArtinLocalAlg Λ k) : Type (max uR uk) :=
  { φ : R →ₐ[Λ] A.obj.left // A.augmentation.comp φ = πR }

/-- Covariant functor `h_R = Hom_aug(R, -)` pro-represented by `(R, πR : R →ₐ[Λ] k)`. -/
@[expose] def proCorepFunctor {R : Type uR} [CommRing R] [Algebra Λ R]
    (πR : R →ₐ[Λ] k) : ArtinLocalAlg Λ k ⥤ Type (max uR uk) where
  obj A := LocalAugHom πR A
  map f := TypeCat.ofHom fun φ ↦
    ⟨f.hom.left.hom.comp φ.1, by rw [← AlgHom.comp_assoc, ArtinLocalAlg.augmentation_comp, φ.2]⟩
  map_id _ := by ext _ _; rfl
  map_comp _ _ := by ext _ _; rfl

/-- Every `proCorepFunctor πR` satisfies Schlessinger's `(H_0)`. -/
instance instIsPredeformationFunctorProCorepFunctor {R : Type uR} [CommRing R] [Algebra Λ R]
    (πR : R →ₐ[Λ] k) : IsPredeformationFunctor (proCorepFunctor πR) where
  nonempty_residue := ⟨⟨πR, AlgHom.ext fun _ ↦ by
    change (ArtinLocalAlg.residue Λ k).augmentation _ = _; rw [ArtinLocalAlg.augmentation_residue]
    rfl⟩⟩
  subsingleton_residue := ⟨fun φ₁ φ₂ ↦ Subtype.ext <| AlgHom.ext fun r ↦ by
    let f₁ : R →ₐ[Λ] k := φ₁.1; let f₂ : R →ₐ[Λ] k := φ₂.1
    have h1 : (ArtinLocalAlg.residue Λ k).augmentation (f₁ r) = πR r := DFunLike.congr_fun φ₁.2 r
    have h2 : (ArtinLocalAlg.residue Λ k).augmentation (f₂ r) = πR r := DFunLike.congr_fun φ₂.2 r
    rw [ArtinLocalAlg.augmentation_residue] at h1 h2; exact h1.trans h2.symm⟩

/-- Every `proCorepFunctor πR` preserves surjective pullbacks (hence `(H_1)`, `(H_2)`, `(H_4)`). -/
instance instPreservesSurjectivePullbacksProCorepFunctor {R : Type uR} [CommRing R] [Algebra Λ R]
    (πR : R →ₐ[Λ] k) : PreservesSurjectivePullbacks (proCorepFunctor πR) where
  bijective_pullbackComparison {A' A'' A} f g hg := by
    refine ⟨fun φ₁ φ₂ h ↦ Subtype.ext <| AlgHom.ext fun r ↦ Subtype.ext <| Prod.ext ?_ ?_,
      fun ⟨⟨u, v⟩, huv⟩ ↦ ⟨⟨(u.1.prod v.1).codRestrict
        (AlgHom.pullback f.hom.left.hom g.hom.left.hom)
          fun r ↦ congrArg (fun w : LocalAugHom πR A ↦ w.1 r) huv,
        AlgHom.ext fun r ↦ (ArtinLocalAlg.augmentation_pullback_apply f g hg _).trans
          (DFunLike.congr_fun u.2 r)⟩,
      FiberProductSet.ext
        (Subtype.ext <| AlgHom.ext fun _ ↦ ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg _)
        (Subtype.ext <| AlgHom.ext fun _ ↦
          ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg _)⟩⟩
    · have h1 := congrArg (fun p : FiberProductSet (proCorepFunctor πR) f g ↦ p.1.1.1 r) h
      exact ((ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg (φ₁.1 r)).symm.trans h1).trans
        (ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg (φ₂.1 r))
    · have h2 := congrArg (fun p : FiberProductSet (proCorepFunctor πR) f g ↦ p.1.2.1 r) h
      exact ((ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg (φ₁.1 r)).symm.trans h2).trans
        (ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg (φ₂.1 r))

/-- Indexed maximal ideal functor `A ↦ (ι → maximalIdeal A.obj.left)`. -/
@[expose] def piMaximalIdealFunctor (ι : Type) : ArtinLocalAlg Λ k ⥤ Type uk where
  obj A := ι → IsLocalRing.maximalIdeal A.obj.left
  map f := TypeCat.ofHom fun a i ↦ (maximalIdealFunctor (Λ := Λ) (k := k)).map f (a i)
  map_id _ := by ext _ _; rfl
  map_comp _ _ := by ext _ _; rfl

/-- `piMaximalIdealFunctor ι` satisfies Schlessinger's `(H_0)`. -/
instance instIsPredeformationFunctorPiMaximalIdealFunctor (ι : Type) :
    IsPredeformationFunctor (piMaximalIdealFunctor (Λ := Λ) (k := k) ι) where
  nonempty_residue := ⟨fun _ ↦ 0⟩
  subsingleton_residue := ⟨fun _ _ ↦ funext fun _ ↦
    @Subsingleton.elim _ instIsPredeformationFunctorMaximalIdealFunctor.2 _ _⟩

/-- `piMaximalIdealFunctor ι` preserves all surjective pullbacks. -/
instance instPreservesSurjectivePullbacksPiMaximalIdealFunctor (ι : Type) :
    PreservesSurjectivePullbacks (piMaximalIdealFunctor (Λ := Λ) (k := k) ι) where
  bijective_pullbackComparison {A' A'' _} f g hg := by
    let e := Equiv.ofBijective _ (PreservesSurjectivePullbacks.bijective_pullbackComparison
      (F := maximalIdealFunctor (Λ := Λ) (k := k)) f g hg)
    exact ⟨fun _ _ h ↦ funext fun i ↦ e.injective (FiberProductSet.ext
        (congrFun (congrArg (fun p ↦ p.1.1) h) i) (congrFun (congrArg (fun p ↦ p.1.2) h) i)),
      fun ⟨⟨u', u''⟩, huv⟩ ↦ ⟨fun i ↦ e.symm ⟨(u' i, u'' i), congrFun huv i⟩,
        FiberProductSet.ext (funext fun i ↦ congrArg (fun p ↦ p.1.1) (e.apply_symm_apply _))
          (funext fun i ↦ congrArg (fun p ↦ p.1.2) (e.apply_symm_apply _))⟩⟩

/-- Canonical `k`-linear equivalence `TangentSpace (piMaximalIdealFunctor ι) ≃ₗ[k] (ι → k)`. -/
noncomputable def piMaximalIdealTangentEquiv (ι : Type) :
    TangentSpace (piMaximalIdealFunctor (Λ := Λ) (k := k) ι) ≃ₗ[k] (ι → k) :=
  let eM := maximalIdealTangentLinearEquiv (Λ := Λ) (k := k)
  let proj (i : ι) : piMaximalIdealFunctor (Λ := Λ) (k := k) ι ⟶
      maximalIdealFunctor (Λ := Λ) (k := k) := { app := fun _ ↦ TypeCat.ofHom fun a ↦ a i }
  { LinearMap.pi fun i ↦ eM.toLinearMap.comp (tangentLinearMap (proj i)) with
    invFun := fun b ↦ ⟨fun i ↦ (eM.symm (b i)).val⟩
    left_inv := fun v ↦ TangentSpace.ext <| funext fun i ↦
      congrArg TangentSpace.val (eM.symm_apply_apply ⟨v.val i⟩)
    right_inv := fun b ↦ funext fun i ↦ eM.apply_symm_apply (b i) }

/-- Canonical product functor `A ↦ F.obj A × G.obj A` on `ArtinLocalAlg Λ k`. -/
@[expose] def deformProdFunctor (F G : ArtinLocalAlg Λ k ⥤ Type uR) :
    ArtinLocalAlg Λ k ⥤ Type uR where
  obj A := F.obj A × G.obj A
  map f := TypeCat.ofHom fun p ↦ (F.map f p.1, G.map f p.2)
  map_id _ := by ext ⟨_, _⟩ <;> simp
  map_comp _ _ := by ext ⟨_, _⟩ <;> simp

/-- `deformProdFunctor F G` satisfies `(H_0)` when `F` and `G` do. -/
instance instIsPredeformationFunctorDeformProdFunctor (F G : ArtinLocalAlg Λ k ⥤ Type uR)
    [IsPredeformationFunctor F] [IsPredeformationFunctor G] :
    IsPredeformationFunctor (deformProdFunctor F G) :=
  ⟨⟨(residuePoint F, residuePoint G)⟩,
    ⟨fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩⟩

/-- `deformProdFunctor F G` satisfies `(H_2)` when `F` and `G` do. -/
instance instSatisfiesH2DeformProdFunctor (F G : ArtinLocalAlg Λ k ⥤ Type uR)
    [SatisfiesH2 F] [SatisfiesH2 G] : SatisfiesH2 (deformProdFunctor F G) where
  bijective_dualNumbers A' := by
    let eF := Equiv.ofBijective _ (SatisfiesH2.bijective_dualNumbers (F := F) A')
    let eG := Equiv.ofBijective _ (SatisfiesH2.bijective_dualNumbers (F := G) A')
    exact ⟨fun _ _ h ↦ Prod.ext
      (eF.injective (FiberProductSet.ext (congrArg (fun p ↦ p.1.1.1) h)
        (congrArg (fun p ↦ p.1.2.1) h)))
      (eG.injective (FiberProductSet.ext (congrArg (fun p ↦ p.1.1.2) h)
        (congrArg (fun p ↦ p.1.2.2) h))),
      fun ⟨⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩, huv⟩ ↦
        ⟨(eF.symm ⟨(u₁, u₂), congrArg Prod.fst huv⟩, eG.symm ⟨(v₁, v₂), congrArg Prod.snd huv⟩),
        FiberProductSet.ext (Prod.ext (congrArg (fun p ↦ p.1.1) (eF.apply_symm_apply _))
          (congrArg (fun p ↦ p.1.1) (eG.apply_symm_apply _)))
          (Prod.ext (congrArg (fun p ↦ p.1.2) (eF.apply_symm_apply _))
            (congrArg (fun p ↦ p.1.2) (eG.apply_symm_apply _)))⟩⟩

/-- Canonical `k`-linear splitting of tangent spaces for `deformProdFunctor F G`. -/
noncomputable def deformProdTangentEquiv (F G : ArtinLocalAlg Λ k ⥤ Type uR)
    [IsPredeformationFunctor F] [IsPredeformationFunctor G] [SatisfiesH2 F] [SatisfiesH2 G] :
    TangentSpace (deformProdFunctor F G) ≃ₗ[k] TangentSpace F × TangentSpace G :=
  { (tangentLinearMap ({ app := fun _ ↦ TypeCat.ofHom Prod.fst } : deformProdFunctor F G ⟶ F)).prod
      (tangentLinearMap ({ app := fun _ ↦ TypeCat.ofHom Prod.snd } : deformProdFunctor F G ⟶ G))
    with invFun := fun p ↦ ⟨(p.1.val, p.2.val)⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

end BasicProCorep
section ZariskiCotangentDuality
variable {k : Type uk} [Field k]

/-- **Zariski Tangent-Cotangent Duality for Local Augmented `k`-Algebras**:
`TangentSpace (proCorepFunctor πR) ≃ₗ[k] (maximalIdeal R).ReducedTangent k`. -/
noncomputable def proCorepTangentEquiv {R : Type uR} [CommRing R] [Algebra k R]
    [IsLocalRing R] (πR : R →ₐ[k] k) :
    TangentSpace (proCorepFunctor πR) ≃ₗ[k] (IsLocalRing.maximalIdeal R).ReducedTangent k :=
  have hker : RingHom.ker πR.toRingHom = IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective πR.toRingHom
      fun c ↦ ⟨algebraMap k R c, πR.commutes c⟩)
  let m := IsLocalRing.maximalIdeal R
  let proj (r : R) : m := ⟨r - algebraMap k R (πR r), by
    change _ ∈ IsLocalRing.maximalIdeal R
    rw [← hker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, πR.commutes,
      Algebra.algebraMap_self, RingHom.id_apply, sub_self]⟩
  { toFun := fun v ↦
      let ψ : R →ₐ[k] k[ε] := v.val.1
      Ideal.Cotangent.lift
        { toFun := fun x ↦ (ψ x.1).snd
          map_add' := fun x y ↦ by change (ψ (x.1 + y.1)).snd = _; rw [map_add]; rfl
          map_smul' := fun c x ↦ by change (ψ (c • x.1)).snd = _; rw [map_smul]; rfl }
        fun x y ↦ by
          have hfst (z : m) : (ψ z.1).fst = 0 :=
            (ArtinLocalAlg.dualNumbers_augmentation_apply (Λ := k) (ψ z.1)).symm.trans
              ((DFunLike.congr_fun v.val.2 z.1).trans (RingHom.mem_ker.mp (hker.symm ▸ z.2)))
          change (ψ (x.1 * y.1)).snd = 0
          rw [map_mul, DualNumber.snd_mul, hfst x, hfst y, zero_mul, mul_zero, add_zero]
    invFun := fun ℓ ↦
      let δ (r : R) : k := ℓ (m.toCotangent (proj r))
      have hδ_alg (c : k) : δ (algebraMap k R c) = 0 := by
        have h0 : proj (algebraMap k R c) = 0 := Subtype.ext <| by
          change algebraMap k R c - algebraMap k R (πR (algebraMap k R c)) = 0
          rw [πR.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
        change ℓ (m.toCotangent _) = 0; rw [h0, map_zero, map_zero]
      have hδ_add (r s : R) : δ (r + s) = δ r + δ s := by
        dsimp only [δ]; rw [← map_add, ← map_add]; congr 2; apply Subtype.ext
        rw [Submodule.coe_add]; dsimp only [proj]; rw [map_add, map_add]; ring
      have hδ_mul (r s : R) : δ (r * s) = πR r * δ s + πR s * δ r := by
        have hcot : m.toCotangent (proj (r * s)) =
            πR r • m.toCotangent (proj s) + πR s • m.toCotangent (proj r) := by
          rw [← LinearMap.map_smul_of_tower, ← LinearMap.map_smul_of_tower, ← map_add,
            m.toCotangent_eq]
          change (proj (r * s)).1 - (πR r • (proj s).1 + πR s • (proj r).1) ∈ m ^ 2
          rw [show (proj (r * s)).1 - (πR r • (proj s).1 + πR s • (proj r).1) =
              (proj r).1 * (proj s).1 by
                dsimp only [proj]; rw [map_mul, Algebra.smul_def, Algebra.smul_def, map_mul]; ring,
            pow_two]
          exact Ideal.mul_mem_mul (proj r).2 (proj s).2
        change ℓ (m.toCotangent _) = πR r * ℓ _ + πR s * ℓ _
        rw [hcot, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      let φ : R →ₐ[k] k[ε] :=
        { toFun := fun r ↦ inl (πR r) + inr (δ r)
          map_one' := by rw [map_one, show δ 1 = 0 by simpa only [map_one] using hδ_alg 1]; simp
          map_mul' := fun r s ↦ by
            rw [map_mul, hδ_mul]; apply TrivSqZeroExt.ext <;> simp [mul_comm (πR s)]
          map_zero' := by rw [map_zero, show δ 0 = 0 by simpa only [map_zero] using hδ_alg 0]; simp
          map_add' := fun _ _ ↦ by rw [map_add, hδ_add, inl_add, inr_add, add_add_add_comm]
          commutes' := fun c ↦ by rw [πR.commutes, hδ_alg c, inr_zero, add_zero]; rfl }
      ⟨⟨φ, AlgHom.ext fun r ↦
        (ArtinLocalAlg.dualNumbers_augmentation_apply (Λ := k) (φ r)).trans (add_zero _)⟩⟩
    map_add' := fun v₁ v₂ ↦ by
      ext z; obtain ⟨x, rfl⟩ := m.toCotangent_surjective z
      let w : (proCorepFunctor πR).obj (ArtinLocalAlg.dualNumbersPullback k k) :=
        ⟨(v₁.val.1.prod v₂.val.1).codRestrict _ fun r ↦
          (ArtinLocalAlg.toResidue_hom_left_hom_apply _).trans
            ((DFunLike.congr_fun v₁.val.2 r).trans ((DFunLike.congr_fun v₂.val.2 r).symm.trans
              (ArtinLocalAlg.toResidue_hom_left_hom_apply _).symm)),
          AlgHom.ext fun r ↦ (ArtinLocalAlg.augmentation_pullback_apply _ _ _ _).trans
            (DFunLike.congr_fun v₁.val.2 r)⟩
      have hpair : (dualNumbersPairEquiv (proCorepFunctor πR)
          (ArtinLocalAlg.dualNumbers k k)).symm (v₁.val, v₂.val) = w :=
        (dualNumbersPairEquiv (proCorepFunctor πR) (ArtinLocalAlg.dualNumbers k k)).injective <| by
          rw [Equiv.apply_symm_apply, dualNumbersPairEquiv_apply]
          exact Prod.ext
            (Subtype.ext <| AlgHom.ext fun r ↦
              (ArtinLocalAlg.pullbackFst_hom_left_hom_apply _ _ _ (w.1 r)).symm)
            (Subtype.ext <| AlgHom.ext fun r ↦
              (ArtinLocalAlg.pullbackSnd_hom_left_hom_apply _ _ _ (w.1 r)).symm)
      change ((v₁ + v₂).val.1 x.1 : k[ε]).snd = _; rw [TangentSpace.toDualNumbers_add, hpair]
      change ((ArtinLocalAlg.addDualNumbers k k).hom.left.hom (w.1 x.1) : k[ε]).snd = _
      rw [ArtinLocalAlg.addDualNumbers_hom_left_hom_apply, snd_add, snd_inl, snd_inr, zero_add]; rfl
    map_smul' := fun c v ↦ by
      ext z; obtain ⟨x, rfl⟩ := m.toCotangent_surjective z
      change (((ArtinLocalAlg.scaleDualNumbers k c).hom.left.hom (v.val.1 x.1) : k[ε]).snd) = _
      rw [ArtinLocalAlg.scaleDualNumbers_apply_inl_add_inr, snd_add, snd_inl, snd_inr, zero_add]
      rfl
    left_inv := fun v ↦ TangentSpace.ext <| Subtype.ext <| AlgHom.ext fun r ↦ by
      let φ : R →ₐ[k] k[ε] := v.val.1
      have hfst : πR r = (φ r).fst := (DFunLike.congr_fun v.val.2 r).symm.trans
        (ArtinLocalAlg.dualNumbers_augmentation_apply (Λ := k) (φ r))
      have hsnd : (φ (r - algebraMap k R (πR r))).snd = (φ r).snd := by
        rw [map_sub, φ.commutes, snd_sub, algebraMap_eq_inl, snd_inl, sub_zero]
      change (inl (πR r) + inr (φ (r - algebraMap k R (πR r))).snd : k[ε]) = φ r
      rw [hsnd, hfst]; exact inl_fst_add_inr_snd_eq (φ r)
    right_inv := fun ℓ ↦ by
      ext z; obtain ⟨x, rfl⟩ := m.toCotangent_surjective z
      have hx0 : πR x.1 = 0 := RingHom.mem_ker.mp (hker.symm ▸ x.2)
      have hpx : proj x.1 = x := Subtype.ext <| by
        change x.1 - algebraMap k R (πR x.1) = x.1; rw [hx0, map_zero, sub_zero]
      change (inl (πR x.1) + inr (ℓ (m.toCotangent (proj x.1))) : k[ε]).snd = ℓ (m.toCotangent x)
      rw [snd_add, snd_inl, snd_inr, zero_add, hpx] }

/-- Dimension equality `dim_k t_{h_R} = dim_k (𝔪_R / 𝔪_R²)` for any local `k`-algebra. -/
theorem finrank_tangentSpace_proCorepFunctor {R : Type uR} [CommRing R] [Algebra k R]
    [IsLocalRing R] (πR : R →ₐ[k] k) [Module.Finite k (IsLocalRing.maximalIdeal R).Cotangent] :
    Module.finrank k (TangentSpace (proCorepFunctor πR)) =
      Module.finrank k (IsLocalRing.maximalIdeal R).Cotangent :=
  (proCorepTangentEquiv πR).finrank_eq.trans
    (Ideal.finrank_reducedTangent (IsLocalRing.maximalIdeal R))

/-- **Global Polarized Cotangent-Selmer Dimension Identity**. -/
theorem finrank_cotangent_eq_finrank_polarizedSelmerModule
    {Γ : Type uG} [Group Γ] {n : Type} [DecidableEq n] [Fintype n]
    {R : Type (max uG uk)} [CommRing R] [Algebra k R] [IsLocalRing R] (πR : R →ₐ[k] k)
    [Module.Finite k (IsLocalRing.maximalIdeal R).Cotangent] {r₀ : Γ →* CHTGroup n k} (χ : Γ →* kˣ)
    [Fact ((Units.map (algebraMap k k).toMonoidHom).comp χ = CHTGroup.multiplier.comp r₀)]
    {V : Type uV} {Gv : V → Type uG} [∀ v, Group (Gv v)] (ι : ∀ v : V, Gv v →* Γ)
    (D : ∀ v : V, Subfunctor (polarizedDeformationFunctor (Λ := k) (r₀.comp (ι v)) (χ.comp (ι v))))
    [∀ v, IsDeformationCondition (D v)]
    (e : proCorepFunctor πR ≅ (globalPolarizedConstrainedSubfunctor r₀ χ ι D).toFunctor) :
    Module.finrank k (IsLocalRing.maximalIdeal R).Cotangent =
      Module.finrank k (NumberTheory.selmerModule (fun v ↦ restrictPolarizedAdjointH1 r₀ (ι v))
        (polarizedSelmerStructure r₀ χ ι D)) :=
  (finrank_tangentSpace_proCorepFunctor πR).symm.trans
    ((tangentLinearEquiv e).trans (polarizedSelmerTangentEquiv r₀ χ ι D).symm).finrank_eq

end ZariskiCotangentDuality
section MvPowerSeriesProCorep
variable {Λ : Type uΛ} [CommRing Λ] {k : Type uk} [Field k] [Algebra Λ k]

/-- Canonical augmentation `MvPowerSeries ι R →ₐ[Λ] k` via `constantCoeff`. -/
@[expose] def mvPowerSeriesAug {R : Type uR} [CommRing R] [Algebra Λ R]
    (πR : R →ₐ[Λ] k) (ι : Type) : MvPowerSeries ι R →ₐ[Λ] k :=
  { toFun := fun f ↦ πR (MvPowerSeries.constantCoeff f), map_one' := by rw [map_one, map_one],
    map_mul' := fun _ _ ↦ by rw [map_mul, map_mul], map_zero' := by rw [map_zero, map_zero],
    map_add' := fun _ _ ↦ by rw [map_add, map_add],
    commutes' := fun c ↦ by
      rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.constantCoeff_C, πR.commutes] }

/-- Nilpotence of the maximal ideal of an Artinian local algebra, with positive exponent. -/
theorem exists_pos_maximalIdeal_pow_eq_bot (A : ArtinLocalAlg Λ k) :
    ∃ N : ℕ, 0 < N ∧ (IsLocalRing.maximalIdeal A.obj.left) ^ N = ⊥ := by
  obtain ⟨N, hN⟩ : IsNilpotent (IsLocalRing.maximalIdeal A.obj.left) := by
    rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]; exact IsArtinianRing.isNilpotent_jacobson _
  exact ⟨N + 1, Nat.succ_pos N,
    eq_bot_iff.mpr ((Ideal.pow_le_pow_right (Nat.le_succ N)).trans hN.le)⟩

/-- **Finite-Variable Power-Series Truncation Characterization**: `g ∈ (X)^N` iff all
coefficients of total degree `< N` vanish. -/
theorem mvPowerSeries_mem_idealX_pow_iff {R : Type uR} [CommRing R]
    {ι : Type} [Finite ι] (N : ℕ) (g : MvPowerSeries ι R) :
    g ∈ (Ideal.span (Set.range (MvPowerSeries.X (σ := ι) (R := R)))) ^ N ↔
      ∀ d : ι →₀ ℕ, d.degree < N → MvPowerSeries.coeff d g = 0 := by
  let e := MvPowerSeries.toAdicCompletionAlgEquiv ι R
  have hI : Ideal.map e.toRingHom (Ideal.span (Set.range (MvPowerSeries.X (σ := ι) (R := R)))) =
      (MvPolynomial.idealOfVars ι R).map (algebraMap ..) := by
    simp_rw [Ideal.map_span, ← Set.range_comp]; congr 2; ext1
    simp [e, AdicCompletion.algebraMap_apply, ← MvPolynomial.coe_X,
      MvPowerSeries.toAdicCompletion_coe]
  have he : g ∈ (Ideal.span (Set.range (MvPowerSeries.X (σ := ι) (R := R)))) ^ N ↔
      e g ∈ ((MvPolynomial.idealOfVars ι R) ^ N).map (algebraMap ..) := by
    rw [Ideal.map_pow, ← hI, ← Ideal.map_pow,
      Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    exact ⟨fun hg ↦ ⟨g, hg, rfl⟩, fun ⟨_, hy, hye⟩ ↦ e.injective hye ▸ hy⟩
  rw [he, show e g ∈ ((MvPolynomial.idealOfVars ι R) ^ N).map (algebraMap ..) ↔
      e g ∈ (AdicCompletion.eval (MvPolynomial.idealOfVars ι R) (MvPolynomial ι R) N).ker by
        simp [← AdicCompletion.pow_smul_top_eq_ker_eval (MvPolynomial.fg_idealOfVars ι R)],
    LinearMap.mem_ker]
  change Submodule.Quotient.mk (p := (MvPolynomial.idealOfVars ι R) ^ N • ⊤)
    (MvPowerSeries.truncTotal (σ := ι) (R := R) N g) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top,
    MvPolynomial.mem_pow_idealOfVars_iff']
  exact forall_congr' fun d ↦ imp_congr_right fun hd ↦ by rw [MvPowerSeries.coeff_truncTotal _ hd]

/-- **Power-Series Pro-Representability Splitting**:
`proCorepFunctor (mvPowerSeriesAug πR ι) ≅`
`deformProdFunctor (proCorepFunctor πR) (piMaximalIdealFunctor ι)`. -/
noncomputable def mvPowerSeriesProCorepNatIso {R : Type uk} [CommRing R] [Algebra Λ R]
    (πR : R →ₐ[Λ] k) (ι : Type) [Finite ι] :
    proCorepFunctor (mvPowerSeriesAug πR ι) ≅
      deformProdFunctor (proCorepFunctor πR) (piMaximalIdealFunctor (Λ := Λ) (k := k) ι) :=
  NatIso.ofComponents (fun A ↦
    let N := (exists_pos_maximalIdeal_pow_eq_bot A).choose
    have hN_pos := (exists_pos_maximalIdeal_pow_eq_bot A).choose_spec.1
    have hN := (exists_pos_maximalIdeal_pow_eq_bot A).choose_spec.2
    Equiv.toIso
      { toFun := fun ψ ↦
          (⟨ψ.1.comp (IsScalarTower.toAlgHom Λ R (MvPowerSeries ι R)), AlgHom.ext fun r ↦
            (DFunLike.congr_fun ψ.2 (MvPowerSeries.C r)).trans
              (congrArg πR (MvPowerSeries.constantCoeff_C r))⟩,
           fun i ↦ ⟨ψ.1 (MvPowerSeries.X i), A.augmentation_eq_zero_iff.mp <|
            (DFunLike.congr_fun ψ.2 (MvPowerSeries.X i)).trans
              ((congrArg πR (MvPowerSeries.constantCoeff_X i)).trans (map_zero πR))⟩)
        invFun := fun ⟨φ, a⟩ ↦
          let evalP := MvPolynomial.eval₂Hom φ.1.toRingHom (fun i ↦ (a i : A.obj.left))
          have hzero : ∀ p ∈ (MvPolynomial.idealOfVars ι R) ^ N, evalP p = 0 := fun _ hp ↦
            Ideal.mem_bot.mp <| hN ▸ Ideal.pow_right_mono
              (by rw [MvPolynomial.idealOfVars, Ideal.map_span, Ideal.span_le]
                  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; simp) N
              (Ideal.map_pow evalP _ _ ▸ Ideal.mem_map_of_mem _ hp)
          ⟨{ toRingHom := (Ideal.Quotient.lift ((MvPolynomial.idealOfVars ι R) ^ N) evalP
                hzero).comp (MvPowerSeries.truncTotalAlgHom ι R N).toRingHom
             commutes' := fun c ↦ by
              change Ideal.Quotient.lift _ evalP hzero (MvPowerSeries.truncTotalAlgHom ι R N
                (algebraMap Λ (MvPowerSeries ι R) c)) = _
              rw [IsScalarTower.algebraMap_apply Λ R (MvPowerSeries ι R),
                IsScalarTower.algebraMap_apply R (MvPolynomial ι R) (MvPowerSeries ι R),
                (MvPowerSeries.truncTotalAlgHom ι R N).commutes, MvPolynomial.algebraMap_eq]
              exact (MvPolynomial.eval₂_C φ.1.toRingHom _ _).trans (φ.1.commutes c) },
           AlgHom.ext fun f ↦ by
            let fA := A.augmentation.toRingHom
            change fA (MvPolynomial.eval₂ φ.1.toRingHom _
              (MvPowerSeries.truncTotal (σ := ι) (R := R) N f)) = _
            rw [MvPolynomial.hom_eval₂]
            have hsub (p : MvPolynomial ι R) : MvPolynomial.eval₂ (fA.comp φ.1.toRingHom)
                (fun i ↦ fA (a i : A.obj.left)) p = πR p.constantCoeff := by
              induction p using MvPolynomial.induction_on with
              | C r =>
                rw [MvPolynomial.eval₂_C, MvPolynomial.constantCoeff_C]
                exact DFunLike.congr_fun φ.2 r
              | add _ _ hp hq => rw [MvPolynomial.eval₂_add, map_add, map_add, hp, hq]
              | mul_X _ i _ =>
                rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul,
                  MvPolynomial.constantCoeff_X, mul_zero, map_zero,
                  show fA (a i : A.obj.left) = A.augmentation (a i : A.obj.left) from rfl,
                  A.augmentation_eq_zero_iff.mpr (a i).2, mul_zero]
            rw [hsub, MvPowerSeries.constantCoeff_truncTotal_eq_ite, ite_eq_left hN_pos]; rfl⟩
        left_inv := fun ψ ↦ Subtype.ext <| AlgHom.ext fun f ↦ by
          let tf : MvPowerSeries ι R := (MvPowerSeries.truncTotal (σ := ι) (R := R) N f)
          have hmap : Ideal.map ψ.1.toRingHom
              (Ideal.span (Set.range (MvPowerSeries.X (σ := ι) (R := R)))) ≤
              IsLocalRing.maximalIdeal A.obj.left := by
            rw [Ideal.map_span, Ideal.span_le]; rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
            exact A.augmentation_eq_zero_iff.mp <| (DFunLike.congr_fun ψ.2
              (MvPowerSeries.X i)).trans
              ((congrArg πR (MvPowerSeries.constantCoeff_X i)).trans (map_zero πR))
          have hrem0 : ψ.1 (f - tf) = 0 := Ideal.mem_bot.mp <| hN ▸ Ideal.pow_right_mono hmap N <|
            Ideal.map_pow ψ.1.toRingHom _ _ ▸ Ideal.mem_map_of_mem ψ.1.toRingHom <|
              (mvPowerSeries_mem_idealX_pow_iff N (f - tf)).mpr fun d hd ↦ by
                rw [map_sub, show MvPowerSeries.coeff d tf =
                  (MvPowerSeries.truncTotal (σ := ι) (R := R) N f).coeff d from
                    MvPolynomial.coeff_coe _ _, MvPowerSeries.coeff_truncTotal _ hd, sub_self]
          symm; rw [sub_eq_zero.mp (by rwa [← map_sub] : ψ.1 f - ψ.1 tf = 0)]
          let φR := (ψ.1.comp (IsScalarTower.toAlgHom Λ R (MvPowerSeries ι R))).toRingHom
          change ψ.1 tf = MvPolynomial.eval₂ φR (fun i ↦ ψ.1 (MvPowerSeries.X i))
            (MvPowerSeries.truncTotal (σ := ι) (R := R) N f)
          dsimp only [tf]
          induction MvPowerSeries.truncTotal (σ := ι) (R := R) N f using
              MvPolynomial.induction_on with
          | C _ => rw [MvPolynomial.coe_C, MvPolynomial.eval₂_C]; rfl
          | add _ _ hp hq => rw [MvPolynomial.coe_add, map_add, MvPolynomial.eval₂_add, hp, hq]
          | mul_X _ _ hp => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul,
              MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp]
        right_inv := fun ⟨φ, a⟩ ↦ Prod.ext
          (Subtype.ext <| AlgHom.ext fun r ↦ by
            simp only [AlgHom.comp_apply, AlgHom.coe_mk, RingHom.comp_apply,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IsScalarTower.coe_toAlgHom']
            rw [IsScalarTower.algebraMap_apply R (MvPolynomial ι R) (MvPowerSeries ι R),
              (MvPowerSeries.truncTotalAlgHom ι R N).commutes, MvPolynomial.algebraMap_eq]
            exact MvPolynomial.eval₂_C φ.1.toRingHom _ r)
          (funext fun i ↦ Subtype.ext <| by
            simp only [AlgHom.coe_mk, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
            have hX : (MvPowerSeries.X i : MvPowerSeries ι R) =
                algebraMap (MvPolynomial ι R) (MvPowerSeries ι R) (MvPolynomial.X i) :=
              (MvPolynomial.coe_X i).symm
            rw [hX, (MvPowerSeries.truncTotalAlgHom ι R N).commutes]
            exact MvPolynomial.eval₂_X φ.1.toRingHom _ i) })
    fun f ↦ by ext ψ; exact Prod.ext (Subtype.ext <| AlgHom.ext fun _ ↦ rfl) (funext fun _ ↦ rfl)

/-- **Zariski Tangent-Space Splitting of Formal Power Series Rings**. -/
noncomputable def mvPowerSeriesTangentEquiv {R : Type uk} [CommRing R] [Algebra Λ R]
    (πR : R →ₐ[Λ] k) (ι : Type) [Finite ι] :
    TangentSpace (proCorepFunctor (mvPowerSeriesAug πR ι)) ≃ₗ[k]
      TangentSpace (proCorepFunctor πR) × (ι → k) :=
  ((tangentLinearEquiv (mvPowerSeriesProCorepNatIso πR ι)).trans
    (deformProdTangentEquiv (proCorepFunctor πR)
      (piMaximalIdealFunctor (Λ := Λ) (k := k) ι))).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl k _) (piMaximalIdealTangentEquiv (Λ := Λ) (k := k) ι))

/-- **Cotangent Dimension Formula**:
`dim_k (𝔪_{R[[ι]]} / 𝔪_{R[[ι]]}²) = dim_k (𝔪_R / 𝔪_R²) + |ι|`. -/
theorem finrank_cotangent_mvPowerSeries {R : Type uk} [CommRing R] [Algebra k R]
    [IsLocalRing R] (πR : R →ₐ[k] k) (ι : Type) [Fintype ι]
    [Module.Finite k (IsLocalRing.maximalIdeal R).Cotangent]
    [Module.Finite k (IsLocalRing.maximalIdeal (MvPowerSeries ι R)).Cotangent] :
    Module.finrank k (IsLocalRing.maximalIdeal (MvPowerSeries ι R)).Cotangent =
      Module.finrank k (IsLocalRing.maximalIdeal R).Cotangent + Fintype.card ι := by
  let _ : Module.Finite k (TangentSpace (proCorepFunctor πR)) :=
    Module.Finite.equiv (proCorepTangentEquiv πR).symm
  have h3 := (mvPowerSeriesTangentEquiv πR ι).finrank_eq
  rw [Module.finrank_prod, Module.finrank_pi] at h3
  rw [← finrank_tangentSpace_proCorepFunctor (mvPowerSeriesAug πR ι), h3,
    finrank_tangentSpace_proCorepFunctor πR]

/-- Maximal ideal characterization for `MvPowerSeries ι R` over a local ring `R`. -/
theorem maximalIdeal_mvPowerSeries_eq_sup {R : Type uR} [CommRing R] [IsLocalRing R]
    (ι : Type) [Finite ι] :
    IsLocalRing.maximalIdeal (MvPowerSeries ι R) =
      Ideal.map (MvPowerSeries.C (σ := ι) (R := R)) (IsLocalRing.maximalIdeal R) ⊔
        Ideal.span (Set.range (MvPowerSeries.X (σ := ι) (R := R))) := by
  have hiff (f : MvPowerSeries ι R) : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries ι R) ↔
      MvPowerSeries.constantCoeff f ∈ IsLocalRing.maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
  refine le_antisymm (fun f hf ↦ ?_) (sup_le
    (Ideal.map_le_iff_le_comap.mpr fun _ hr ↦ (hiff _).mpr (by rwa [MvPowerSeries.constantCoeff_C]))
    (Ideal.span_le.mpr fun _ ⟨_, hi⟩ ↦ hi ▸ (hiff _).mpr
      (by rw [MvPowerSeries.constantCoeff_X]; exact zero_mem _)))
  have hrem : f - MvPowerSeries.C (MvPowerSeries.constantCoeff f) ∈
      Ideal.span (Set.range (MvPowerSeries.X (σ := ι) (R := R))) := by
    rw [← pow_one (Ideal.span _), mvPowerSeries_mem_idealX_pow_iff]; intro d hd
    have hd0 : d = 0 := Finsupp.ext fun i ↦ by
      simp only [Finsupp.coe_zero, Pi.zero_apply]; by_contra hi
      have hle := Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hi)
      rw [← Finsupp.degree_apply] at hle; omega
    subst hd0; rw [map_sub, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.coeff_zero_C, sub_self]
  rw [← add_sub_cancel (MvPowerSeries.C (σ := ι) (MvPowerSeries.constantCoeff f)) f]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ((hiff f).mp hf)))
    (Ideal.mem_sup_right hrem)

/-- **Adic Completeness of Formal Power Series Over a Complete Noetherian Local Ring**. -/
instance instIsAdicCompleteMaximalIdealMvPowerSeries {R : Type uR} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (ι : Type) [Finite ι] :
    IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries ι R)) (MvPowerSeries ι R) := by
  let mR := IsLocalRing.maximalIdeal R; let mP := IsLocalRing.maximalIdeal (MvPowerSeries ι R)
  have hmem_coeff (m : ℕ) (f : MvPowerSeries ι R) (hf : f ∈ mP ^ (2 * m)) (d : ι →₀ ℕ)
      (hd : d.degree < m) : MvPowerSeries.coeff d f ∈ mR ^ m := by
    change f ∈ (IsLocalRing.maximalIdeal (MvPowerSeries ι R)) ^ (2 * m) at hf
    rw [maximalIdeal_mvPowerSeries_eq_sup ι, two_mul] at hf
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (Ideal.sup_pow_add_le_pow_sup_pow hf)
    rw [← Ideal.map_pow] at ha
    rw [map_add, (mvPowerSeries_mem_idealX_pow_iff m b).mp hb d hd, add_zero]
    exact MvPowerSeries.coeff_mem_of_mem_map_C ha d
  have hcoeff_mem (m : ℕ) (f : MvPowerSeries ι R)
      (hf : ∀ d : ι →₀ ℕ, d.degree < m → MvPowerSeries.coeff d f ∈ mR ^ m) : f ∈ mP ^ m := by
    classical
    let t : MvPowerSeries ι R :=
      MvPolynomial.coeToMvPowerSeries.ringHom (MvPowerSeries.truncTotal (σ := ι) (R := R) m f)
    have ht : t ∈ Ideal.map (MvPowerSeries.C (σ := ι) (R := R)) (mR ^ m) :=
      MvPowerSeries.mem_map_C_of_forall_coeff_mem (IsNoetherian.noetherian _) fun d ↦ by
        rw [show MvPowerSeries.coeff d t = (MvPowerSeries.truncTotal (σ := ι) (R := R) m f).coeff d
          from MvPolynomial.coeff_coe _ _, MvPowerSeries.coeff_truncTotal_eq_ite]
        split_ifs with hd
        · exact hf d hd
        · exact zero_mem _
    have hrem : f - t ∈ (Ideal.span (Set.range (MvPowerSeries.X (σ := ι) (R := R)))) ^ m :=
      (mvPowerSeries_mem_idealX_pow_iff m (f - t)).mpr fun d hd ↦ by
        rw [map_sub, show MvPowerSeries.coeff d t =
          (MvPowerSeries.truncTotal (σ := ι) (R := R) m f).coeff d from MvPolynomial.coeff_coe _ _,
          MvPowerSeries.coeff_truncTotal _ hd, sub_self]
    rw [← add_sub_cancel t f]; change _ ∈ (IsLocalRing.maximalIdeal (MvPowerSeries ι R)) ^ m
    rw [maximalIdeal_mvPowerSeries_eq_sup ι]
    exact Ideal.add_mem _ (Ideal.pow_right_mono le_sup_left m
      (Ideal.map_pow (MvPowerSeries.C (σ := ι) (R := R)) mR m ▸ ht))
      (Ideal.pow_right_mono le_sup_right m hrem)
  let _ : IsHausdorff mP (MvPowerSeries ι R) := ⟨fun f hf ↦ MvPowerSeries.ext fun d ↦ by
    rw [map_zero]; refine IsHausdorff.haus' (I := mR) (M := R) _ fun n ↦ ?_
    let m := max n (d.degree + 1)
    have hc := hmem_coeff m f (by simpa using SModEq.sub_mem.mp (hf (2 * m))) d (by omega)
    exact SModEq.sub_mem.mpr (by simpa using Ideal.pow_le_pow_right (le_max_left n _) hc)⟩
  let _ : IsPrecomplete mP (MvPowerSeries ι R) := ⟨fun seq hseq ↦ by
    have hcauchy (d : ι →₀ ℕ) {m n : ℕ} (hmn : m ≤ n) :
        MvPowerSeries.coeff d (seq (2 * (m + d.degree + 1))) ≡
          MvPowerSeries.coeff d (seq (2 * (n + d.degree + 1)))
          [SMOD (mR ^ m • ⊤ : Submodule R R)] := by
      have hle2 : 2 * (m + d.degree + 1) ≤ 2 * (n + d.degree + 1) := by omega
      have hc := hmem_coeff (m + d.degree + 1) _ (by simpa using SModEq.sub_mem.mp (hseq hle2))
        d (by omega)
      rw [map_sub] at hc
      exact SModEq.sub_mem.mpr (by simpa using Ideal.pow_le_pow_right (by omega : m ≤ _) hc)
    let lim : MvPowerSeries ι R := fun d ↦
      (IsPrecomplete.prec' (I := mR) (M := R) _ (hcauchy d)).choose
    refine ⟨lim, fun n ↦ SModEq.sub_mem.mpr <| by
      suffices seq n - lim ∈ mP ^ n by simpa
      have h2n := hcoeff_mem n (seq (2 * n) - lim) fun d hd ↦ by
        have h1 := hmem_coeff n _ (by
          simpa using SModEq.sub_mem.mp (hseq (by omega : 2 * n ≤ 2 * (n + d.degree + 1)))) d hd
        have h2 : MvPowerSeries.coeff d (seq (2 * (n + d.degree + 1))) -
            MvPowerSeries.coeff d lim ∈ mR ^ n := by
          change MvPowerSeries.coeff d (seq (2 * (n + d.degree + 1))) - lim d ∈ mR ^ n
          simpa [lim] using SModEq.sub_mem.mp
            ((IsPrecomplete.prec' (I := mR) (M := R) _ (hcauchy d)).choose_spec n)
        rw [map_sub] at h1 ⊢
        rw [← sub_add_sub_cancel (MvPowerSeries.coeff d (seq (2 * n)))
          (MvPowerSeries.coeff d (seq (2 * (n + d.degree + 1)))) (MvPowerSeries.coeff d lim)]
        exact Ideal.add_mem _ h1 h2
      rw [← sub_add_sub_cancel (seq n) (seq (2 * n)) lim]
      exact Ideal.add_mem _ (by simpa using SModEq.sub_mem.mp (hseq (by omega : n ≤ 2 * n))) h2n⟩⟩
  exact ⟨⟩

section ProYoneda

variable {R₁ R₂ : Type uk} [CommRing R₁] [CommRing R₂] [Algebra Λ R₁] [Algebra Λ R₂]
  [IsNoetherianRing R₁] [IsLocalRing R₁] {π₁ : R₁ →ₐ[Λ] k} {π₂ : R₂ →ₐ[Λ] k}

omit [IsNoetherianRing R₁] in
/-- The quotient `R₁ ⧸ (maximalIdeal R₁)^(n + 1)` of a local ring is local. -/
theorem isLocalRing_quot_maximalIdeal_pow (n : ℕ) :
    IsLocalRing (R₁ ⧸ (IsLocalRing.maximalIdeal R₁) ^ (n + 1)) :=
  let _ : Nontrivial (R₁ ⧸ (IsLocalRing.maximalIdeal R₁) ^ (n + 1)) :=
    Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ (IsLocalRing.maximalIdeal.isMaximal R₁).ne_top
      (eq_top_iff.mpr (htop ▸ Ideal.pow_le_self (Nat.succ_ne_zero n)))
  IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

/-- The quotient `R₁ ⧸ (maximalIdeal R₁)^(n + 1)` of a Noetherian local ring is Artinian. -/
theorem isArtinianRing_quot_maximalIdeal_pow (n : ℕ) :
    IsArtinianRing (R₁ ⧸ (IsLocalRing.maximalIdeal R₁) ^ (n + 1)) := by
  let I := (IsLocalRing.maximalIdeal R₁) ^ (n + 1)
  let _ : IsLocalRing (R₁ ⧸ I) := isLocalRing_quot_maximalIdeal_pow (R₁ := R₁) n
  have hle : IsLocalRing.maximalIdeal (R₁ ⧸ I) ≤
      Ideal.map (Ideal.Quotient.mk I) (IsLocalRing.maximalIdeal R₁) := fun q hq ↦ by
    obtain ⟨_, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal _).mpr fun hu ↦
      ((IsLocalRing.mem_maximalIdeal _).mp hq) (hu.map (Ideal.Quotient.mk I)))
  exact (isArtinianRing_iff_isNilpotent_maximalIdeal (R₁ ⧸ I)).mpr ⟨n + 1, eq_bot_iff.mpr <|
    (Ideal.pow_right_mono hle (n + 1)).trans <| by
      rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]; intro _ hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx⟩

/-- The Artinian quotient `R₁ ⧸ (maximalIdeal R₁)^(n + 1)` as an object of `ArtinLocalAlg Λ k`. -/
@[expose] noncomputable def artinQuotPow (πR : R₁ →ₐ[Λ] k) (hπ : Function.Surjective πR)
    (n : ℕ) : ArtinLocalAlg Λ k :=
  let I := (IsLocalRing.maximalIdeal R₁) ^ (n + 1)
  have hker : RingHom.ker πR.toRingHom = IsLocalRing.maximalIdeal R₁ :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective πR.toRingHom hπ)
  let _ : IsLocalRing (R₁ ⧸ I) := isLocalRing_quot_maximalIdeal_pow (R₁ := R₁) n
  let _ : IsArtinianRing (R₁ ⧸ I) := isArtinianRing_quot_maximalIdeal_pow (R₁ := R₁) n
  ArtinLocalAlg.mk' (R₁ ⧸ I) (Ideal.Quotient.liftₐ I πR fun _ hr ↦ RingHom.mem_ker.mp <|
    hker.symm ▸ Ideal.pow_le_self (Nat.succ_ne_zero n) hr)
    (fun c ↦ let ⟨r, hr⟩ := hπ c; ⟨Ideal.Quotient.mk I r, hr⟩ : Function.Surjective _)

/-- Augmentation of `artinQuotPow πR hπ n` evaluates to `πR` on quotient classes. -/
@[simp] theorem artinQuotPow_augmentation (πR : R₁ →ₐ[Λ] k) (hπ : Function.Surjective πR)
    (n : ℕ) (r : R₁) :
    (artinQuotPow πR hπ n).augmentation
      (Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R₁) ^ (n + 1)) r) = πR r := by
  let _ : IsLocalRing (R₁ ⧸ (IsLocalRing.maximalIdeal R₁) ^ (n + 1)) :=
    isLocalRing_quot_maximalIdeal_pow (R₁ := R₁) n
  let _ : IsArtinianRing (R₁ ⧸ (IsLocalRing.maximalIdeal R₁) ^ (n + 1)) :=
    isArtinianRing_quot_maximalIdeal_pow (R₁ := R₁) n
  dsimp only [artinQuotPow]
  exact DFunLike.congr_fun (ArtinLocalAlg.augmentation_mk' _ _ _) (Ideal.Quotient.mk _ r)

/-- Canonical quotient map `R₁ →ₐ[Λ] R₁ ⧸ 𝔪^{n+1}` in `LocalAugHom`. -/
@[expose] noncomputable def artinQuotPowMk (πR : R₁ →ₐ[Λ] k) (hπ : Function.Surjective πR)
    (n : ℕ) : LocalAugHom πR (artinQuotPow πR hπ n) :=
  ⟨Ideal.Quotient.mkₐ Λ ((IsLocalRing.maximalIdeal R₁) ^ (n + 1)),
    AlgHom.ext (artinQuotPow_augmentation πR hπ n)⟩

/-- **Pro-Yoneda Morphism Lifting**: `η : proCorepFunctor π₁ ⟶ proCorepFunctor π₂` lifts
uniquely to an augmented `Λ`-algebra homomorphism `R₂ →ₐ[Λ] R₁`. -/
noncomputable def proYonedaAlgHom (hπ₁ : Function.Surjective π₁)
    [IsAdicComplete (IsLocalRing.maximalIdeal R₁) R₁]
    (η : proCorepFunctor π₁ ⟶ proCorepFunctor π₂) :
    { α : R₂ →ₐ[Λ] R₁ // π₁.comp α = π₂ ∧
      ∀ n x, Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R₁) ^ (n + 1)) (α x) =
        (η.app (artinQuotPow π₁ hπ₁ n) (artinQuotPowMk π₁ hπ₁ n)).1 x } := by
  let m₁ := IsLocalRing.maximalIdeal R₁; let Q := artinQuotPow π₁ hπ₁
  let transAlg {m n : ℕ} (hmn : m ≤ n) : (Q n).obj.left →ₐ[Λ] (Q m).obj.left :=
    Ideal.Quotient.liftₐ (m₁ ^ (n + 1)) (Ideal.Quotient.mkₐ Λ (m₁ ^ (m + 1)))
      fun _ hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_le_pow_right (by omega) hr)
  let trans {m n : ℕ} (hmn : m ≤ n) : Q n ⟶ Q m :=
    ArtinLocalAlg.homMk' (transAlg hmn) (AlgHom.ext fun q ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact (artinQuotPow_augmentation π₁ hπ₁ m r).trans
        (artinQuotPow_augmentation π₁ hπ₁ n r).symm)
  let ψ n := η.app (Q n) (artinQuotPowMk π₁ hπ₁ n)
  have hcomp {m n : ℕ} (hmn : m ≤ n) (x : R₂) :
      (trans hmn).hom.left.hom ((ψ n).1 x) = (ψ m).1 x := by
    have hnat := congrArg (fun φ : LocalAugHom π₂ (Q m) ↦ φ.1 x)
      (NatTrans.naturality_apply η (trans hmn) (artinQuotPowMk π₁ hπ₁ n))
    have hmk : (proCorepFunctor π₁).map (trans hmn) (artinQuotPowMk π₁ hπ₁ n) =
        artinQuotPowMk π₁ hπ₁ m := Subtype.ext <| AlgHom.ext fun _ ↦
      DFunLike.congr_fun (ArtinLocalAlg.homMk'_hom_left_hom (transAlg hmn) _) _
    rw [hmk] at hnat; exact hnat.symm
  let lift (x : R₂) (n : ℕ) : R₁ := (Ideal.Quotient.mk_surjective ((ψ n).1 x)).choose
  have hlift x n : Ideal.Quotient.mk (m₁ ^ (n + 1)) (lift x n) = (ψ n).1 x :=
    (Ideal.Quotient.mk_surjective ((ψ n).1 x)).choose_spec
  have hcauchy (x : R₂) {m n : ℕ} (hmn : m ≤ n) :
      lift x m ≡ lift x n [SMOD (m₁ ^ m • ⊤ : Submodule R₁ R₁)] := SModEq.sub_mem.mpr <| by
    have h1 : Ideal.Quotient.mk (m₁ ^ (m + 1)) (lift x n) =
        Ideal.Quotient.mk (m₁ ^ (m + 1)) (lift x m) := by
      rw [hlift x m, ← hcomp hmn x, ← hlift x n]; dsimp only [trans]
      exact (DFunLike.congr_fun (ArtinLocalAlg.homMk'_hom_left_hom (transAlg hmn) _)
        (Ideal.Quotient.mk _ (lift x n))).symm
    simpa using Ideal.pow_le_pow_right (Nat.le_succ m) (Ideal.Quotient.eq.mp h1.symm)
  let F (x : R₂) : R₁ := (IsPrecomplete.prec' (I := m₁) (M := R₁) _ (hcauchy x)).choose
  have hFmod (x : R₂) (n : ℕ) : Ideal.Quotient.mk (m₁ ^ (n + 1)) (F x) = (ψ n).1 x := by
    have hsub : lift x (n + 1) - F x ∈ m₁ ^ (n + 1) := by
      simpa [F] using SModEq.sub_mem.mp
        ((IsPrecomplete.prec' (I := m₁) (M := R₁) _ (hcauchy x)).choose_spec (n + 1))
    exact (Ideal.Quotient.eq.mpr hsub).symm.trans <| by
      rw [← hcomp (Nat.le_succ n) x, ← hlift x (n + 1)]; dsimp only [trans]
      exact (DFunLike.congr_fun (ArtinLocalAlg.homMk'_hom_left_hom (transAlg (Nat.le_succ n)) _)
        (Ideal.Quotient.mk _ (lift x (n + 1)))).symm
  have hEq (a b : R₁) (h : ∀ n, Ideal.Quotient.mk (m₁ ^ (n + 1)) a =
      Ideal.Quotient.mk (m₁ ^ (n + 1)) b) : a = b :=
    (IsHausdorff.eq_iff_smodEq (I := m₁)).mpr fun n ↦ SModEq.sub_mem.mpr <| by
      simpa using Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.Quotient.eq.mp (h n))
  refine ⟨
    { toFun := F, map_one' := hEq _ _ fun _ ↦ by rw [hFmod, map_one, map_one]; rfl
      map_mul' := fun _ _ ↦ hEq _ _ fun _ ↦ by rw [hFmod, map_mul, map_mul, hFmod, hFmod]; rfl
      map_zero' := hEq _ _ fun _ ↦ by rw [hFmod, map_zero, map_zero]; rfl
      map_add' := fun _ _ ↦ hEq _ _ fun _ ↦ by rw [hFmod, map_add, map_add, hFmod, hFmod]; rfl
      commutes' := fun _ ↦ hEq _ _ fun n ↦ by rw [hFmod, (ψ n).1.commutes]; rfl },
    AlgHom.ext fun x ↦ (artinQuotPow_augmentation π₁ hπ₁ 0 (F x)).symm.trans
      ((congrArg (Q 0).augmentation (hFmod x 0)).trans (DFunLike.congr_fun (ψ 0).2 x)),
    fun n x ↦ hFmod x n⟩

private theorem proYonedaAlgHom_comp_eq (hπ₁ : Function.Surjective π₁)
    [IsAdicComplete (IsLocalRing.maximalIdeal R₁) R₁]
    (η : proCorepFunctor π₁ ⟶ proCorepFunctor π₂)
    (A : ArtinLocalAlg Λ k) (φ : LocalAugHom π₁ A) :
    (⟨φ.1.comp (proYonedaAlgHom hπ₁ η).1,
      by rw [← AlgHom.comp_assoc, φ.2, (proYonedaAlgHom hπ₁ η).2.1]⟩ :
        LocalAugHom π₂ A) = η.app A φ := by
  obtain ⟨N, _, hN⟩ := exists_pos_maximalIdeal_pow_eq_bot A
  have hker : RingHom.ker π₁.toRingHom = IsLocalRing.maximalIdeal R₁ :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective π₁.toRingHom hπ₁)
  have hmap (r : R₁) (hr : r ∈ (IsLocalRing.maximalIdeal R₁) ^ (N + 1)) : φ.1 r = 0 :=
    Ideal.mem_bot.mp <| hN ▸ Ideal.pow_le_pow_right (Nat.le_succ N) (Ideal.pow_right_mono
      (Ideal.map_le_iff_le_comap.mpr fun _ hx ↦ by
        rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← A.augmentation_eq_zero_iff,
          ← AlgHom.comp_apply, φ.2]
        exact RingHom.mem_ker.mp (hker.symm ▸ hx)) _
      (Ideal.map_pow φ.1.toRingHom _ _ ▸ Ideal.mem_map_of_mem _ hr))
  let gAlg : (artinQuotPow π₁ hπ₁ N).obj.left →ₐ[Λ] A.obj.left :=
    Ideal.Quotient.liftₐ _ φ.1 hmap
  let g : artinQuotPow π₁ hπ₁ N ⟶ A := ArtinLocalAlg.homMk' gAlg
    (AlgHom.ext fun q ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact (DFunLike.congr_fun φ.2 r).trans (artinQuotPow_augmentation π₁ hπ₁ N r).symm)
  have hnat := NatTrans.naturality_apply η g (artinQuotPowMk π₁ hπ₁ N)
  rw [show (proCorepFunctor π₁).map g (artinQuotPowMk π₁ hπ₁ N) = φ from Subtype.ext <|
    AlgHom.ext fun _ ↦ DFunLike.congr_fun (ArtinLocalAlg.homMk'_hom_left_hom gAlg _) _] at hnat
  refine Subtype.ext <| AlgHom.ext fun x ↦ ?_
  rw [congrArg (fun ψ : LocalAugHom π₂ A ↦ ψ.1 x) hnat]
  change φ.1 ((proYonedaAlgHom hπ₁ η).1 x) =
    g.hom.left.hom ((η.app (artinQuotPow π₁ hπ₁ N) (artinQuotPowMk π₁ hπ₁ N)).1 x)
  rw [← (proYonedaAlgHom hπ₁ η).2.2 N x]; dsimp only [g]
  exact (DFunLike.congr_fun (ArtinLocalAlg.homMk'_hom_left_hom gAlg _)
    (Ideal.Quotient.mk _ ((proYonedaAlgHom hπ₁ η).1 x))).symm

/-- **Pro-Yoneda Ring Isomorphism Theorem**: naturally isomorphic pro-corepresentable functors
yield an explicit `Λ`-algebra isomorphism `R₁ ≃ₐ[Λ] R₂`. -/
noncomputable def proCorepNatIsoAlgEquiv [IsNoetherianRing R₂] [IsLocalRing R₂]
    (hπ₁ : Function.Surjective π₁) (hπ₂ : Function.Surjective π₂)
    [IsAdicComplete (IsLocalRing.maximalIdeal R₁) R₁]
    [IsAdicComplete (IsLocalRing.maximalIdeal R₂) R₂]
    (η : proCorepFunctor π₁ ≅ proCorepFunctor π₂) : R₁ ≃ₐ[Λ] R₂ :=
  have hcomp {A B : Type uk} [CommRing A] [CommRing B] [Algebra Λ A] [Algebra Λ B]
      [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B]
      {πA : A →ₐ[Λ] k} {πB : B →ₐ[Λ] k} (hπA : Function.Surjective πA)
      (hπB : Function.Surjective πB) [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
      [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
      (e : proCorepFunctor πA ≅ proCorepFunctor πB) :
      (proYonedaAlgHom hπA e.hom).1.comp (proYonedaAlgHom hπB e.inv).1 = AlgHom.id Λ A := by
    ext x; rw [AlgHom.comp_apply, AlgHom.id_apply,
      IsHausdorff.eq_iff_smodEq (I := IsLocalRing.maximalIdeal A)]; intro n
    have h1 := proYonedaAlgHom_comp_eq hπA e.hom (artinQuotPow πA hπA n) (artinQuotPowMk πA hπA n)
    have h2 := proYonedaAlgHom_comp_eq hπB e.inv (artinQuotPow πA hπA n)
      (e.hom.app (artinQuotPow πA hπA n) (artinQuotPowMk πA hπA n))
    rw [show e.inv.app (artinQuotPow πA hπA n) (e.hom.app _ (artinQuotPowMk πA hπA n)) =
      artinQuotPowMk πA hπA n by change (e.hom ≫ e.inv).app _ _ = _; rw [e.hom_inv_id]; rfl,
      ← h1] at h2
    have hq := Ideal.Quotient.eq.mp (congrArg (fun φ : LocalAugHom πA _ ↦ φ.1 x) h2)
    exact SModEq.sub_mem.mpr (by simpa using Ideal.pow_le_pow_right (Nat.le_succ n) hq)
  AlgEquiv.ofAlgHom (proYonedaAlgHom hπ₂ η.inv).1 (proYonedaAlgHom hπ₁ η.hom).1
    (hcomp hπ₂ hπ₁ η.symm) (hcomp hπ₁ hπ₂ η)

end ProYoneda
end MvPowerSeriesProCorep
end ProRepresentability

/-! ### Section 3: Global-to-Local `S`-Framing Isomorphism `R_S^□ ≅ R_S[[x_1, …, x_m]]` -/
section GlobalToLocalFraming
variable {Λ : Type uΛ} [CommRing Λ] {k : Type uk} [Field k] [Algebra Λ k]
  {n : Type} [DecidableEq n] [Fintype n] {S : Type}

/-- Every `α : S → kerAugmentationGL n A` uniquely normalizes by a global diagonal scalar. -/
theorem exists_unique_scalar_normalize {v₀ : S} {i₀ : n} {A : ArtinLocalAlg Λ k}
    (α : S → kerAugmentationGL n A) :
    ∃! m : IsLocalRing.maximalIdeal A.obj.left,
      (((scalarOneAddMaximal (n := n) A m.1 m.2 * α v₀).1 :
        Matrix n n A.obj.left) i₀ i₀) = 1 := by
  let c : A.obj.left := ((α v₀).1 : Matrix n n A.obj.left) i₀ i₀
  have hc : A.augmentation c = 1 := sub_eq_zero.mp <| by
    simpa [c, map_sub, map_one] using
      A.augmentation_eq_zero_iff.mpr ((mem_kerAugmentationGL_iff.mp (α v₀).2) i₀ i₀)
  obtain ⟨u, hu⟩ := A.isUnit_iff_augmentation_ne_zero.mpr (hc ▸ one_ne_zero)
  have hm0 : (u⁻¹ : A.obj.leftˣ).1 - 1 ∈ IsLocalRing.maximalIdeal A.obj.left := by
    rw [← A.augmentation_eq_zero_iff, map_sub, map_one, sub_eq_zero]
    simpa [hc] using (show A.augmentation (u⁻¹ : A.obj.leftˣ).1 * A.augmentation c = 1 by
      rw [← map_mul, ← hu, Units.inv_mul, map_one])
  have hmul (m : IsLocalRing.maximalIdeal A.obj.left) :
      (((scalarOneAddMaximal (n := n) A m.1 m.2 * α v₀).1 : Matrix n n _) i₀ i₀) =
        (1 + m.1) * c := by
    rw [Subgroup.coe_mul, Units.val_mul, val_coe_scalarOneAddMaximal]; simp [Matrix.scalar_apply, c]
  refine ⟨⟨(u⁻¹ : A.obj.leftˣ).1 - 1, hm0⟩, ?_, fun m hm ↦ Subtype.ext ?_⟩
  · dsimp only; rw [hmul ⟨_, hm0⟩, add_sub_cancel, ← hu, Units.inv_mul]
  · dsimp only at hm; rw [hmul m] at hm
    refine eq_sub_of_add_eq' ?_
    calc 1 + m.1 = (1 + m.1) * c * (u⁻¹ : A.obj.leftˣ).1 := by
          rw [mul_assoc, ← hu, Units.mul_inv, mul_one]
      _ = (u⁻¹ : A.obj.leftˣ).1 := by rw [hm, one_mul]

private def kerMatSubOne {A : ArtinLocalAlg Λ k} (g : kerAugmentationGL n A) (i j : n) :
    IsLocalRing.maximalIdeal A.obj.left :=
  ⟨(g.1 : Matrix n n A.obj.left) i j - (1 : Matrix n n A.obj.left) i j,
    (mem_kerAugmentationGL_iff.mp g.2) i j⟩

variable {Γ : Type uk} [Group Γ]

/-- Diagonal `S`-framed equivalence relation `(x, α) ~ (u • x, u · α)`. -/
abbrev framedQuotSetoid {G X : Type*} [Group G] [MulAction G X] (S : Type) :
    Setoid (X × (S → G)) where
  r p q := ∃ u : G, u • p.1 = q.1 ∧ ∀ v : S, u * p.2 v = q.2 v
  iseqv :=
    ⟨fun _ ↦ ⟨1, one_smul _ _, fun _ ↦ one_mul _⟩,
     fun ⟨u, hr, hα⟩ ↦ ⟨u⁻¹, by rw [← hr, inv_smul_smul],
       fun v ↦ by rw [← hα v, inv_mul_cancel_left]⟩,
     fun ⟨u, hr1, hα1⟩ ⟨w, hr2, hα2⟩ ↦
       ⟨w * u, by rw [mul_smul, hr1, hr2], fun v ↦ by rw [mul_assoc, hα1 v, hα2 v]⟩⟩

/-- Generic `S`-framed deformation subfunctor modulo diagonal `kerAugmentationGL n A`. -/
@[expose] def sFramedQuotSubfunctor {F : ArtinLocalAlg Λ k ⥤ Type uk}
    (L : ArtinLocalAlg Λ k → Type uk) [∀ A, MulAction (kerAugmentationGL n A) (L A)]
    (lmap : ∀ {A B : ArtinLocalAlg Λ k}, (A ⟶ B) → L A → L B)
    (lmap_id : ∀ A (x : L A), lmap (𝟙 A) x = x)
    (lmap_comp : ∀ {A B C} (f : A ⟶ B) (g : B ⟶ C) (x : L A), lmap (f ≫ g) x = lmap g (lmap f x))
    (lmap_smul : ∀ {A B} (f : A ⟶ B) (u : kerAugmentationGL n A) (x : L A),
      lmap f (u • x) = mapKerAugmentationGL f u • lmap f x)
    (proj : ∀ A, L A → F.obj A)
    (proj_smul : ∀ A (u : kerAugmentationGL n A) (x : L A), proj A (u • x) = proj A x)
    (proj_map : ∀ {A B} (f : A ⟶ B) (x : L A), proj B (lmap f x) = F.map f (proj A x))
    (D : Subfunctor F) (S : Type) : ArtinLocalAlg Λ k ⥤ Type uk where
  obj A := { x : Quotient (framedQuotSetoid (G := kerAugmentationGL n A) (X := L A) S) //
    Quotient.liftOn x (fun p ↦ proj A p.1) (fun _ _ ⟨_, hr, _⟩ ↦ by rw [← hr, proj_smul]) ∈
      D.obj A }
  map {A B} f := TypeCat.ofHom fun x ↦
    ⟨Quotient.liftOn x.1
        (fun p ↦ Quotient.mk (framedQuotSetoid S)
          (lmap f p.1, fun v ↦ mapKerAugmentationGL f (p.2 v)))
        (fun _ _ ⟨u, hr, hα⟩ ↦ Quotient.sound (s := framedQuotSetoid S)
          ⟨mapKerAugmentationGL f u, by rw [← lmap_smul, hr], fun v ↦ by rw [← map_mul, hα v]⟩),
     by rcases x with ⟨q, hq⟩; obtain ⟨⟨r, _⟩, rfl⟩ := Quotient.exists_rep q
        change proj B (lmap f r) ∈ D.obj B; rw [proj_map]; exact D.map f hq⟩
  map_id A := by
    ext : 2; funext ⟨q, _⟩; apply Subtype.ext; obtain ⟨⟨r, _⟩, rfl⟩ := Quotient.exists_rep q
    exact congrArg (Quotient.mk (framedQuotSetoid S))
      (Prod.ext (lmap_id A r) (funext fun _ ↦ by simp))
  map_comp f g := by
    ext : 2; funext ⟨q, _⟩; apply Subtype.ext; obtain ⟨⟨r, _⟩, rfl⟩ := Quotient.exists_rep q
    exact congrArg (Quotient.mk (framedQuotSetoid S))
      (Prod.ext (lmap_comp f g r) (funext fun _ ↦ by simp))

/-- Covariant `S`-framed polarized deformation functor constrained by `D` (`|n|²|S|` coords). -/
@[expose] def polarizedSFramedFunctor (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ)
    (D : Subfunctor (polarizedDeformationFunctor (Λ := Λ) r₀ χ)) (S : Type) :
    ArtinLocalAlg Λ k ⥤ Type uk :=
  sFramedQuotSubfunctor (PolarizedFramedLift r₀ χ) PolarizedFramedLift.map
    (fun _ ↦ PolarizedFramedLift.map_id) PolarizedFramedLift.map_comp
    PolarizedFramedLift.map_smul (fun _ ↦ PolarizedDeformation.mk)
    (fun _ u x ↦ PolarizedDeformation.mk_eq_mk_iff.mpr ⟨u⁻¹, inv_smul_smul u x⟩)
    (fun _ _ ↦ rfl) D S

/-- Covariant `S`-framed `GL_n` deformation functor constrained by `D` (`|n|²|S|-1` coords). -/
@[expose] def glSFramedFunctor (ρ₀ : Γ →* GeneralLinearGroup n k)
    (D : Subfunctor (deformationFunctor (Λ := Λ) ρ₀)) (S : Type) :
    ArtinLocalAlg Λ k ⥤ Type uk :=
  sFramedQuotSubfunctor (FramedLift ρ₀) FramedLift.map
    (fun _ ↦ FramedLift.map_id) FramedLift.map_comp FramedLift.map_smul
    (fun _ ↦ Deformation.mk) (fun _ ↦ Deformation.mk_smul)
    (fun f x ↦ (Deformation.map_mk f x).symm) D S

/-- Global-to-local framed restriction `[r, α] ↦ (v ↦ (α v)⁻¹ • r|_{G_v})`. -/
@[expose] def globalToLocalPolarizedFramedNatTrans {Gv : S → Type uk} [∀ v, Group (Gv v)]
    (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ)
    (D : Subfunctor (polarizedDeformationFunctor (Λ := Λ) r₀ χ)) (ι : ∀ v : S, Gv v →* Γ) :
    polarizedSFramedFunctor r₀ χ D S ⟶
      { obj := fun A ↦ ∀ v : S, PolarizedFramedLift (r₀.comp (ι v)) (χ.comp (ι v)) A
        map := fun f ↦ TypeCat.ofHom fun loc v ↦ PolarizedFramedLift.map f (loc v)
        map_id := fun _ ↦ by ext : 2; funext loc v; exact PolarizedFramedLift.map_id (loc v)
        map_comp := fun _ _ ↦ by
          ext : 2; funext loc v; exact PolarizedFramedLift.map_comp _ _ (loc v) } where
  app _ := TypeCat.ofHom fun x ↦
    Quotient.liftOn x.1 (fun p v ↦ (p.2 v)⁻¹ • restrictPolarizedFramedLift (ι v) p.1)
      fun p₁ _ ⟨u, hr, hα⟩ ↦ funext fun v ↦ by
        rw [← hα v, mul_inv_rev, mul_smul, ← hr,
          show restrictPolarizedFramedLift (ι v) (u • p₁.1) =
            u • restrictPolarizedFramedLift (ι v) p₁.1 from
              PolarizedFramedLift.ext_mat fun _ ↦ rfl, inv_smul_smul]
  naturality _ _ f := by
    ext : 2; funext ⟨q, _⟩ v; obtain ⟨⟨r, α⟩, rfl⟩ := Quotient.exists_rep q
    refine Eq.symm <| (PolarizedFramedLift.map_smul f (α v)⁻¹ _).trans ?_
    rw [map_inv]; exact congrArg (_ • ·) (PolarizedFramedLift.ext_mat fun _ ↦ rfl)

/-- Pushforward of a universal polarized lifting `r_univ : Γ →* CHTGroup n R` along `φ`. -/
@[expose] def pushPolarizedLift {R : Type uR} [CommRing R] [Algebra Λ R] {πR : R →ₐ[Λ] k}
    {r₀ : Γ →* CHTGroup n k} {χ : Γ →* Λˣ} (r_univ : Γ →* CHTGroup n R)
    (haug : ∀ γ : Γ, CHTGroup.map πR.toRingHom (r_univ γ) = r₀ γ)
    (hmult : ∀ γ : Γ, CHTGroup.multiplier (r_univ γ) =
      Units.map (algebraMap Λ R).toMonoidHom (χ γ))
    {A : ArtinLocalAlg Λ k} (φ : LocalAugHom πR A) : PolarizedFramedLift r₀ χ A where
  hom := (CHTGroup.map φ.1.toRingHom).comp r_univ
  augmentation_map γ := by
    rw [MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← CHTGroup.map_comp]
    change CHTGroup.map (A.augmentation.comp φ.1).toRingHom (r_univ γ) = _; rw [φ.2, haug γ]
  multiplier_map γ := by
    rw [MonoidHom.comp_apply, CHTGroup.multiplier_map, hmult γ]; exact Units.ext (φ.1.commutes _)

/-- Pushforward of a universal `GL_n` lifting `ρ_univ : Γ →* GL_n(R)` along `φ`. -/
@[expose] def pushGLLift {R : Type uR} [CommRing R] [Algebra Λ R] {πR : R →ₐ[Λ] k}
    {ρ₀ : Γ →* GeneralLinearGroup n k} (ρ_univ : Γ →* GeneralLinearGroup n R)
    (haug : ∀ γ : Γ, GeneralLinearGroup.map πR.toRingHom (ρ_univ γ) = ρ₀ γ)
    {A : ArtinLocalAlg Λ k} (φ : LocalAugHom πR A) : FramedLift ρ₀ A where
  hom := (GeneralLinearGroup.map φ.1.toRingHom).comp ρ_univ
  augmentation_map γ := by
    rw [MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp]
    change GeneralLinearGroup.map (A.augmentation.comp φ.1).toRingHom (ρ_univ γ) = _
    rw [φ.2, haug γ]

/-- **Polarized `S`-Framing Natural Isomorphism** (`|n|²|S|` coordinates under
`PolarizedCentralizerTrivial`). -/
noncomputable def polarizedSFramedProCorepNatIso [Fintype S]
    {R : Type uk} [CommRing R] [Algebra Λ R] {πR : R →ₐ[Λ] k}
    {r₀ : Γ →* CHTGroup n k} (hr₀ : PolarizedCentralizerTrivial r₀) (χ : Γ →* Λˣ)
    (D : Subfunctor (polarizedDeformationFunctor (Λ := Λ) r₀ χ))
    (r_univ : Γ →* CHTGroup n R)
    (haug : ∀ γ : Γ, CHTGroup.map πR.toRingHom (r_univ γ) = r₀ γ)
    (hmult : ∀ γ : Γ, CHTGroup.multiplier (r_univ γ) =
      Units.map (algebraMap Λ R).toMonoidHom (χ γ))
    (hD : ∀ (A : ArtinLocalAlg Λ k) (φ : LocalAugHom πR A),
      PolarizedDeformation.mk (pushPolarizedLift r_univ haug hmult φ) ∈ D.obj A)
    (hbij : ∀ A : ArtinLocalAlg Λ k, Function.Bijective fun φ : LocalAugHom πR A ↦
      (⟨PolarizedDeformation.mk (pushPolarizedLift r_univ haug hmult φ), hD A φ⟩ : D.obj A)) :
    proCorepFunctor (mvPowerSeriesAug πR (Fin (Fintype.card n ^ 2 * Fintype.card S))) ≅
      polarizedSFramedFunctor r₀ χ D S :=
  let eIdx : (S × n × n) ≃ Fin (Fintype.card n ^ 2 * Fintype.card S) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_prod, sq]; ring)
  let mkα (A : ArtinLocalAlg Λ k) (c : Fin (Fintype.card n ^ 2 * Fintype.card S) →
      IsLocalRing.maximalIdeal A.obj.left) (v : S) : kerAugmentationGL n A :=
    oneAddMaximal A (Matrix.of fun i j ↦ (c (eIdx (v, i, j))).1) fun i j ↦ (c (eIdx (v, i, j))).2
  (mvPowerSeriesProCorepNatIso πR (Fin (Fintype.card n ^ 2 * Fintype.card S))).trans <|
    NatIso.ofComponents (fun A ↦ Equiv.toIso (Equiv.ofBijective
      (fun p ↦ (⟨Quotient.mk (framedQuotSetoid S)
        (pushPolarizedLift r_univ haug hmult p.1, mkα A p.2),
        hD A p.1⟩ : (polarizedSFramedFunctor r₀ χ D S).obj A))
      ⟨fun ⟨φ₁, c₁⟩ ⟨φ₂, c₂⟩ h ↦ by
        obtain ⟨u, hr, hα⟩ := Quotient.exact (s := framedQuotSetoid S) (congrArg Subtype.val h)
        have hφ : φ₁ = φ₂ := (hbij A).1 <| Subtype.ext <|
          PolarizedDeformation.mk_eq_mk_iff.mpr ⟨u, hr⟩
        subst hφ
        have hu1 := (smul_polarizedFramedLift_eq_self_iff_of_polarizedCentralizerTrivial
          hr₀ _ _).mp hr
        refine Prod.ext rfl (funext fun idx ↦ Subtype.ext ?_); let p := eIdx.symm idx
        have hm := congrFun (congrFun ((oneAddMaximal_eq_iff A _ _).mp
          (by simpa [hu1] using hα p.1)) p.2.1) p.2.2
        simpa [p, Matrix.of_apply, Equiv.apply_symm_apply] using hm,
       fun ⟨q, hq⟩ ↦ by
        obtain ⟨⟨r, β⟩, rfl⟩ := Quotient.exists_rep q
        obtain ⟨φ, hφ⟩ := (hbij A).2 ⟨PolarizedDeformation.mk r, hq⟩
        obtain ⟨u, hu⟩ := PolarizedDeformation.mk_eq_mk_iff.mp (congrArg Subtype.val hφ).symm
        let c := fun idx ↦ let p := eIdx.symm idx; kerMatSubOne (u * β p.1) p.2.1 p.2.2
        have hmkα (v : S) : mkα A c v = u * β v := Subtype.ext <| Units.ext <|
          (val_coe_oneAddMaximal A _ _).trans <| Matrix.ext fun i j ↦ by
            dsimp only [Matrix.add_apply, Matrix.of_apply, c, kerMatSubOne]
            rw [Equiv.symm_apply_apply]; exact add_sub_cancel _ _
        exact ⟨(φ, c), Subtype.ext (Quotient.sound (s := framedQuotSetoid S) ⟨u⁻¹,
          by dsimp only; rw [← hu, inv_smul_smul],
          fun v ↦ by dsimp only; rw [hmkα v, inv_mul_cancel_left]⟩)⟩⟩))
      fun f ↦ by
        ext : 2; funext x; rcases x with ⟨_, _⟩
        exact Subtype.ext <| congrArg (Quotient.mk (framedQuotSetoid S)) (Prod.ext
          (PolarizedFramedLift.ext_mat fun _ ↦ rfl)
          (funext fun _ ↦ ((oneAddMaximal_eq_iff _ _ _).mpr <| Matrix.ext fun _ _ ↦ rfl).trans
            (mapKerAugmentationGL_oneAddMaximal f _ _).symm))

/-- **Global-to-Local `GL_n` `S`-Framing Natural Isomorphism** (`|n|²|S|-1` coords). -/
noncomputable def glSFramedProCorepNatIso [Fintype S]
    {R : Type uk} [CommRing R] [Algebra Λ R] {πR : R →ₐ[Λ] k}
    {ρ₀ : Γ →* GeneralLinearGroup n k} (hρ₀ : HasScalarCentralizer ρ₀)
    (D : Subfunctor (deformationFunctor (Λ := Λ) ρ₀)) (v₀ : S) (i₀ : n)
    (ρ_univ : Γ →* GeneralLinearGroup n R)
    (haug : ∀ γ : Γ, GeneralLinearGroup.map πR.toRingHom (ρ_univ γ) = ρ₀ γ)
    (hD : ∀ (A : ArtinLocalAlg Λ k) (φ : LocalAugHom πR A),
      Deformation.mk (pushGLLift ρ_univ haug φ) ∈ D.obj A)
    (hbij : ∀ A : ArtinLocalAlg Λ k, Function.Bijective fun φ : LocalAugHom πR A ↦
      (⟨Deformation.mk (pushGLLift ρ_univ haug φ), hD A φ⟩ : D.obj A)) :
    proCorepFunctor (mvPowerSeriesAug πR (Fin (Fintype.card n ^ 2 * Fintype.card S - 1))) ≅
      glSFramedFunctor ρ₀ D S := by
  classical
  let eP : { p : S × n × n // p ≠ (v₀, i₀, i₀) } ≃ Fin (Fintype.card n ^ 2 * Fintype.card S - 1) :=
    Fintype.equivFinOfCardEq <| by
      have h1 := Fintype.card_subtype_compl (fun p : S × n × n ↦ p = (v₀, i₀, i₀))
      simp only [Fintype.card_unique, Fintype.card_prod] at h1
      rw [h1]; congr 1; rw [sq]; ring
  let mkα (A : ArtinLocalAlg Λ k) (c : Fin (Fintype.card n ^ 2 * Fintype.card S - 1) →
      IsLocalRing.maximalIdeal A.obj.left) (v : S) : kerAugmentationGL n A :=
    oneAddMaximal A (Matrix.of fun i j ↦
      if h : (v, i, j) = (v₀, i₀, i₀) then 0 else (c (eP ⟨(v, i, j), h⟩)).1)
      fun i j ↦ by
        dsimp only [Matrix.of_apply]; split_ifs with h
        · exact zero_mem _
        · exact (c _).2
  have hnorm (A : ArtinLocalAlg Λ k) c :
      (mkα A c v₀ : GeneralLinearGroup n A.obj.left) i₀ i₀ = 1 := by
    dsimp only [mkα]; rw [oneAddMaximal_apply]; simp [Matrix.one_apply_eq]
  exact (mvPowerSeriesProCorepNatIso πR (Fin (Fintype.card n ^ 2 * Fintype.card S - 1))).trans <|
    NatIso.ofComponents (fun A ↦ Equiv.toIso (Equiv.ofBijective
      (fun p ↦ (⟨Quotient.mk (framedQuotSetoid S) (pushGLLift ρ_univ haug p.1, mkα A p.2),
        hD A p.1⟩ : (glSFramedFunctor ρ₀ D S).obj A))
      ⟨fun ⟨φ₁, c₁⟩ ⟨φ₂, c₂⟩ h ↦ by
        obtain ⟨u, hr, hα⟩ := Quotient.exact (s := framedQuotSetoid S) (congrArg Subtype.val h)
        have hφ : φ₁ = φ₂ := (hbij A).1 <| Subtype.ext <|
          Deformation.mk_eq_mk_iff.mpr (areStrictlyEquivalent_iff.mpr ⟨u, hr⟩)
        subst hφ; obtain ⟨m, hm, hu⟩ := (smul_framedLift_eq_self_iff hρ₀).mp hr
        have hm0 : m = 0 := by
          have h00 := congrArg (fun g : kerAugmentationGL n A ↦
            (g : GeneralLinearGroup n A.obj.left) i₀ i₀) (hα v₀)
          rw [hu, hnorm A c₂, Subgroup.coe_mul, Units.val_mul, val_coe_scalarOneAddMaximal] at h00
          have hm_eq : (1 + m) * (mkα A c₁ v₀ : GeneralLinearGroup n A.obj.left) i₀ i₀ = 1 := by
            simpa [Matrix.scalar_apply] using h00
          rw [hnorm A c₁, mul_one] at hm_eq; exact add_left_cancel (hm_eq.trans (add_zero 1).symm)
        subst hm0; have hu1 : u = 1 := hu.trans (scalarOneAddMaximal_zero A)
        refine Prod.ext rfl (funext fun idx ↦ Subtype.ext ?_); let p := (eP.symm idx).1
        have hne : ¬ (p.1 = v₀ ∧ p.2.1 = i₀ ∧ p.2.2 = i₀) :=
          fun ⟨h1, h2, h3⟩ ↦ (eP.symm idx).2 (Prod.ext h1 (Prod.ext h2 h3))
        have hmat := congrFun (congrFun ((oneAddMaximal_eq_iff A _ _).mp
          (by simpa [hu1] using hα p.1)) p.2.1) p.2.2
        simpa [p, Matrix.of_apply, hne, Equiv.apply_symm_apply] using hmat,
       fun ⟨q, hq⟩ ↦ by
        obtain ⟨⟨ρ, β⟩, rfl⟩ := Quotient.exists_rep q
        obtain ⟨φ, hφ⟩ := (hbij A).2 ⟨Deformation.mk ρ, hq⟩
        obtain ⟨u, hu⟩ := areStrictlyEquivalent_iff.mp <|
          Deformation.mk_eq_mk_iff.mp (congrArg Subtype.val hφ).symm
        obtain ⟨m, hm, _⟩ := exists_unique_scalar_normalize (v₀ := v₀) (i₀ := i₀) (fun v ↦ u * β v)
        let α (v : S) := scalarOneAddMaximal (n := n) A m.1 m.2 * (u * β v)
        let c := fun idx ↦ let p := (eP.symm idx).1; kerMatSubOne (α p.1) p.2.1 p.2.2
        have hmkα (v : S) : mkα A c v = α v := Subtype.ext <| Units.ext <|
          (val_coe_oneAddMaximal A _ _).trans <| Matrix.ext fun i j ↦ by
            simp only [Matrix.add_apply, Matrix.of_apply, c, kerMatSubOne]
            split_ifs with h
            · rcases Prod.mk.inj h with ⟨rfl, hij⟩; rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
              rw [add_zero, Matrix.one_apply_eq, hm]
            · rw [Equiv.symm_apply_apply, add_sub_cancel]
        exact ⟨(φ, c), Subtype.ext ((Quotient.sound (s := framedQuotSetoid S)
          ⟨scalarOneAddMaximal A m.1 m.2 * u, by
            dsimp only; rw [mul_smul, hu, (smul_framedLift_eq_self_iff hρ₀).mpr ⟨m.1, m.2, rfl⟩],
            fun v ↦ by dsimp only; exact (mul_assoc _ _ _).trans (hmkα v).symm⟩).symm)⟩⟩))
      fun f ↦ by
        ext : 2; funext x; rcases x with ⟨_, _⟩; apply Subtype.ext
        refine congrArg (Quotient.mk (framedQuotSetoid S)) (Prod.ext
          (FramedLift.ext <| MonoidHom.ext fun γ ↦ by
            rw [FramedLift.map_hom_apply]; exact GeneralLinearGroup.ext fun _ _ ↦ rfl)
          (funext fun v ↦ ((oneAddMaximal_eq_iff _ _ _).mpr <| Matrix.ext fun i j ↦ ?_).trans
            (mapKerAugmentationGL_oneAddMaximal f _ _).symm))
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
        split_ifs
        · exact (map_zero _).symm
        · rfl

section FramingRingIsos
variable [Fintype S] {RS RSq : Type uk} [CommRing RS] [CommRing RSq] [Algebra Λ RS]
  [Algebra Λ RSq] [IsNoetherianRing RS] [IsNoetherianRing RSq] [IsLocalRing RS] [IsLocalRing RSq]
  {πS : RS →ₐ[Λ] k} {πSq : RSq →ₐ[Λ] k}
  (hπS : Function.Surjective πS) (hπSq : Function.Surjective πSq)
  [IsAdicComplete (IsLocalRing.maximalIdeal RS) RS]
  [IsAdicComplete (IsLocalRing.maximalIdeal RSq) RSq]

/-- **Ring-Level `S`-Framing Isomorphism `R_S^□ ≃ₐ[Λ] MvPowerSeries (Fin m) R_S`**. -/
noncomputable def framingRingAlgEquiv {m : ℕ}
    (η : proCorepFunctor πSq ≅ proCorepFunctor (mvPowerSeriesAug πS (Fin m))) :
    RSq ≃ₐ[Λ] MvPowerSeries (Fin m) RS :=
  proCorepNatIsoAlgEquiv hπSq (fun c ↦ let ⟨r, hr⟩ := hπS c
    ⟨MvPowerSeries.C r, (congrArg πS (MvPowerSeries.constantCoeff_C r)).trans hr⟩) η

/-- **Rank-2 `4|S| - 1` Framing Ring Isomorphism**: `R_S^□ ≃ₐ[Λ] R_S[[x_1, …, x_{4|S|-1}]]`. -/
noncomputable def rankTwoFramingRingIso {ρ₀ : Γ →* GeneralLinearGroup (Fin 2) k}
    (hρ₀ : HasScalarCentralizer ρ₀) (D : Subfunctor (deformationFunctor (Λ := Λ) ρ₀)) (v₀ : S)
    (ρ_univ : Γ →* GeneralLinearGroup (Fin 2) RS)
    (haug : ∀ γ : Γ, GeneralLinearGroup.map πS.toRingHom (ρ_univ γ) = ρ₀ γ)
    (hD : ∀ A φ, Deformation.mk (pushGLLift ρ_univ haug φ) ∈ D.obj A)
    (hbij : ∀ A, Function.Bijective fun φ : LocalAugHom πS A ↦
      (⟨Deformation.mk (pushGLLift ρ_univ haug φ), hD A φ⟩ : D.obj A))
    (ηSq : proCorepFunctor πSq ≅ glSFramedFunctor ρ₀ D S) :
    RSq ≃ₐ[Λ] MvPowerSeries (Fin (4 * Fintype.card S - 1)) RS :=
  (show Fintype.card (Fin 2) ^ 2 * Fintype.card S - 1 = 4 * Fintype.card S - 1 by simp) ▸
    framingRingAlgEquiv hπS hπSq
      (ηSq.trans (glSFramedProCorepNatIso hρ₀ D v₀ (0 : Fin 2) ρ_univ haug hD hbij).symm)

/-- **Rank-3 Polarized `9|S|` Framing Ring Iso**: `R_S^{□, pol} ≃ₐ[Λ] R_S[[x_1, …, x_{9|S|}]]`. -/
noncomputable def rankThreePolarizedFramingRingIso {r₀ : Γ →* CHTGroup (Fin 3) k}
    (hr₀ : PolarizedCentralizerTrivial r₀) (χ : Γ →* Λˣ)
    (D : Subfunctor (polarizedDeformationFunctor (Λ := Λ) r₀ χ)) (r_univ : Γ →* CHTGroup (Fin 3) RS)
    (haug : ∀ γ : Γ, CHTGroup.map πS.toRingHom (r_univ γ) = r₀ γ)
    (hmult : ∀ γ : Γ, CHTGroup.multiplier (r_univ γ) =
      Units.map (algebraMap Λ RS).toMonoidHom (χ γ))
    (hD : ∀ A φ, PolarizedDeformation.mk (pushPolarizedLift r_univ haug hmult φ) ∈ D.obj A)
    (hbij : ∀ A, Function.Bijective fun φ : LocalAugHom πS A ↦
      (⟨PolarizedDeformation.mk (pushPolarizedLift r_univ haug hmult φ), hD A φ⟩ : D.obj A))
    (ηSq : proCorepFunctor πSq ≅ polarizedSFramedFunctor r₀ χ D S) :
    RSq ≃ₐ[Λ] MvPowerSeries (Fin (9 * Fintype.card S)) RS :=
  (show Fintype.card (Fin 3) ^ 2 * Fintype.card S = 9 * Fintype.card S by simp) ▸
    framingRingAlgEquiv hπS hπSq
      (ηSq.trans (polarizedSFramedProCorepNatIso hr₀ χ D r_univ haug hmult hD hbij).symm)

end FramingRingIsos

/-- **Framed vs. Unframed Tangent Dimension**: `dim_k t_{R_S^□} = dim_k t_{R_S} + m`. -/
theorem finrank_tangentSpace_framing {RS RSq : Type uk} [CommRing RS] [CommRing RSq]
    [Algebra Λ RS] [Algebra Λ RSq] {πS : RS →ₐ[Λ] k} {πSq : RSq →ₐ[Λ] k} {m : ℕ}
    (η : proCorepFunctor πSq ≅ proCorepFunctor (mvPowerSeriesAug πS (Fin m)))
    [Module.Finite k (TangentSpace (proCorepFunctor πS))] :
    Module.finrank k (TangentSpace (proCorepFunctor πSq)) =
      Module.finrank k (TangentSpace (proCorepFunctor πS)) + m := by
  have h := ((tangentLinearEquiv η).trans (mvPowerSeriesTangentEquiv πS (Fin m))).finrank_eq
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] at h; exact h

end GlobalToLocalFraming

/-! ### Section 4: Local Tangent-Space Obstructions, Lifting Obstructions, and Unitary Bridge -/
section LocalTangentObstructions
variable {Λ : Type uΛ} [CommRing Λ] {k : Type uk} [Field k] [Algebra Λ k]
  {Γ : Type uG} [Group Γ] {n : Type} [DecidableEq n] [Fintype n]
  {V : Type uV} {Gv : V → Type uG} [∀ v, Group (Gv v)]

/-- **Local Tangent-Space Obstruction Map**:
`H¹(Γ, ad(r₀)) →ₗ[k] ∏_v H¹(G_v, ad(r₀|_{G_v})) / L_v`. -/
noncomputable def polarizedLocalTangentObstructionMap
    (r₀ : Γ →* CHTGroup n k) (χ : Γ →* Λˣ)
    [Fact ((Units.map (algebraMap Λ k).toMonoidHom).comp χ = CHTGroup.multiplier.comp r₀)]
    (ι : ∀ v : V, Gv v →* Γ) (D : ∀ v : V, Subfunctor
      (polarizedDeformationFunctor (Λ := Λ) (r₀.comp (ι v)) (χ.comp (ι v))))
    [∀ v, IsDeformationCondition (D v)] :
    NumberTheory.FirstCohomology Γ (PolarizedAdjointModule r₀) →ₗ[k] ∀ v : V,
      NumberTheory.FirstCohomology (Gv v) (PolarizedAdjointModule (r₀.comp (ι v))) ⧸
        (polarizedSelmerStructure r₀ χ ι D).localCond v :=
  LinearMap.pi fun v ↦
    ((polarizedSelmerStructure r₀ χ ι D).localCond v).mkQ.comp (restrictPolarizedAdjointH1 r₀ (ι v))

/-- **Global-vs-Local Cotangent and Local Tangent-Obstruction Dimension Relation**. -/
theorem finrank_cotangent_add_localObstruction_eq_and_le {R : Type (max uG uk)} [CommRing R]
    [Algebra k R] [IsLocalRing R] (πR : R →ₐ[k] k)
    [Module.Finite k (IsLocalRing.maximalIdeal R).Cotangent] {r₀ : Γ →* CHTGroup n k} (χ : Γ →* kˣ)
    [Fact ((Units.map (algebraMap k k).toMonoidHom).comp χ = CHTGroup.multiplier.comp r₀)]
    [Fintype V] (ι : ∀ v : V, Gv v →* Γ)
    (D : ∀ v : V, Subfunctor (polarizedDeformationFunctor (Λ := k) (r₀.comp (ι v)) (χ.comp (ι v))))
    [∀ v, IsDeformationCondition (D v)]
    (e : proCorepFunctor πR ≅ (globalPolarizedConstrainedSubfunctor r₀ χ ι D).toFunctor)
    [Module.Finite k (NumberTheory.FirstCohomology Γ (PolarizedAdjointModule r₀))]
    [∀ v, Module.Finite k
      (NumberTheory.FirstCohomology (Gv v) (PolarizedAdjointModule (r₀.comp (ι v))) ⧸
        (polarizedSelmerStructure r₀ χ ι D).localCond v)] :
    LinearMap.ker (polarizedLocalTangentObstructionMap (Λ := k) r₀ χ ι D) =
        NumberTheory.selmerModule (fun v ↦ restrictPolarizedAdjointH1 r₀ (ι v))
          (polarizedSelmerStructure r₀ χ ι D) ∧
    Module.finrank k (LinearMap.range (polarizedLocalTangentObstructionMap r₀ χ ι D)) +
        Module.finrank k (IsLocalRing.maximalIdeal R).Cotangent =
      Module.finrank k (NumberTheory.FirstCohomology Γ (PolarizedAdjointModule r₀)) ∧
    Module.finrank k (NumberTheory.FirstCohomology Γ (PolarizedAdjointModule r₀)) ≤
      Module.finrank k (IsLocalRing.maximalIdeal R).Cotangent + ∑ v : V, Module.finrank k
        (NumberTheory.FirstCohomology (Gv v) (PolarizedAdjointModule (r₀.comp (ι v))) ⧸
          (polarizedSelmerStructure r₀ χ ι D).localCond v) := by
  have hker : LinearMap.ker (polarizedLocalTangentObstructionMap (Λ := k) r₀ χ ι D) =
      NumberTheory.selmerModule (fun v ↦ restrictPolarizedAdjointH1 r₀ (ι v))
        (polarizedSelmerStructure r₀ χ ι D) := by
    ext _; rw [LinearMap.mem_ker, funext_iff, NumberTheory.mem_selmerModule_iff]
    exact forall_congr' fun _ ↦ Submodule.Quotient.mk_eq_zero _
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (polarizedLocalTangentObstructionMap (Λ := k) r₀ χ ι D)
  rw [hker, ← finrank_cotangent_eq_finrank_polarizedSelmerModule πR χ ι D e] at hrn
  have hle := (Submodule.finrank_le (LinearMap.range
    (polarizedLocalTangentObstructionMap (Λ := k) r₀ χ ι D))).trans_eq (Module.finrank_pi_fintype k)
  exact ⟨hker, hrn, by omega⟩

end LocalTangentObstructions

/-- **Even-Subgroup Square-Zero Lifting Obstruction Compatibility**. -/
theorem liftingObstruction_evenRep_eq_zero_of_exists_polarizedLift {Γ : Type uG} [Group Γ]
    {n : Type} [DecidableEq n] [Fintype n] {A' A : Type*} [CommRing A'] [CommRing A]
    {π : A' →+* A} (hπ : IsSquareZeroExtension π) {r : Γ →* CHTGroup n A}
    (h : ∃ r' : Γ →* CHTGroup n A', ∀ γ : Γ, CHTGroup.map π (r' γ) = r γ) :
    liftingObstruction hπ (evenRep r) = 0 := by
  rcases h with ⟨r', hr'⟩
  refine (liftingObstruction_eq_zero_iff_exists_lift hπ (evenRep r)).mpr ⟨{
    toFun := fun g ↦ (r' g.1).mat, map_one' := by change (r' 1).mat = 1; rw [map_one]; rfl,
    map_mul' := fun g₁ g₂ ↦ by
      have hp : (r' g₁.1).parity = false :=
        (congrArg CHTGroup.parity (hr' g₁.1)).trans (mem_evenSubgroup_iff.mp g₁.2)
      change (r' (g₁.1 * g₂.1)).mat = (r' g₁.1).mat * (r' g₂.1).mat
      rw [map_mul, CHTGroup.mul_mat, hp]; simp }, fun g ↦ congrArg CHTGroup.mat (hr' g.1)⟩

/-- **Odd-Prime `U(3)` Polarized Deformation Pro-Representability and GMA Lifting**. -/
theorem unitary_odd_prime_polarized_deformation_proRep {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 3 < ℓ)
    {Λ : Type uΛ} [CommRing Λ] [Algebra Λ (ZMod ℓ)] {Γ : Type uG} [Group Γ]
    {r₀ : Γ →* CHTGroup (Fin 3) (ZMod ℓ)} (heven : HasScalarCentralizer (evenRep r₀))
    (hodd : ∃ γ₀ : Γ, (r₀ γ₀).parity = true) (χ : Γ →* Λˣ)
    [Fact ((Units.map (algebraMap Λ (ZMod ℓ)).toMonoidHom).comp χ = CHTGroup.multiplier.comp r₀)]
    {V : Type uV} {Gv : V → Type uG} [∀ v, Group (Gv v)] (ι : ∀ v : V, Gv v →* Γ)
    (D : ∀ v : V, Subfunctor (polarizedDeformationFunctor (Λ := Λ) (r₀.comp (ι v)) (χ.comp (ι v))))
    [∀ v, IsDeformationCondition (D v)] {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (hinj : Function.Injective (algebraMap R K)) (B C : Submodule R K)
    (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ LinearMap.range (Algebra.linearMap R K)) :
    (2 : ZMod ℓ) ≠ 0 ∧ PolarizedCentralizerTrivial r₀ ∧
      SatisfiesH4 (globalPolarizedConstrainedSubfunctor r₀ χ ι D).toFunctor ∧
      ((GaloisDeformation.reducibilityIdeal B C = ⊥ ∧ (B = ⊥ ∨ C = ⊥) ∧
          Submodule.span K (EndoCongruenceU3.u3SubalgebraGMA R B C hBC :
            Set (Matrix (Fin 3) (Fin 3) K)) ≠ ⊤) ∨
        (GaloisDeformation.reducibilityIdeal B C ≠ ⊥ ∧
          Submodule.span K (EndoCongruenceU3.u3SubalgebraGMA R B C hBC :
            Set (Matrix (Fin 3) (Fin 3) K)) = ⊤)) := by
  have h2 : (2 : ZMod ℓ) ≠ 0 := fun h0 ↦ by
    have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 ℓ).mp (by exact_mod_cast h0))
    omega
  have htriv := polarizedCentralizerTrivial_of_hasScalarCentralizer_evenRep h2 heven hodd
  refine ⟨h2, htriv,
    satisfiesH4_globalPolarizedConstrained_of_polarizedCentralizerTrivial r₀ χ ι D htriv, ?_⟩
  rcases UnitarySelmerBridge.u3_gma_irreducible_or_endoscopic_obstruction hinj B C hBC with
    ⟨hJ, hBC0, hspan, _⟩ | ⟨hJ, hspan, _⟩
  · exact Or.inl ⟨hJ, hBC0, hspan⟩
  · exact Or.inr ⟨hJ, hspan⟩

/-! ### Section 5: Concrete Rank-3 Polarized Realizations and Sharpness Counterexamples -/
section ConcreteRankThreeAndSharpness

/-- 3-cycle permutation matrix in `GL (Fin 3) R`. -/
@[expose] def cycle3GL (R : Type*) [CommRing R] : GeneralLinearGroup (Fin 3) R where
  val := Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
  inv := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Diagonal sign reflection `diag(-1, 1, 1)` in `GL (Fin 3) R`. -/
@[expose] def diagSign0GL (R : Type*) [CommRing R] : GeneralLinearGroup (Fin 3) R where
  val := Matrix.of ![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  inv := Matrix.of ![![-1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Explicit rank-3 odd-polarized representation `FreeGroup (Fin 3) →* CHTGroup (Fin 3) k`. -/
@[expose] def rank3PolarizedRep (k : Type*) [Field k] : FreeGroup (Fin 3) →* CHTGroup (Fin 3) k :=
  FreeGroup.lift fun i : Fin 3 ↦ match i with
    | ⟨0, _⟩ => CHTGroup.ofGL (cycle3GL k) | ⟨1, _⟩ => CHTGroup.ofGL (diagSign0GL k)
    | ⟨2, _⟩ => CHTGroup.jElem (Fin 3) k

/-- Over every field `k` with `(2 : k) ≠ 0`, `evenRep (rank3PolarizedRep k)` has scalar
centralizer and `rank3PolarizedRep k` has trivial polarized centralizer. -/
theorem hasScalarCentralizer_and_polarizedCentralizerTrivial_rank3PolarizedRep
    (k : Type*) [Field k] (h2 : (2 : k) ≠ 0) :
    HasScalarCentralizer (evenRep (rank3PolarizedRep k)) ∧
      PolarizedCentralizerTrivial (rank3PolarizedRep k) := by
  have heven : HasScalarCentralizer (evenRep (rank3PolarizedRep k)) :=
    hasScalarCentralizer_iff.mpr fun X hX ↦ by
      have hP : (cycle3GL k : Matrix (Fin 3) (Fin 3) k) * X =
          X * (cycle3GL k : Matrix (Fin 3) (Fin 3) k) := by
        have h := hX ⟨FreeGroup.of 0, by simp [mem_evenSubgroup_iff, rank3PolarizedRep]⟩
        rw [evenRep_apply] at h; simpa [rank3PolarizedRep, CHTGroup.ofGL_mat] using h
      have hD0 : (diagSign0GL k : Matrix (Fin 3) (Fin 3) k) * X =
          X * (diagSign0GL k : Matrix (Fin 3) (Fin 3) k) := by
        have h := hX ⟨FreeGroup.of 1, by simp [mem_evenSubgroup_iff, rank3PolarizedRep]⟩
        rw [evenRep_apply] at h; simpa [rank3PolarizedRep, CHTGroup.ofGL_mat] using h
      have hD1 : Matrix.of ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1]] * X =
          X * Matrix.of ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1]] := by
        have hraw := hX ⟨FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹,
          by simp [mem_evenSubgroup_iff, rank3PolarizedRep]⟩
        rw [evenRep_apply] at hraw
        have hmat : ((rank3PolarizedRep k
            (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹)).mat :
              Matrix (Fin 3) (Fin 3) k) = Matrix.of ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1]] := by
          rw [map_mul, map_mul, map_inv, rank3PolarizedRep, FreeGroup.lift_apply_of,
            FreeGroup.lift_apply_of]
          dsimp only
          rw [← map_inv CHTGroup.ofGL, ← map_mul CHTGroup.ofGL, ← map_mul CHTGroup.ofGL,
            CHTGroup.ofGL_mat]
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [cycle3GL, diagSign0GL, Matrix.mul_apply, Fin.sum_univ_three]
        rwa [hmat] at hraw
      have hz (x : k) (hx : -x = x) : x = 0 :=
        (mul_eq_zero.mp (by rw [two_mul]; linear_combination -hx : (2 : k) * x = 0)).resolve_left h2
      have hP01 : X 0 0 = X 1 1 := by
        simpa [cycle3GL, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hP 1) 0
      have hP12 : X 1 1 = X 2 2 := by
        simpa [cycle3GL, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hP 2) 1
      have h0s (i j : Fin 3) := (congrFun (congrFun hD0 i) j).symm
      have h0 (i j : Fin 3) := congrFun (congrFun hD0 i) j
      have h1 (i j : Fin 3) := congrFun (congrFun hD1 i) j
      refine ⟨X 0 0, Matrix.ext fun i j ↦ ?_⟩
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, zero_ne_one, one_ne_zero, ↓reduceIte]
      · exact hz _ (by simpa [diagSign0GL, Matrix.mul_apply, Fin.sum_univ_three] using h0 0 1)
      · exact hz _ (by simpa [diagSign0GL, Matrix.mul_apply, Fin.sum_univ_three] using h0 0 2)
      · exact hz _ (by simpa [diagSign0GL, Matrix.mul_apply, Fin.sum_univ_three] using h0s 1 0)
      · exact hP01.symm
      · exact hz _ (by simpa [Matrix.mul_apply, Fin.sum_univ_three] using h1 1 2)
      · exact hz _ (by simpa [diagSign0GL, Matrix.mul_apply, Fin.sum_univ_three] using h0s 2 0)
      · exact hz _ (by simpa [Matrix.mul_apply, Fin.sum_univ_three] using (h1 2 1).symm)
      · exact (hP01.trans hP12).symm
  exact ⟨heven, polarizedCentralizerTrivial_of_hasScalarCentralizer_evenRep h2 heven
    ⟨FreeGroup.of 2, by simp [rank3PolarizedRep]⟩⟩

/-- **Closed `0`-Binder Rank-3 Polarized Realization Over `ℚ` and `ZMod 5`**. -/
theorem ground_rank3PolarizedRep_rat_and_modFive_schlessinger :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    PolarizedCentralizerTrivial (rank3PolarizedRep ℚ) ∧
      SatisfiesH4 (polarizedDeformationFunctor (Λ := ℚ) (rank3PolarizedRep ℚ)
        (CHTGroup.multiplier.comp (rank3PolarizedRep ℚ))) ∧
      PolarizedCentralizerTrivial (rank3PolarizedRep (ZMod 5)) ∧
      SatisfiesH4 (polarizedDeformationFunctor (Λ := ZMod 5) (rank3PolarizedRep (ZMod 5))
        (CHTGroup.multiplier.comp (rank3PolarizedRep (ZMod 5)))) ∧
      (Fintype.card (Fin 2) ^ 2 * Fintype.card (Fin 1) - 1 = 3 ∧
        Fintype.card (Fin 2) ^ 2 * Fintype.card (Fin 2) - 1 = 7 ∧
        Fintype.card (Fin 3) ^ 2 * Fintype.card (Fin 1) - 1 = 8 ∧
        Fintype.card (Fin 3) ^ 2 * Fintype.card (Fin 2) = 18) := by
  intro _
  have hQ :=
    (hasScalarCentralizer_and_polarizedCentralizerTrivial_rank3PolarizedRep ℚ two_ne_zero).2
  have h5 := (hasScalarCentralizer_and_polarizedCentralizerTrivial_rank3PolarizedRep (ZMod 5)
    (by decide)).2
  let _ : Fact ((Units.map (algebraMap ℚ ℚ).toMonoidHom).comp
      (CHTGroup.multiplier.comp (rank3PolarizedRep ℚ)) = _) := ⟨rfl⟩
  let _ : Fact ((Units.map (algebraMap (ZMod 5) (ZMod 5)).toMonoidHom).comp
      (CHTGroup.multiplier.comp (rank3PolarizedRep (ZMod 5))) = _) := ⟨rfl⟩
  exact ⟨hQ, satisfiesH4_polarizedDeformationFunctor_of_polarizedCentralizerTrivial (Λ := ℚ) _ hQ,
    h5, satisfiesH4_polarizedDeformationFunctor_of_polarizedCentralizerTrivial (Λ := ZMod 5) _ h5,
    ⟨by decide, by decide, by decide, by decide⟩⟩

/-- **Sharpness Counterexample #1 (Characteristic `2` Breaks Rank-3 Centralizer Rigidity)**. -/
theorem sharpness_charTwo_fails_polarizedCentralizerTrivial_rank3 :
    ¬ PolarizedCentralizerTrivial (rank3PolarizedRep (ZMod 2)) := fun htriv ↦
  (by decide : (1 : ZMod 2) ≠ 0) (congrFun (congrFun (htriv 1 fun γ ↦ by
    cases hp : (rank3PolarizedRep (ZMod 2) γ).parity
    · rw [chtAdjointAction_of_parity_false hp, Matrix.mul_one, Units.mul_inv]
    · rw [chtAdjointAction_of_parity_true hp, Matrix.transpose_one, Matrix.mul_one, Units.mul_inv]
      ext i j; fin_cases i <;> fin_cases j <;> decide) 0) 0)

/-- **Sharpness Counterexample #2 (Obstructed Polarized Lift Across `ZMod 4 → ZMod 2`)**. -/
theorem sharpness_not_exists_polarizedLift_zmodFour :
    let π : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
    ¬ ∃ r' : Multiplicative (ZMod 2) →* CHTGroup (Fin 1) (ZMod 4),
        (∀ γ, CHTGroup.map π (r' γ) = zmodTwoJRep (Fin 1) (ZMod 2) γ) ∧
        (∀ γ, CHTGroup.multiplier (r' γ) = 1) := by
  rintro π ⟨r', hr', hm'⟩; let γ₀ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hpar : (r' γ₀).parity = true := by
    simpa [γ₀, zmodTwoJRep_ofAdd_one] using congrArg CHTGroup.parity (hr' γ₀)
  have hmult : (r' γ₀).mult = -1 := neg_eq_iff_eq_neg.mp <| by
    simpa only [CHTGroup.multiplier_apply, hpar, ↓reduceIte] using hm' γ₀
  have hmul : (r' γ₀ * r' γ₀).mat = 1 := by
    rw [← map_mul, (by decide : γ₀ * γ₀ = 1), map_one, CHTGroup.one_mat]
  rw [CHTGroup.mul_mat, ite_eq_left hpar, hmult, ← mul_assoc,
    ← GeneralLinearGroup.scalar_commute, mul_assoc, (Units.ext <| Matrix.ext fun i j ↦ by
      fin_cases i; fin_cases j
      simpa [Matrix.mul_apply, val_glInvTranspose] using
        congrFun (congrFun (Units.mul_inv (r' γ₀).mat) 0) 0 :
      (r' γ₀).mat * glInvTranspose (Fin 1) (ZMod 4) (r' γ₀).mat = 1), mul_one] at hmul
  exact (by decide : (-1 : ZMod 4) ≠ 1) (by
    simpa [GeneralLinearGroup.coe_scalar] using
      congrArg (fun M : GeneralLinearGroup (Fin 1) (ZMod 4) ↦ M.val 0 0) hmul)

/-- **Sharpness Counterexample #3 (Dropping Odd Polarization Breaks Rank-3 Rigidity)**. -/
theorem sharpness_purelyEven_rank3_fails_polarizedCentralizerTrivial :
    ¬ PolarizedCentralizerTrivial (CHTGroup.ofGL.comp (evenRep (rank3PolarizedRep ℚ))) :=
  fun htriv ↦ one_ne_zero <| congrFun (congrFun (htriv 1 fun _ ↦ by
    rw [chtAdjointAction_of_parity_false rfl, MonoidHom.comp_apply, CHTGroup.ofGL_mat,
      Matrix.mul_one, Units.mul_inv]) 0) 0

end ConcreteRankThreeAndSharpness
end PaperLib.NumberTheory.GaloisDeformation.ThornePatching
