/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Analytification.HolomorphicSpace
public import PaperLib.AlgebraicGeometry.Cohomology.KollarBundleForm
public import PaperLib.AlgebraicGeometry.Cohomology.KollarDolbeault
public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Characterization
public import TauCeti.AlgebraicGeometry.Modules.Sections

import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Monoidal

/-!
# Compatible Trivializations and Pullback Isomorphisms for Algebraic Line Bundles

This module constructs the `𝒪_M`-module sheaf of holomorphic sections `Ω^0(H)` of a holomorphic
line bundle `H`, compatible algebraic/holomorphic trivializations along an analytification morphism
`ι : holomorphicLocallyRingedSpace E M ⟶ X.toLocallyRingedSpace`, and the natural pullback
isomorphism `ι^* ℱ ≅ Ω^0(H)`.

## Main declarations

* `HolomorphicLineBundleHom.tensor`, `HolomorphicLineBundleHom.tensorIdLeft`: tensor products of
  holomorphic line bundle morphisms.
* `holomorphicBundleFormSheafZeroModule`, `holomorphicBundleFormSheafZeroModuleMap`,
  `holomorphicBundleFormSheafZeroModuleToSheafIso`: `𝒪_M`-module sheaf `Ω^0(H)` and its
  abelian-sheaf isomorphism with `holomorphicBundleFormSheaf H 0`.
* `CompatibleTrivialization`, `CompatibleTrivialization.MatchesHom`, `pullbackIso`,
  `pullbackToSheafIso`, `pullbackIso_naturality`, `globalSection`, `tensor`: compatible
  trivializations, global-section analytification, and pullback isomorphism.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite TopologicalSpace Topology
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold TensorProduct TauCeti.ComplexManifold

namespace AlgebraicGeometry.Kollar

/-! ### Section 1: Tensor morphisms and the `𝒪_M`-module sheaf `Ω^0(H)` -/

section HolomorphicModuleSheaf

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

namespace HolomorphicLineBundleHom

/-- Tensor product of morphisms of holomorphic line bundles. -/
def tensor {L₁ L₁' L₂ L₂' : HolomorphicLineBundle E M}
    (φ₁ : HolomorphicLineBundleHom L₁ L₁') (φ₂ : HolomorphicLineBundleHom L₂ L₂') :
    HolomorphicLineBundleHom (L₁.tensor L₂) (L₁'.tensor L₂') where
  map p q x := φ₁.map p.1 q.1 x * φ₂.map p.2 q.2 x
  holomorphic p q := by
    have h1 : (L₁'.tensor L₂').cover p ⊓ (L₁.tensor L₂).cover q ≤
        L₁'.cover p.1 ⊓ L₁.cover q.1 := fun _ hx ↦ ⟨hx.1.1, hx.2.1⟩
    have h2 : (L₁'.tensor L₂').cover p ⊓ (L₁.tensor L₂).cover q ≤
        L₂'.cover p.2 ⊓ L₂.cover q.2 := fun _ hx ↦ ⟨hx.1.2, hx.2.2⟩
    exact ((φ₁.holomorphic p.1 q.1).comp (contMDiff_inclusion h1)).mul
      ((φ₂.holomorphic p.2 q.2).comp (contMDiff_inclusion h2))
  compat p p' q q' x hp hp' hq hq' := by
    have h1 := φ₁.compat p.1 p'.1 q.1 q'.1 x hp.1 hp'.1 hq.1 hq'.1
    have h2 := φ₂.compat p.2 p'.2 q.2 q'.2 x hp.2 hp'.2 hq.2 hq'.2
    change (φ₁.map p.1 q.1 x * φ₂.map p.2 q.2 x) *
        (L₁.cocycle q.1 q'.1 x * L₂.cocycle q.2 q'.2 x) =
      (L₁'.cocycle p.1 p'.1 x * L₂'.cocycle p.2 p'.2 x) *
        (φ₁.map p'.1 q'.1 x * φ₂.map p'.2 q'.2 x)
    linear_combination (φ₂.map p.2 q.2 x * L₂.cocycle q.2 q'.2 x) * h1 +
      (L₁'.cocycle p.1 p'.1 x * φ₁.map p'.1 q'.1 x) * h2

/-- Local matrix entry of a tensor product of holomorphic line bundle morphisms. -/
@[simp]
theorem tensor_map {L₁ L₁' L₂ L₂' : HolomorphicLineBundle E M}
    (φ₁ : HolomorphicLineBundleHom L₁ L₁') (φ₂ : HolomorphicLineBundleHom L₂ L₂')
    (p : L₁'.ι × L₂'.ι) (q : L₁.ι × L₂.ι) (x : M) :
    (tensor φ₁ φ₂).map p q x = φ₁.map p.1 q.1 x * φ₂.map p.2 q.2 x := by rfl

/-- Tensoring a holomorphic line bundle morphism on the left by the identity of `K`. -/
def tensorIdLeft (K : HolomorphicLineBundle E M) {L₁ L₂ : HolomorphicLineBundle E M}
    (φ : HolomorphicLineBundleHom L₁ L₂) :
    HolomorphicLineBundleHom (K.tensor L₁) (K.tensor L₂) := tensor (id K) φ

/-- Local matrix entry of `tensorIdLeft K φ`. -/
@[simp]
theorem tensorIdLeft_map (K : HolomorphicLineBundle E M) {L₁ L₂ : HolomorphicLineBundle E M}
    (φ : HolomorphicLineBundleHom L₁ L₂) (p : K.ι × L₂.ι) (q : K.ι × L₁.ι) (x : M) :
    (tensorIdLeft K φ).map p q x = K.cocycle p.1 q.1 x * φ.map p.2 q.2 x := by rfl

end HolomorphicLineBundleHom

section BundleFormModule

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Scalar multiplication of a holomorphic `H`-valued `0`-form on `W` by `f ∈ 𝒪_M(W)`. -/
def smulHolomorphicBundleForm (H : HolomorphicLineBundle E M) (W : (Opens (TopCat.of M))ᵒᵖ)
    (f : (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf.obj.obj W)
    (α : HolomorphicBundleForm H W.unop 0) : HolomorphicBundleForm H W.unop 0 :=
  have hfC : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ (f.1 : W.unop → ℂ) := f.2
  have hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (f.1 : W.unop → ℂ) := by
    simpa only [modelWithCornersSelf_restrictScalars] using hfC.restrictScalars ℝ
  ⟨⟨fun i ↦ smulSmoothTypeForm (fun y : (W.unop ⊓ H.cover i : Opens M) ↦ f.1 ⟨y.1, y.2.1⟩)
      (hfR.comp (contMDiff_inclusion inf_le_left)) (α.1.localForm i),
    fun i j x hx hi hj v ↦ by
      rw [smulSmoothTypeForm_apply, smulSmoothTypeForm_apply, α.1.compat i j x hx hi hj v]; ring⟩,
    holomorphicBundleForm_smul_holomorphic H f.1 hfC α⟩

omit [FiniteDimensional ℂ E] in
/-- Pointwise evaluation of `smulHolomorphicBundleForm`. -/
@[simp]
theorem smulHolomorphicBundleForm_apply (H : HolomorphicLineBundle E M)
    (W : (Opens (TopCat.of M))ᵒᵖ)
    (f : (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf.obj.obj W)
    (α : HolomorphicBundleForm H W.unop 0) (i : H.ι) (x : (W.unop ⊓ H.cover i : Opens M))
    (v : Fin (0 + 0) → E) :
    (((smulHolomorphicBundleForm H W f α).1.localForm i).1.1 x) v =
      f.1 ⟨x.1, x.2.1⟩ * ((α.1.localForm i).1.1 x) v := by
  dsimp only [smulHolomorphicBundleForm]; rw [smulSmoothTypeForm_apply]

/-- `𝒪_M(W)`-scalar action on `HolomorphicBundleForm H W.unop 0`. -/
instance instSMulRingHolomorphicBundleForm (H : HolomorphicLineBundle E M)
    (W : (Opens (TopCat.of M))ᵒᵖ) :
    SMul ((holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf.obj.obj W)
      (HolomorphicBundleForm H W.unop 0) := ⟨smulHolomorphicBundleForm H W⟩

/-- `𝒪_M(W)`-module structure on `HolomorphicBundleForm H W.unop 0`. -/
instance instModuleRingHolomorphicBundleForm (H : HolomorphicLineBundle E M)
    (W : (Opens (TopCat.of M))ᵒᵖ) :
    Module ((holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf.obj.obj W)
      (HolomorphicBundleForm H W.unop 0) where
  one_smul α := Subtype.ext <| BundleDolbeaultForm.ext fun i x v ↦
    (smulHolomorphicBundleForm_apply H W 1 α i x v).trans (one_mul _)
  mul_smul f g α := Subtype.ext <| BundleDolbeaultForm.ext fun i x v ↦
    (smulHolomorphicBundleForm_apply H W (f * g) α i x v).trans <| (mul_assoc _ _ _).trans <|
      (congrArg (f.1 ⟨x.1, x.2.1⟩ * ·)
        (smulHolomorphicBundleForm_apply H W g α i x v).symm).trans
        (smulHolomorphicBundleForm_apply H W f (g • α) i x v).symm
  smul_zero f := Subtype.ext <| BundleDolbeaultForm.ext fun i x v ↦
    (smulHolomorphicBundleForm_apply H W f 0 i x v).trans (mul_zero _)
  smul_add f α β := Subtype.ext <| BundleDolbeaultForm.ext fun i x v ↦
    (smulHolomorphicBundleForm_apply H W f (α + β) i x v).trans <| (mul_add _ _ _).trans
      (congrArg₂ (· + ·) (smulHolomorphicBundleForm_apply H W f α i x v).symm
        (smulHolomorphicBundleForm_apply H W f β i x v).symm)
  add_smul f g α := Subtype.ext <| BundleDolbeaultForm.ext fun i x v ↦
    (smulHolomorphicBundleForm_apply H W (f + g) α i x v).trans <| (add_mul _ _ _).trans
      (congrArg₂ (· + ·) (smulHolomorphicBundleForm_apply H W f α i x v).symm
        (smulHolomorphicBundleForm_apply H W g α i x v).symm)
  zero_smul α := Subtype.ext <| BundleDolbeaultForm.ext fun i x v ↦
    (smulHolomorphicBundleForm_apply H W 0 α i x v).trans (zero_mul _)

/-- Construct a holomorphic `H`-valued `(0, 0)`-form on `W` from compatible holomorphic local
representatives `sec i : (W ⊓ H.cover i) → ℂ`. -/
def holomorphicBundleFormZeroOfLocal (H : HolomorphicLineBundle E M) (W : Opens M)
    (sec : ∀ i : H.ι, C^∞⟮𝓘(ℂ, E), (W ⊓ H.cover i : Opens M); 𝓘(ℂ), ℂ⟯)
    (hcompat : ∀ i j (x : M) (hxW : x ∈ W) (hi : x ∈ H.cover i) (hj : x ∈ H.cover j),
      sec i ⟨x, hxW, hi⟩ = H.cocycle i j x * sec j ⟨x, hxW, hj⟩) :
    HolomorphicBundleForm H W 0 :=
  ⟨⟨fun i ↦ ⟨((kerDelBarZeroEquiv E (W ⊓ H.cover i : Opens M) ℂ).symm (sec i)).1,
      ((ofComplexManifold E _).mem_typeForms 0 0 _).mpr (SmoothForm.isOfType_zero_zero _ _)⟩,
    fun i j x hxW hi hj v ↦ by
      obtain rfl : v = 0 := funext fun k ↦ Fin.elim0 k
      change (((kerDelBarZeroEquiv E _ ℂ).symm (sec i)).1.1 ⟨x, hxW, hi⟩) 0 =
        H.cocycle i j x * (((kerDelBarZeroEquiv E _ ℂ).symm (sec j)).1.1 ⟨x, hxW, hj⟩) 0
      rw [coe_kerDelBarZeroEquiv_symm_apply, coe_kerDelBarZeroEquiv_symm_apply,
        RoughForm.ofFunction_apply, RoughForm.ofFunction_apply]
      exact hcompat i j x hxW hi hj⟩,
    LinearMap.mem_ker.mpr <| BundleDolbeaultForm.ext fun i x v ↦ by
      rw [BundleDolbeaultForm.delBarBundle_localForm, SmoothAlmostComplexStructure.coe_delBarType]
      have hker := LinearMap.mem_ker.mp
        ((kerDelBarZeroEquiv E (W ⊓ H.cover i : Opens M) ℂ).symm (sec i)).2
      change ((ofComplexManifold E _).delBar _).1 x v = 0; rw [hker]; rfl⟩

/-- Pointwise evaluation of `holomorphicBundleFormZeroOfLocal`. -/
@[simp]
theorem holomorphicBundleFormZeroOfLocal_apply (H : HolomorphicLineBundle E M) (W : Opens M)
    (sec : ∀ i : H.ι, C^∞⟮𝓘(ℂ, E), (W ⊓ H.cover i : Opens M); 𝓘(ℂ), ℂ⟯)
    (hcompat : ∀ i j (x : M) (hxW : x ∈ W) (hi : x ∈ H.cover i) (hj : x ∈ H.cover j),
      sec i ⟨x, hxW, hi⟩ = H.cocycle i j x * sec j ⟨x, hxW, hj⟩)
    (i : H.ι) (x : (W ⊓ H.cover i : Opens M)) (v : Fin (0 + 0) → E) :
    (((holomorphicBundleFormZeroOfLocal H W sec hcompat).1.localForm i).1.1 x) v = sec i x := by
  obtain rfl : v = 0 := funext fun k ↦ Fin.elim0 k
  change (((kerDelBarZeroEquiv E (W ⊓ H.cover i : Opens M) ℂ).symm (sec i)).1.1 x) 0 = sec i x
  rw [coe_kerDelBarZeroEquiv_symm_apply, RoughForm.ofFunction_apply]

/-- Extract the `i`-th holomorphic local coordinate of `α : HolomorphicBundleForm H W 0`. -/
def holomorphicBundleFormZeroCoord (H : HolomorphicLineBundle E M) (W : Opens M)
    (α : HolomorphicBundleForm H W 0) (i : H.ι) :
    (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf.obj.obj
      (op (W ⊓ H.cover i : Opens M)) :=
  kerDelBarZeroEquiv E (W ⊓ H.cover i : Opens M) ℂ
    ⟨(α.1.localForm i).1, LinearMap.mem_ker.mpr <| Subtype.ext <| funext fun x ↦
      ContinuousAlternatingMap.ext fun v ↦ by
        have hα := congrArg (fun β : BundleDolbeaultForm H W 0 1 ↦
          (β.localForm i).1.1 x v) (LinearMap.mem_ker.mp α.2)
        rwa [BundleDolbeaultForm.delBarBundle_localForm,
          SmoothAlmostComplexStructure.coe_delBarType] at hα⟩

/-- Pointwise evaluation of `holomorphicBundleFormZeroCoord`. -/
@[simp]
theorem holomorphicBundleFormZeroCoord_apply (H : HolomorphicLineBundle E M) (W : Opens M)
    (α : HolomorphicBundleForm H W 0) (i : H.ι) (x : (W ⊓ H.cover i : Opens M)) :
    (holomorphicBundleFormZeroCoord H W α i).1 x = (α.1.localForm i).1.1 x 0 :=
  kerDelBarZeroEquiv_apply _ x

/-- **The `𝒪_M`-module sheaf `Ω^0(H)`**: `holomorphicBundleFormSheaf H 0` as a sheaf of
`𝒪_M`-modules over `holomorphicLocallyRingedSpace E M`. -/
@[expose]
def holomorphicBundleFormSheafZeroModule (H : HolomorphicLineBundle E M) :
    SheafOfModules.{0} (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf where
  val :=
    { obj W := ModuleCat.of _ (HolomorphicBundleForm H W.unop 0)
      map {U V} h := ModuleCat.ofHom
        (Y := (ModuleCat.restrictScalars
          ((holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf.obj.map h).hom).obj
          (ModuleCat.of _ (HolomorphicBundleForm H V.unop 0)))
        { toFun := holomorphicBundleFormRestrict H h.unop.le 0
          map_add' := map_add (holomorphicBundleFormRestrict H h.unop.le 0)
          map_smul' f α := Subtype.ext <| BundleDolbeaultForm.ext fun i x v ↦
            (BundleDolbeaultForm.restrict_apply h.unop.le (f • α).1 i x v).trans <|
              (smulHolomorphicBundleForm_apply H U f α i ⟨x.1, h.unop.le x.2.1, x.2.2⟩ v).trans <|
                (congrArg (f.1 ⟨x.1, h.unop.le x.2.1⟩ * ·)
                  (BundleDolbeaultForm.restrict_apply h.unop.le α.1 i x v).symm).trans
                  (smulHolomorphicBundleForm_apply H V
                    ((holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf.obj.map h f)
                    (holomorphicBundleFormRestrict H h.unop.le 0 α) i x v).symm }
      map_id _ := ModuleCat.hom_ext <| LinearMap.ext fun α ↦
        Subtype.ext (BundleDolbeaultForm.restrict_refl α.1)
      map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun α ↦
        Subtype.ext (BundleDolbeaultForm.restrict_comp g.unop.le f.unop.le α.1).symm }
  isSheaf :=
    (Presheaf.isSheaf_of_iso_iff (NatIso.ofComponents
      (G := ((sheafCompose (Opens.grothendieckTopology (TopCat.of M))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
        (holomorphicBundleFormSheaf H 0)).obj)
      (fun _ ↦ Iso.refl _) (fun _ ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ rfl))).mpr
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of M))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
        (holomorphicBundleFormSheaf H 0)).property

private def mapZeroForm {H₁ H₂ : HolomorphicLineBundle E M}
    (φ : HolomorphicLineBundleHom H₁ H₂) (W : Opens M)
    (α : HolomorphicBundleForm H₁ W 0) : HolomorphicBundleForm H₂ W 0 :=
  ⟨BundleDolbeaultForm.mapHom φ W 0 0 α.1, by
    rw [LinearMap.mem_ker, BundleDolbeaultForm.delBarBundle_mapHom,
      LinearMap.mem_ker.mp α.2, map_zero]⟩

omit [FiniteDimensional ℂ E] in
private lemma mapZeroForm_smul {H₁ H₂ : HolomorphicLineBundle E M}
    (φ : HolomorphicLineBundleHom H₁ H₂) (W : (Opens (TopCat.of M))ᵒᵖ)
    (f : (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf.obj.obj W)
    (α : HolomorphicBundleForm H₁ W.unop 0) :
    mapZeroForm φ W.unop (f • α) = f • mapZeroForm φ W.unop α :=
  Subtype.ext <| BundleDolbeaultForm.ext fun j x v ↦ by
    obtain ⟨i, hi⟩ := H₁.exists_mem_cover x.1
    exact (BundleDolbeaultForm.mapHom_apply_of_mem φ W.unop 0 0 (f • α).1 j i x hi v).trans <|
      (congrArg (φ.map j i x.1 * ·)
        (smulHolomorphicBundleForm_apply H₁ W f α i ⟨x.1, x.2.1, hi⟩ v)).trans <|
      (mul_left_comm (φ.map j i x.1) (f.1 ⟨x.1, x.2.1⟩) _).trans <|
      (congrArg (f.1 ⟨x.1, x.2.1⟩ * ·)
        (BundleDolbeaultForm.mapHom_apply_of_mem φ W.unop 0 0 α.1 j i x hi v).symm).trans
        (smulHolomorphicBundleForm_apply H₂ W f (mapZeroForm φ W.unop α) j x v).symm

/-- Morphism of `𝒪_M`-module sheaves `Ω^0(H₁) ⟶ Ω^0(H₂)` induced by `φ`. -/
def holomorphicBundleFormSheafZeroModuleMap {H₁ H₂ : HolomorphicLineBundle E M}
    (φ : HolomorphicLineBundleHom H₁ H₂) :
    holomorphicBundleFormSheafZeroModule H₁ ⟶ holomorphicBundleFormSheafZeroModule H₂ where
  val :=
    { app W := ModuleCat.ofHom
        { toFun := mapZeroForm φ W.unop
          map_add' α β :=
            Subtype.ext (map_add (BundleDolbeaultForm.mapHom φ W.unop 0 0) α.1 β.1)
          map_smul' := mapZeroForm_smul φ W }
      naturality {_ _} h := ModuleCat.hom_ext <| LinearMap.ext fun α ↦
        Subtype.ext (BundleDolbeaultForm.restrict_mapHom φ h.unop.le 0 0 α.1).symm }

/-- Canonical identification of the underlying abelian sheaf of
`holomorphicBundleFormSheafZeroModule H` with that of `holomorphicBundleFormSheaf H 0`. -/
def holomorphicBundleFormSheafZeroModuleToSheafIso (H : HolomorphicLineBundle E M) :
    (SheafOfModules.toSheaf (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf).obj
        (holomorphicBundleFormSheafZeroModule H) ≅
      (sheafCompose (Opens.grothendieckTopology (TopCat.of M))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj (holomorphicBundleFormSheaf H 0) :=
  let e : ((SheafOfModules.toSheaf
      (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf).obj
        (holomorphicBundleFormSheafZeroModule H)).obj ≅
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of M))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
        (holomorphicBundleFormSheaf H 0)).obj :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun _ ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦ rfl)
  { hom := ⟨e.hom⟩, inv := ⟨e.inv⟩,
    hom_inv_id := Sheaf.hom_ext e.hom_inv_id, inv_hom_id := Sheaf.hom_ext e.inv_hom_id }

omit [FiniteDimensional ℂ E] in
/-- Naturality of `holomorphicBundleFormSheafZeroModuleToSheafIso` under `φ`. -/
theorem holomorphicBundleFormSheafZeroModuleToSheafIso_naturality
    {H₁ H₂ : HolomorphicLineBundle E M} (φ : HolomorphicLineBundleHom H₁ H₂) :
    (SheafOfModules.toSheaf (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf).map
          (holomorphicBundleFormSheafZeroModuleMap φ) ≫
        (holomorphicBundleFormSheafZeroModuleToSheafIso H₂).hom =
      (holomorphicBundleFormSheafZeroModuleToSheafIso H₁).hom ≫
        (sheafCompose (Opens.grothendieckTopology (TopCat.of M))
          (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map
          (holomorphicBundleFormSheafMap φ 0) := by
  apply Sheaf.hom_ext; ext W α; rfl

end BundleFormModule

end HolomorphicModuleSheaf

/-! ### Section 2: Compatible algebraic/holomorphic trivializations and pullback isomorphism -/

section CompatibleTrivializations

variable {X : Scheme.{0}} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Compatible algebraic and holomorphic local trivializations of an `𝒪_X`-module `ℱ` and a
holomorphic line bundle `H` along `ι`. -/
structure CompatibleTrivialization
    (ι : holomorphicLocallyRingedSpace E M ⟶ X.toLocallyRingedSpace)
    (ℱ : X.Modules) (H : HolomorphicLineBundle E M) where
  /-- Algebraic trivializing opens `U_i ⊆ X` corresponding to `H.cover i`. -/
  openX : H.ι → X.Opens
  /-- Each analytic trivializing open is the preimage `ι⁻¹(U_i)`. -/
  cover_eq : ∀ i, H.cover i = (Opens.map ι.base).obj (openX i)
  /-- Algebraic local basis section on `U_i`. -/
  gen : ∀ i, Γ(ℱ, openX i)
  /-- Algebraic local coordinate map `Γ(ℱ, W) →ₗ[Γ(X, W)] Γ(X, W)` for `W ≤ U_i`. -/
  coord : ∀ (i : H.ι) {W : X.Opens}, W ≤ openX i → Γ(ℱ, W) →ₗ[Γ(X, W)] Γ(X, W)
  /-- Every section on `W ≤ U_i` equals its coordinate times the restricted basis section. -/
  eq_coord_smul : ∀ (i : H.ι) {W : X.Opens} (h : W ≤ openX i) (s : Γ(ℱ, W)),
    s = coord i h s • ℱ.presheaf.map (homOfLE h).op (gen i)
  /-- Local coordinates commute with restriction to smaller open subsets. -/
  coord_map : ∀ (i : H.ι) {W' W : X.Opens} (h' : W' ≤ W) (h : W ≤ openX i) (s : Γ(ℱ, W)),
    coord i (h'.trans h) (ℱ.presheaf.map (homOfLE h').op s) =
      X.presheaf.map (homOfLE h').op (coord i h s)
  /-- The basis section has coordinate `1` on `U_i`. -/
  coord_gen_self : ∀ i, coord i le_rfl (gen i) = 1
  /-- The holomorphic transition cocycle `H.cocycle i j` agrees with the pullback along `ι` of
  the algebraic transition coordinate expressing `gen j` in terms of `gen i`. -/
  cocycle_eq : ∀ (i j : H.ι) (x : M) (hi : x ∈ H.cover i) (hj : x ∈ H.cover j),
    H.cocycle i j x =
      (ι.c.app (op (openX i ⊓ openX j))
        (coord i inf_le_left (ℱ.presheaf.map (homOfLE inf_le_right).op (gen j))))
        ⟨x, (by rwa [cover_eq i] at hi), (by rwa [cover_eq j] at hj)⟩

/-- Naturality of `ι.c` evaluated pointwise on an open inclusion `V ≤ U`. -/
lemma c_app_map_apply {ι : holomorphicLocallyRingedSpace E M ⟶ X.toLocallyRingedSpace}
    {U V : X.Opens} (hVU : V ≤ U) (r : Γ(X, U)) (x : (Opens.map ι.base).obj V) :
    (ι.c.app (op V) (X.presheaf.map (homOfLE hVU).op r)) x = (ι.c.app (op U) r) ⟨x.1, hVU x.2⟩ :=
  congrArg (fun f : (holomorphicLocallyRingedSpace E M).presheaf.obj
      (op ((Opens.map ι.base).obj V)) ↦ f.1 x)
    (ConcreteCategory.congr_hom (ι.c.naturality (homOfLE hVU).op) r)

private lemma modMap_comp_apply {ℱ : X.Modules} {A B C : X.Opens} (h1 : C ≤ B) (h2 : B ≤ A)
    (s : Γ(ℱ, A)) :
    ℱ.presheaf.map (homOfLE h1).op (ℱ.presheaf.map (homOfLE h2).op s) =
      ℱ.presheaf.map (homOfLE (h1.trans h2)).op s := by
  rw [← ConcreteCategory.comp_apply, ← ℱ.presheaf.map_comp]; rfl

namespace CompatibleTrivialization

section Basic

variable {ι : holomorphicLocallyRingedSpace E M ⟶ X.toLocallyRingedSpace}
  {ℱ : X.Modules} {H : HolomorphicLineBundle E M} (T : CompatibleTrivialization ι ℱ H)

/-- Membership in `H.cover i` transfers to membership of `ι.base x` in `T.openX i`. -/
theorem mem_openX (i : H.ι) {x : M} (hi : x ∈ H.cover i) : ι.base x ∈ T.openX i := by
  rwa [T.cover_eq i] at hi

/-- Membership in `H.cover i` is equivalent to membership of `ι.base x` in `T.openX i`. -/
theorem mem_cover_iff (i : H.ι) {x : M} : x ∈ H.cover i ↔ ι.base x ∈ T.openX i := by
  rw [T.cover_eq i]; rfl

/-- The algebraic transition cocycle `g_{ij} ∈ Γ(X, U_i ⊓ U_j)`. -/
@[expose] def algCocycle (i j : H.ι) : Γ(X, T.openX i ⊓ T.openX j) :=
  T.coord i inf_le_left (ℱ.presheaf.map (homOfLE inf_le_right).op (T.gen j))

/-- The restricted basis section has coordinate `1` on every `W ≤ U_i`. -/
@[simp]
theorem coord_map_gen (i : H.ι) {W : X.Opens} (h : W ≤ T.openX i) :
    T.coord i h (ℱ.presheaf.map (homOfLE h).op (T.gen i)) = 1 := by
  rw [T.coord_map i h le_rfl (T.gen i), T.coord_gen_self i, map_one]

/-- The coordinate of `r • (gen i)|_W` is `r`. -/
theorem coord_smul_map_gen (i : H.ι) {W : X.Opens} (h : W ≤ T.openX i) (r : Γ(X, W)) :
    T.coord i h (r • ℱ.presheaf.map (homOfLE h).op (T.gen i)) = r := by
  rw [(T.coord i h).map_smul, T.coord_map_gen i h, smul_eq_mul, mul_one]

/-- Overlap transformation of algebraic coordinates: `c_i(s) = g_{ij}|_W * c_j(s)`. -/
theorem coord_compat (i j : H.ι) {W : X.Opens} (hi : W ≤ T.openX i) (hj : W ≤ T.openX j)
    (s : Γ(ℱ, W)) :
    T.coord i hi s =
      X.presheaf.map (homOfLE (le_inf hi hj)).op (T.algCocycle i j) * T.coord j hj s := by
  have hgen := congrArg (ℱ.presheaf.map (homOfLE (le_inf hi hj)).op)
    (T.eq_coord_smul i inf_le_left (ℱ.presheaf.map (homOfLE inf_le_right).op (T.gen j)))
  rw [ℱ.map_smul, modMap_comp_apply, modMap_comp_apply] at hgen
  conv_lhs => rw [T.eq_coord_smul j hj s, hgen, smul_smul, mul_comm]
  exact T.coord_smul_map_gen i hi _

/-- Pointwise restriction naturality of `ι.c` applied to a trivialization coordinate `T.coord`. -/
lemma c_app_coord_map (i : H.ι) {W U : X.Opens} (hWU : W ≤ U) (hU : U ≤ T.openX i)
    (s : Γ(ℱ, U)) (x : (Opens.map ι.base).obj W) :
    (ι.c.app (op U) (T.coord i hU s)) ⟨x.1, hWU x.2⟩ =
      (ι.c.app (op W) (T.coord i (hWU.trans hU) (ℱ.presheaf.map (homOfLE hWU).op s))) x := by
  rw [← c_app_map_apply hWU _ x, ← T.coord_map i hWU hU s]

/-- Pulled-back holomorphic local coordinate of `s : Γ(ℱ, U)` on `ι⁻¹(U) ⊓ H.cover i`. -/
def pulledBackCoord (U : X.Opens) (s : Γ(ℱ, U)) (i : H.ι) :
    C^∞⟮𝓘(ℂ, E), ((Opens.map ι.base).obj U ⊓ H.cover i : Opens M); 𝓘(ℂ), ℂ⟯ :=
  let eU : ((Opens.map ι.base).obj U ⊓ H.cover i : Opens M) ≤
      (Opens.map ι.base).obj (U ⊓ T.openX i) := fun _ hx ↦ ⟨hx.1, T.mem_openX i hx.2⟩
  let f : C^∞⟮𝓘(ℂ, E), ((Opens.map ι.base).obj (U ⊓ T.openX i) : Opens M); 𝓘(ℂ), ℂ⟯ :=
    ι.c.app (op (U ⊓ T.openX i))
      (T.coord i inf_le_right (ℱ.presheaf.map (homOfLE inf_le_left).op s))
  ⟨fun x ↦ f ⟨x.1, eU x.2⟩, f.contMDiff.comp (contMDiff_inclusion eU)⟩

/-- Overlap compatibility of `T.pulledBackCoord U s`. -/
theorem pulledBackCoord_compat (U : X.Opens) (s : Γ(ℱ, U)) (i j : H.ι) (x : M)
    (hxU : x ∈ (Opens.map ι.base).obj U) (hi : x ∈ H.cover i) (hj : x ∈ H.cover j) :
    T.pulledBackCoord U s i ⟨x, hxU, hi⟩ =
      H.cocycle i j x * T.pulledBackCoord U s j ⟨x, hxU, hj⟩ := by
  let W : X.Opens := U ⊓ (T.openX i ⊓ T.openX j)
  have hWi : W ≤ U ⊓ T.openX i := fun _ hy ↦ ⟨hy.1, hy.2.1⟩
  have hWj : W ≤ U ⊓ T.openX j := fun _ hy ↦ ⟨hy.1, hy.2.2⟩
  have hxW : x ∈ (Opens.map ι.base).obj W := ⟨hxU, T.mem_openX i hi, T.mem_openX j hj⟩
  have hL := (T.c_app_coord_map i hWi inf_le_right _ ⟨x, hxW⟩).trans <|
    congrArg (fun m ↦ (ι.c.app (op W) (T.coord i (hWi.trans inf_le_right) m)) ⟨x, hxW⟩)
      (modMap_comp_apply hWi inf_le_left s)
  have hR := (T.c_app_coord_map j hWj inf_le_right _ ⟨x, hxW⟩).trans <|
    congrArg (fun m ↦ (ι.c.app (op W) (T.coord j (hWj.trans inf_le_right) m)) ⟨x, hxW⟩)
      (modMap_comp_apply hWj inf_le_left s)
  have hg : H.cocycle i j x =
      (ι.c.app (op W) (X.presheaf.map (homOfLE inf_le_right).op (T.algCocycle i j))) ⟨x, hxW⟩ := by
    rw [T.cocycle_eq i j x hi hj, c_app_map_apply inf_le_right _ ⟨x, hxW⟩]; rfl
  change (ι.c.app (op (U ⊓ T.openX i)) _) _ = _ * (ι.c.app (op (U ⊓ T.openX j)) _) _
  rw [hL, hR, hg, T.coord_compat i j (hWi.trans inf_le_right) (hWj.trans inf_le_right)
    (ℱ.presheaf.map (homOfLE inf_le_left).op s), map_mul]; rfl

/-- Analytification of global sections `Γ(ℱ, ⊤) →+ HolomorphicSection H` via `T`. -/
def globalSection : Γ(ℱ, ⊤) →+ HolomorphicSection H where
  toFun s :=
    ⟨fun i x ↦ (ι.c.app (op (T.openX i))
        (T.coord i le_rfl (ℱ.presheaf.map (T.openX i).leTop.op s))) ⟨x.1, T.mem_openX i x.2⟩,
      fun i ↦ ContMDiff.comp (ι.c.app (op (T.openX i))
          (T.coord i le_rfl (ℱ.presheaf.map (T.openX i).leTop.op s))).2
        (contMDiff_inclusion fun _ hx ↦ T.mem_openX i hx),
      fun i j x hi hj ↦ by
        have heq (k : H.ι) (hk : x ∈ H.cover k) :
            (ι.c.app (op (T.openX k)) (T.coord k le_rfl (ℱ.presheaf.map (T.openX k).leTop.op s)))
              ⟨x, T.mem_openX k hk⟩ = T.pulledBackCoord ⊤ s k ⟨x, trivial, hk⟩ :=
          ((T.c_app_coord_map k (le_inf le_top le_rfl) inf_le_right _ ⟨x, T.mem_openX k hk⟩).trans
            (congrArg (fun m ↦ (ι.c.app (op (T.openX k)) (T.coord k le_rfl m))
              ⟨x, T.mem_openX k hk⟩) (modMap_comp_apply (le_inf le_top le_rfl) inf_le_left s))).symm
        exact (heq i hi).trans ((T.pulledBackCoord_compat ⊤ s i j x trivial hi hj).trans
          (congrArg (H.cocycle i j x * ·) (heq j hj).symm))⟩
  map_zero' := Subtype.ext <| funext fun i ↦ funext fun x ↦ by
    change (ι.c.app (op (T.openX i)) (T.coord i le_rfl
      (ℱ.presheaf.map (T.openX i).leTop.op 0))) _ = 0
    rw [map_zero, map_zero, map_zero]; rfl
  map_add' s t := Subtype.ext <| funext fun i ↦ funext fun x ↦ by
    change (ι.c.app (op (T.openX i)) (T.coord i le_rfl
      (ℱ.presheaf.map (T.openX i).leTop.op (s + t)))) ⟨x.1, T.mem_openX i x.2⟩ = _ + _
    rw [map_add, map_add, map_add]; rfl

/-- Pointwise evaluation of `T.globalSection s` on `H.cover i`. -/
@[simp]
theorem globalSection_sec (s : Γ(ℱ, ⊤)) (i : H.ι) (x : H.cover i) :
    (T.globalSection s).sec i x =
      (ι.c.app (op (T.openX i)) (T.coord i le_rfl (ℱ.presheaf.map (T.openX i).leTop.op s)))
        ⟨x.1, T.mem_openX i x.2⟩ := by rfl

/-- Every basis section `T.gen i` on an invertible sheaf `ℱ` has nonvanishing locus `T.openX i`. -/
theorem nonvanishingLocus_gen [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X ℱ]
    (i : H.ι) : ℱ.nonvanishingLocus (T.gen i) = T.openX i := by
  refine le_antisymm (ℱ.nonvanishingLocus_le (T.gen i))
    ((Scheme.Modules.le_nonvanishingLocus_iff (T.gen i) (𝟙 (T.openX i))).mpr fun W j ↦ ?_)
  change Function.Bijective (fun r : Γ(X, W) ↦ r • ℱ.presheaf.map (homOfLE j.le).op (T.gen i))
  exact ⟨fun r₁ r₂ hr ↦ by
      have h := congrArg (T.coord i j.le) hr; rwa [T.coord_smul_map_gen, T.coord_smul_map_gen] at h,
    fun m ↦ ⟨T.coord i j.le m, (T.eq_coord_smul i j.le m).symm⟩⟩

/-- On an invertible sheaf `ℱ`, `T.globalSection s` is nonzero at `x ∈ H.cover i` iff
`ι.base x ∈ ℱ.nonvanishingLocus s`. -/
theorem globalSection_sec_ne_zero_iff
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X ℱ]
    (s : Γ(ℱ, ⊤)) (i : H.ι) (x : H.cover i) :
    (T.globalSection s).sec i x ≠ 0 ↔ ι.base x.1 ∈ ℱ.nonvanishingLocus s := by
  rw [T.globalSection_sec]
  set a : Γ(X, T.openX i) := T.coord i le_rfl (ℱ.presheaf.map (T.openX i).leTop.op s)
  have hxU : ι.base x.1 ∈ T.openX i := T.mem_openX i x.2
  have ha_nv : ℱ.nonvanishingLocus (ℱ.presheaf.map (T.openX i).leTop.op s) = X.basicOpen a := by
    have hs_eq : ℱ.presheaf.map (T.openX i).leTop.op s = a • T.gen i := by
      have h := T.eq_coord_smul i le_rfl (ℱ.presheaf.map (T.openX i).leTop.op s)
      rwa [show homOfLE (le_refl (T.openX i)) = 𝟙 (T.openX i) from rfl, op_id,
        ℱ.presheaf.map_id, ConcreteCategory.id_apply] at h
    rw [hs_eq, Scheme.Modules.nonvanishingLocus_smul, T.nonvanishingLocus_gen i,
      inf_eq_left.mpr (X.basicOpen_le a)]
  have hmem : ι.base x.1 ∈ ℱ.nonvanishingLocus s ↔
      IsUnit (X.presheaf.germ (T.openX i) (ι.base x.1) hxU a) := by
    rw [← X.mem_basicOpen a (ι.base x.1) hxU, ← ha_nv, Scheme.Modules.nonvanishingLocus_map]
    exact ⟨fun hs ↦ ⟨hxU, hs⟩, fun ⟨_, hs⟩ ↦ hs⟩
  rw [hmem, ← isUnit_map_iff (ι.stalkMap x.1).hom, LocallyRingedSpace.stalkMap_germ_apply,
    smoothSheafCommRing.isUnit_stalk_iff (IM := 𝓘(ℂ, E)) (M := M) (𝕜 := ℂ) (x := x.1),
    RingHom.mem_ker]
  have hxM : x.1 ∈ (Opens.map ι.base).obj (T.openX i) := hxU
  let fa : (smoothSheafCommRing 𝓘(ℂ, E) 𝓘(ℂ) M ℂ).presheaf.obj
      (op ((Opens.map ι.base).obj (T.openX i))) := ι.c.app (op (T.openX i)) a
  change fa.1 ⟨x.1, hxM⟩ ≠ 0 ↔ ¬ smoothSheafCommRing.eval 𝓘(ℂ, E) 𝓘(ℂ) M ℂ x.1
    ((smoothSheafCommRing 𝓘(ℂ, E) 𝓘(ℂ) M ℂ).presheaf.germ _ x.1 hxM fa) = 0
  rw [smoothSheafCommRing.eval_germ]

end Basic

section Constructors

variable {ι : holomorphicLocallyRingedSpace E M ⟶ X.toLocallyRingedSpace}

/-- Construct a `CompatibleTrivialization` from nowhere-vanishing local basis sections `gen i`
matching the transition cocycle of `H`. -/
@[expose] def ofNowhereVanishing {ℱ : X.Modules} {H : HolomorphicLineBundle E M}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X ℱ]
    (openX : H.ι → X.Opens) (cover_eq : ∀ i, H.cover i = (Opens.map ι.base).obj (openX i))
    (gen : ∀ i, Γ(ℱ, openX i)) (hgen : ∀ i, ℱ.nonvanishingLocus (gen i) = openX i)
    (gAlg : ∀ i j, Γ(X, openX i ⊓ openX j))
    (hrel : ∀ i j, ℱ.presheaf.map (homOfLE inf_le_right).op (gen j) =
      gAlg i j • ℱ.presheaf.map (homOfLE inf_le_left).op (gen i))
    (hcocycle : ∀ (i j : H.ι) (x : M) (hi : x ∈ H.cover i) (hj : x ∈ H.cover j),
      H.cocycle i j x =
        (ι.c.app (op (openX i ⊓ openX j)) (gAlg i j))
          ⟨x, (by rwa [cover_eq i] at hi), (by rwa [cover_eq j] at hj)⟩) :
    CompatibleTrivialization ι ℱ H := by
  let eqv (i : H.ι) {W : X.Opens} (h : W ≤ openX i) : Γ(X, W) ≃ₗ[Γ(X, W)] Γ(ℱ, W) :=
    LinearEquiv.ofBijective
      { toFun r := r • ℱ.presheaf.map (homOfLE h).op (gen i)
        map_add' _ _ := add_smul _ _ _
        map_smul' _ _ := mul_smul _ _ _ }
      ((Scheme.Modules.le_nonvanishingLocus_iff (gen i) (𝟙 (openX i))).mp
        (hgen i).ge W (homOfLE h))
  refine
    { openX := openX, cover_eq := cover_eq, gen := gen
      coord := fun i {_} h ↦ (eqv i h).symm.toLinearMap
      eq_coord_smul := fun i {_} h s ↦ ((eqv i h).apply_symm_apply s).symm
      coord_map := fun i {_ _} h' h s ↦ (eqv i (h'.trans h)).injective <| by
        rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
        change ℱ.presheaf.map (homOfLE h').op s = _
        conv_lhs => rw [((eqv i h).apply_symm_apply s).symm]
        change ℱ.presheaf.map (homOfLE h').op
          ((eqv i h).symm s • ℱ.presheaf.map (homOfLE h).op (gen i)) = _
        rw [ℱ.map_smul, ← ConcreteCategory.comp_apply, ← ℱ.presheaf.map_comp]; rfl
      coord_gen_self := fun i ↦ (eqv i le_rfl).injective <| by
        rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
        change gen i = (1 : Γ(X, openX i)) • ℱ.presheaf.map (𝟙 (openX i)).op (gen i)
        rw [op_id, ℱ.presheaf.map_id, ConcreteCategory.id_apply, one_smul]
      cocycle_eq := fun i j x hi hj ↦ by
        have hg : (eqv i inf_le_left).symm (ℱ.presheaf.map (homOfLE inf_le_right).op (gen j)) =
            gAlg i j := (eqv i inf_le_left).injective <| by
          rw [LinearEquiv.apply_symm_apply]; exact hrel i j
        rw [LinearEquiv.coe_toLinearMap, hg]; exact hcocycle i j x hi hj }

/-- Scalar bilinearity of `LaxMonoidal.μ` for `Scheme.Modules.sectionsFunctor W`. -/
lemma sectionsFunctor_μ_smul_tmul {ℱ₁ ℱ₂ : X.Modules} (W : X.Opens)
    (r1 r2 : Γ(X, W)) (m1 : Γ(ℱ₁, W)) (m2 : Γ(ℱ₂, W)) :
    Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) ℱ₁ ℱ₂
      ((r1 • m1) ⊗ₜ[Γ(X, W)] (r2 • m2)) =
    (r1 * r2) • Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) ℱ₁ ℱ₂ (m1 ⊗ₜ m2) := by
  have h : (r1 • m1) ⊗ₜ[Γ(X, W)] (r2 • m2) = (r1 * r2) • (m1 ⊗ₜ m2) := by
    rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  exact (congrArg (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) ℱ₁ ℱ₂) h).trans
    (map_smul _ (r1 * r2) _)

/-- Expressing the restricted generator `T.gen j` on `W ≤ U_i ⊓ U_j` in terms of `T.gen i`. -/
lemma res_gen_eq_algCocycle_smul {ι : holomorphicLocallyRingedSpace E M ⟶
    X.toLocallyRingedSpace} {ℱ : X.Modules} {H : HolomorphicLineBundle E M}
    (T : CompatibleTrivialization ι ℱ H) (i j : H.ι) {W : X.Opens}
    (h : W ≤ T.openX i ⊓ T.openX j) :
    ℱ.presheaf.map (homOfLE (h.trans inf_le_right)).op (T.gen j) =
      X.presheaf.map (homOfLE h).op (T.algCocycle i j) •
        ℱ.presheaf.map (homOfLE (h.trans inf_le_left)).op (T.gen i) := by
  have h0 := (congrArg (ℱ.presheaf.map (homOfLE h).op) (T.eq_coord_smul i inf_le_left
    (ℱ.presheaf.map (homOfLE inf_le_right).op (T.gen j)))).trans (ℱ.map_smul _ _ _)
  rw [modMap_comp_apply, modMap_comp_apply] at h0; exact h0

/-- Tensor product of two compatible trivializations on invertible sheaves `ℱ₁, ℱ₂`. -/
@[expose] def tensor {ℱ₁ ℱ₂ : X.Modules} {H₁ H₂ : HolomorphicLineBundle E M}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X ℱ₁]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X ℱ₂]
    (T₁ : CompatibleTrivialization ι ℱ₁ H₁) (T₂ : CompatibleTrivialization ι ℱ₂ H₂) :
    CompatibleTrivialization ι (ℱ₁ ⊗ ℱ₂) (H₁.tensor H₂) := by
  have _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (ℱ₁ ⊗ ℱ₂) :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso
      (InvertibleSheaf.tensorProductObjIso ⟨ℱ₁, inferInstance⟩ ⟨ℱ₂, inferInstance⟩)
      (InvertibleSheaf.tensorProduct ⟨ℱ₁, inferInstance⟩ ⟨ℱ₂, inferInstance⟩).2
  let openX : H₁.ι × H₂.ι → X.Opens := fun p ↦ T₁.openX p.1 ⊓ T₂.openX p.2
  let h1 (p q : H₁.ι × H₂.ι) : openX p ⊓ openX q ≤ T₁.openX p.1 ⊓ T₁.openX q.1 :=
    fun _ hy ↦ ⟨hy.1.1, hy.2.1⟩
  let h2 (p q : H₁.ι × H₂.ι) : openX p ⊓ openX q ≤ T₂.openX p.2 ⊓ T₂.openX q.2 :=
    fun _ hy ↦ ⟨hy.1.2, hy.2.2⟩
  refine ofNowhereVanishing (H := H₁.tensor H₂) openX
    (fun p ↦ by change H₁.cover p.1 ⊓ H₂.cover p.2 = _; rw [T₁.cover_eq, T₂.cover_eq]; rfl)
    (fun p ↦ Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (openX p)) ℱ₁ ℱ₂
      (ℱ₁.presheaf.map (homOfLE inf_le_left).op (T₁.gen p.1) ⊗ₜ
        ℱ₂.presheaf.map (homOfLE inf_le_right).op (T₂.gen p.2)))
    (fun p ↦ by
      rw [Scheme.Modules.nonvanishingLocus_sectionsFunctor_μ_tmul,
        Scheme.Modules.nonvanishingLocus_map, Scheme.Modules.nonvanishingLocus_map,
        T₁.nonvanishingLocus_gen, T₂.nonvanishingLocus_gen,
        inf_eq_left.mpr inf_le_left, inf_eq_left.mpr inf_le_right, inf_idem])
    (fun p q ↦ X.presheaf.map (homOfLE (h1 p q)).op (T₁.algCocycle p.1 q.1) *
      X.presheaf.map (homOfLE (h2 p q)).op (T₂.algCocycle p.2 q.2))
    (fun ⟨p1, p2⟩ ⟨q1, q2⟩ ↦ by
      rw [Scheme.Modules.presheaf_map_sectionsFunctor_μ_tmul,
        Scheme.Modules.presheaf_map_sectionsFunctor_μ_tmul,
        ← ConcreteCategory.comp_apply, ← ℱ₁.presheaf.map_comp,
        ← ConcreteCategory.comp_apply, ← ℱ₂.presheaf.map_comp,
        ← ConcreteCategory.comp_apply, ← ℱ₁.presheaf.map_comp,
        ← ConcreteCategory.comp_apply, ← ℱ₂.presheaf.map_comp]
      change _ = _ •
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (openX (p1, p2) ⊓ openX (q1, q2)))
          ℱ₁ ℱ₂
          (ℱ₁.presheaf.map (homOfLE ((h1 (p1, p2) (q1, q2)).trans inf_le_left)).op (T₁.gen p1) ⊗ₜ
            ℱ₂.presheaf.map (homOfLE ((h2 (p1, p2) (q1, q2)).trans inf_le_left)).op (T₂.gen p2))
      have hr1 := res_gen_eq_algCocycle_smul T₁ p1 q1 (h1 (p1, p2) (q1, q2))
      have hr2 := res_gen_eq_algCocycle_smul T₂ p2 q2 (h2 (p1, p2) (q1, q2))
      exact (congrArg
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (openX (p1, p2) ⊓ openX (q1, q2)))
            ℱ₁ ℱ₂) (congrArg₂ (· ⊗ₜ ·) hr1 hr2)).trans
        (sectionsFunctor_μ_smul_tmul _ _ _ _ _))
    (fun p q x hp hq ↦ by
      have hx : x ∈ (Opens.map ι.base).obj (openX p ⊓ openX q) :=
        ⟨⟨T₁.mem_openX p.1 hp.1, T₂.mem_openX p.2 hp.2⟩,
         ⟨T₁.mem_openX q.1 hq.1, T₂.mem_openX q.2 hq.2⟩⟩
      change H₁.cocycle p.1 q.1 x * H₂.cocycle p.2 q.2 x = _
      rw [T₁.cocycle_eq p.1 q.1 x hp.1 hq.1, T₂.cocycle_eq p.2 q.2 x hp.2 hq.2, map_mul]
      change _ * _ = (ι.c.app (op (openX p ⊓ openX q)) _) ⟨x, hx⟩ *
        (ι.c.app (op (openX p ⊓ openX q)) _) ⟨x, hx⟩
      rw [c_app_map_apply (h1 p q) _ ⟨x, hx⟩, c_app_map_apply (h2 p q) _ ⟨x, hx⟩]; rfl)

end Constructors

section PullbackIso

variable {ι : holomorphicLocallyRingedSpace E M ⟶ X.toLocallyRingedSpace}

section ModResHelpers

variable {N : SheafOfModules.{0} (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf}

private lemma pushforward_smul_eq (U : X.Opens) (r : X.ringCatSheaf.obj.obj (op U))
    (n : ((modulePushforward ι).obj N).val.obj (op U)) :
    let r' : (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf.obj.obj
        (op ((Opens.map ι.base).obj U)) := ι.c.app (op U) r
    let n' : N.val.obj (op ((Opens.map ι.base).obj U)) := n
    (r • n : N.val.obj (op ((Opens.map ι.base).obj U))) = r' • n' := by
  intro r' n'
  let r'' : (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf.obj.obj
      (op ((Opens.map ι.base).obj U)) := ι.toRingCatSheafHom.hom.app (op U) r
  have h2 : r'' = r' := by
    dsimp only [r'', r']; rw [LocallyRingedSpace.Hom.toRingCatSheafHom_def]; rfl
  exact congrArg (· • n') h2

private def modRes {U V : Opens M} (f : V ⟶ U) (n : N.val.obj (op U)) : N.val.obj (op V) :=
  N.val.presheaf.map f.op n

private lemma modRes_id {U : Opens M} (n : N.val.obj (op U)) : modRes (𝟙 U) n = n :=
  ConcreteCategory.congr_hom (N.val.presheaf.map_id (op U)) n

private lemma modRes_add {U V : Opens M} (f : V ⟶ U) (a b : N.val.obj (op U)) :
    modRes f (a + b) = modRes f a + modRes f b := map_add (N.val.map f.op).hom a b

private lemma modRes_comp_eq {U V W V' : Opens M} (f₁ : W ⟶ V) (f₂ : V ⟶ U)
    (g₁ : W ⟶ V') (g₂ : V' ⟶ U) (n : N.val.obj (op U)) :
    modRes f₁ (modRes f₂ n) = modRes g₁ (modRes g₂ n) :=
  (ConcreteCategory.congr_hom (N.val.presheaf.map_comp f₂.op f₁.op) n).symm.trans
    (ConcreteCategory.congr_hom (N.val.presheaf.map_comp g₂.op g₁.op) n)

private lemma modRes_smul {U V : Opens M} (f : V ⟶ U)
    (r : (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf.obj.obj (op U))
    (n : N.val.obj (op U)) :
    modRes f (r • n) =
      ((holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf.obj.map f.op r) •
        modRes f n := (N.val.map f.op).hom.map_smul r n

private lemma pushforwardHom_smul {ℱ : X.Modules}
    (g : ℱ ⟶ (modulePushforward ι).obj N) (U : X.Opens) (r : Γ(X, U)) (s : Γ(ℱ, U)) :
    let r' : (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf.obj.obj
        (op ((Opens.map ι.base).obj U)) := ι.c.app (op U) r
    let n' : N.val.obj (op ((Opens.map ι.base).obj U)) := g.val.app (op U) s
    (g.val.app (op U) (r • s) : N.val.obj (op ((Opens.map ι.base).obj U))) = r' • n' :=
  ((g.val.app (op U)).hom.map_smul r s).trans
    (pushforward_smul_eq (ι := ι) (N := N) U r (g.val.app (op U) s))

private lemma pushforwardHom_naturality {ℱ : X.Modules}
    (g : ℱ ⟶ (modulePushforward ι).obj N) {U V : X.Opens} (h : V ≤ U) (s : Γ(ℱ, U)) :
    (g.val.app (op V) (ℱ.presheaf.map (homOfLE h).op s) :
        N.val.obj (op ((Opens.map ι.base).obj V))) =
      modRes ((Opens.map ι.base).map (homOfLE h))
        (g.val.app (op U) s : N.val.obj (op ((Opens.map ι.base).obj U))) :=
  ConcreteCategory.congr_hom (g.val.naturality (homOfLE h).op) s

private lemma cover_le_iSup (H : HolomorphicLineBundle E M) (W : Opens M) :
    W ≤ iSup (fun i : H.ι ↦ W ⊓ H.cover i) := fun x hxW ↦
  let ⟨i, hi⟩ := H.exists_mem_cover x; Opens.mem_iSup.mpr ⟨i, hxW, hi⟩

private lemma eq_of_locally_eq_cover (H : HolomorphicLineBundle E M) (W : Opens M)
    {a b : N.val.obj (op W)}
    (h : ∀ i : H.ι, modRes (homOfLE inf_le_left : W ⊓ H.cover i ⟶ W) a =
      modRes (homOfLE inf_le_left : W ⊓ H.cover i ⟶ W) b) : a = b :=
  TopCat.Sheaf.eq_of_locally_eq'
    (⟨N.val.presheaf, N.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of M))
    (fun i : H.ι ↦ W ⊓ H.cover i) W (fun _ ↦ homOfLE inf_le_left) (cover_le_iSup H W) a b h

private lemma modRes_pushforward_smul_gen {ℱ : X.Modules}
    (g : ℱ ⟶ (modulePushforward ι).obj N) {W U U' : X.Opens} {V0 V V' : Opens M}
    (hW1 : W ≤ U) (hW2 : W ≤ U') (hV1 : V0 ≤ V) (hV2 : V0 ≤ V')
    (hV : V = (Opens.map ι.base).obj U) (hV' : V' = (Opens.map ι.base).obj U')
    (hEq : V0 = (Opens.map ι.base).obj W) (r : Γ(X, W)) (s : Γ(ℱ, U)) (t : Γ(ℱ, U'))
    (c : (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf.obj.obj (op V0))
    (hc : c = (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf.obj.map
      (eqToHom hEq).op (ι.c.app (op W) r))
    (heq : ℱ.presheaf.map (homOfLE hW1).op s = r • ℱ.presheaf.map (homOfLE hW2).op t) :
    modRes (homOfLE hV1 : V0 ⟶ V)
      (modRes (eqToHom hV) (g.val.app (op U) s : N.val.obj (op ((Opens.map ι.base).obj U)))) =
    c • modRes (homOfLE hV2 : V0 ⟶ V')
      (modRes (eqToHom hV') (g.val.app (op U') t :
        N.val.obj (op ((Opens.map ι.base).obj U')))) := by
  have hg := (congrArg (fun m : Γ(ℱ, W) ↦
      (g.val.app (op W) m : N.val.obj (op ((Opens.map ι.base).obj W)))) heq).trans
    (pushforwardHom_smul g W r _)
  have hres := (congrArg (modRes (eqToHom hEq)) hg).trans (modRes_smul (eqToHom hEq) _ _)
  rw [← hc, pushforwardHom_naturality g hW1, pushforwardHom_naturality g hW2] at hres
  exact (modRes_comp_eq (eqToHom hEq) ((Opens.map ι.base).map (homOfLE hW1))
      (homOfLE hV1) (eqToHom hV) _).symm.trans <|
    hres.trans <| congrArg (c • ·) (modRes_comp_eq (eqToHom hEq)
      ((Opens.map ι.base).map (homOfLE hW2)) (homOfLE hV2) (eqToHom hV') _)

end ModResHelpers

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]

omit [FiniteDimensional ℂ E] in
private lemma zeroModuleHom_naturality
    {N : SheafOfModules.{0} (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf}
    {H : HolomorphicLineBundle E M} (f : holomorphicBundleFormSheafZeroModule H ⟶ N)
    {U V : Opens M} (h : V ⟶ U) (α : HolomorphicBundleForm H U 0) :
    f.val.app (op V) (holomorphicBundleFormRestrict H h.le 0 α) =
      modRes h (f.val.app (op U) α) := ConcreteCategory.congr_hom (f.val.naturality h.op) α

section SingleTriv

variable {ℱ : X.Modules} {H : HolomorphicLineBundle E M} (T : CompatibleTrivialization ι ℱ H)

private def toPushforwardApp (U : X.Opens) (s : Γ(ℱ, U)) :
    HolomorphicBundleForm H ((Opens.map ι.base).obj U) 0 :=
  holomorphicBundleFormZeroOfLocal H ((Opens.map ι.base).obj U) (T.pulledBackCoord U s)
    (T.pulledBackCoord_compat U s)

private lemma toPushforwardApp_zero (U : X.Opens) : T.toPushforwardApp U 0 = 0 := by
  refine Subtype.ext <| BundleDolbeaultForm.ext fun i x v ↦ ?_
  have hv : v = 0 := funext fun k ↦ Fin.elim0 k; subst hv
  refine (holomorphicBundleFormZeroOfLocal_apply H _ _ _ i x 0).trans ?_
  change (ι.c.app (op (U ⊓ T.openX i)) (T.coord i inf_le_right
      (ℱ.presheaf.map (homOfLE inf_le_left).op 0))) _ = 0
  rw [map_zero, map_zero, map_zero]; rfl

private lemma toPushforwardApp_add (U : X.Opens) (s t : Γ(ℱ, U)) :
    T.toPushforwardApp U (s + t) = T.toPushforwardApp U s + T.toPushforwardApp U t := by
  refine Subtype.ext <| BundleDolbeaultForm.ext fun i x v ↦ ?_
  have hv : v = 0 := funext fun k ↦ Fin.elim0 k; subst hv
  refine (holomorphicBundleFormZeroOfLocal_apply H _ _ _ i x 0).trans <| Eq.trans ?_
    (congrArg₂ (· + ·) (holomorphicBundleFormZeroOfLocal_apply H _ _ _ i x 0).symm
      (holomorphicBundleFormZeroOfLocal_apply H _ _ _ i x 0).symm)
  change (ι.c.app (op (U ⊓ T.openX i)) (T.coord i inf_le_right
      (ℱ.presheaf.map (homOfLE inf_le_left).op (s + t)))) _ = _
  rw [map_add, map_add, map_add]; rfl

private lemma toPushforwardApp_smul (U : X.Opens) (r : Γ(X, U)) (s : Γ(ℱ, U)) :
    T.toPushforwardApp U (r • s) =
      smulHolomorphicBundleForm H (op ((Opens.map ι.base).obj U)) (ι.c.app (op U) r)
        (T.toPushforwardApp U s) := by
  refine Subtype.ext <| BundleDolbeaultForm.ext fun i x v ↦ ?_
  have hv : v = 0 := funext fun k ↦ Fin.elim0 k; subst hv
  refine (holomorphicBundleFormZeroOfLocal_apply H _ _ _ i x 0).trans <| Eq.trans ?_ <|
    (congrArg ((ι.c.app (op U) r).1 ⟨x.1, x.2.1⟩ * ·)
      (holomorphicBundleFormZeroOfLocal_apply H _ _ _ i x 0).symm).trans
      (smulHolomorphicBundleForm_apply H (op ((Opens.map ι.base).obj U))
        (ι.c.app (op U) r) (T.toPushforwardApp U s) i x 0).symm
  change (ι.c.app (op (U ⊓ T.openX i)) (T.coord i inf_le_right
      (ℱ.presheaf.map (homOfLE inf_le_left).op (r • s)))) ⟨x.1, x.2.1, T.mem_openX i x.2.2⟩ = _
  rw [ℱ.map_smul, (T.coord i inf_le_right).map_smul, smul_eq_mul, map_mul]
  change (ι.c.app (op (U ⊓ T.openX i)) (X.presheaf.map (homOfLE inf_le_left).op r))
      ⟨x.1, x.2.1, T.mem_openX i x.2.2⟩ * _ = _
  rw [c_app_map_apply inf_le_left r ⟨x.1, x.2.1, T.mem_openX i x.2.2⟩]; rfl

private lemma toPushforwardApp_map {U V : X.Opens} (h : V ≤ U) (s : Γ(ℱ, U)) :
    T.toPushforwardApp V (ℱ.presheaf.map (homOfLE h).op s) =
      holomorphicBundleFormRestrict H ((Opens.map ι.base).map (homOfLE h)).le 0
        (T.toPushforwardApp U s) := by
  refine Subtype.ext <| BundleDolbeaultForm.ext fun i x v ↦ ?_
  have hv : v = 0 := funext fun k ↦ Fin.elim0 k; subst hv
  have hinf : V ⊓ T.openX i ≤ U ⊓ T.openX i := inf_le_inf_right (T.openX i) h
  refine (holomorphicBundleFormZeroOfLocal_apply H _ _ _ i x 0).trans <| Eq.trans ?_
    ((BundleDolbeaultForm.restrict_apply ((Opens.map ι.base).map (homOfLE h)).le
      (T.toPushforwardApp U s).1 i x 0).trans
      (holomorphicBundleFormZeroOfLocal_apply H _ _ _ i ⟨x.1, h x.2.1, x.2.2⟩ 0)).symm
  have hx : x.1 ∈ (Opens.map ι.base).obj (V ⊓ T.openX i) := ⟨x.2.1, T.mem_openX i x.2.2⟩
  exact ((T.c_app_coord_map i hinf inf_le_right _ ⟨x.1, hx⟩).trans
    (by rw [modMap_comp_apply, ← modMap_comp_apply inf_le_left h]; rfl)).symm

/-- Adjoint morphism `ℱ ⟶ (modulePushforward ι).obj Ω^0(H)`. -/
def toPushforwardHom :
    ℱ ⟶ (modulePushforward ι).obj (holomorphicBundleFormSheafZeroModule H) :=
  ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom
        { toFun s := T.toPushforwardApp U.unop s
          map_zero' := T.toPushforwardApp_zero U.unop
          map_add' s t := T.toPushforwardApp_add U.unop s t }
      naturality {_ _} h := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun s ↦
        T.toPushforwardApp_map h.unop.le s }
    (fun U r s ↦ (T.toPushforwardApp_smul U.unop r s).trans
      (pushforward_smul_eq (ι := ι) (N := holomorphicBundleFormSheafZeroModule H)
        U.unop r (T.toPushforwardApp U.unop s)).symm)⟩

/-- Pointwise evaluation of `T.toPushforwardHom` on sections over `U : X.Opens`. -/
@[simp]
theorem toPushforwardHom_apply (U : X.Opens) (s : Γ(ℱ, U)) (i : H.ι)
    (x : ((Opens.map ι.base).obj U ⊓ H.cover i : Opens M)) (v : Fin (0 + 0) → E) :
    (((T.toPushforwardHom.val.app (op U) s :
        HolomorphicBundleForm H ((Opens.map ι.base).obj U) 0).1.localForm i).1.1 x) v =
      (ι.c.app (op (U ⊓ T.openX i))
        (T.coord i inf_le_right (ℱ.presheaf.map (homOfLE inf_le_left).op s)))
        ⟨x.1, x.2.1, T.mem_openX i x.2.2⟩ :=
  holomorphicBundleFormZeroOfLocal_apply H ((Opens.map ι.base).obj U)
    (T.pulledBackCoord U s) (T.pulledBackCoord_compat U s) i x v

/-- On `T.openX i`, `T.toPushforwardHom` sends `T.gen i` to the local basis form with `j`-th
value `H.cocycle j i`. -/
theorem toPushforwardHom_gen_apply (i j : H.ι)
    (x : ((Opens.map ι.base).obj (T.openX i) ⊓ H.cover j : Opens M)) (v : Fin (0 + 0) → E) :
    (((T.toPushforwardHom.val.app (op (T.openX i)) (T.gen i) :
        HolomorphicBundleForm H ((Opens.map ι.base).obj (T.openX i)) 0).1.localForm j).1.1 x) v =
      H.cocycle j i x.1 := by
  rw [T.toPushforwardHom_apply, T.cocycle_eq j i x.1 x.2.2 ((T.mem_cover_iff i).mpr x.2.1)]
  have hswap : T.openX i ⊓ T.openX j ≤ T.openX j ⊓ T.openX i := fun _ hy ↦ ⟨hy.2, hy.1⟩
  have hx : x.1 ∈ (Opens.map ι.base).obj (T.openX i ⊓ T.openX j) := ⟨x.2.1, T.mem_openX j x.2.2⟩
  exact ((T.c_app_coord_map j hswap inf_le_left _ ⟨x.1, hx⟩).trans (by rw [modMap_comp_apply])).symm

/-- Canonical comparison morphism `(modulePullback ι).obj ℱ ⟶ Ω^0(H)`. -/
def pullbackHom : (modulePullback ι).obj ℱ ⟶ holomorphicBundleFormSheafZeroModule H :=
  ((modulePullbackPushforwardAdjunction ι).homEquiv ℱ
    (holomorphicBundleFormSheafZeroModule H)).symm T.toPushforwardHom

/-- The adjoint of `T.pullbackHom` is `T.toPushforwardHom`. -/
@[simp]
theorem homEquiv_pullbackHom :
    (modulePullbackPushforwardAdjunction ι).homEquiv ℱ
      (holomorphicBundleFormSheafZeroModule H) T.pullbackHom = T.toPushforwardHom :=
  ((modulePullbackPushforwardAdjunction ι).homEquiv ℱ
    (holomorphicBundleFormSheafZeroModule H)).apply_symm_apply T.toPushforwardHom

section AdjInv

variable {N : SheafOfModules.{0} (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf}

private def adjInvLoc (g : ℱ ⟶ (modulePushforward ι).obj N) (W : Opens M)
    (α : HolomorphicBundleForm H W 0) (i : H.ι) : N.val.obj (op (W ⊓ H.cover i)) :=
  holomorphicBundleFormZeroCoord H W α i •
    modRes (homOfLE inf_le_right : W ⊓ H.cover i ⟶ H.cover i)
      (modRes (eqToHom (T.cover_eq i))
        (g.val.app (op (T.openX i)) (T.gen i) :
          N.val.obj (op ((Opens.map ι.base).obj (T.openX i)))))

private lemma adjInvLoc_compat (g : ℱ ⟶ (modulePushforward ι).obj N) (W : Opens M)
    (α : HolomorphicBundleForm H W 0) :
    TopCat.Presheaf.IsCompatible N.val.presheaf (fun i : H.ι ↦ W ⊓ H.cover i)
      (T.adjInvLoc g W α) := by
  intro i j
  have heqUV : H.cover i ⊓ H.cover j = (Opens.map ι.base).obj (T.openX i ⊓ T.openX j) := by
    rw [T.cover_eq i, T.cover_eq j]; rfl
  have hn := modRes_pushforward_smul_gen g
    (inf_le_right : T.openX i ⊓ T.openX j ≤ T.openX j) inf_le_left
    (inf_le_right : H.cover i ⊓ H.cover j ≤ H.cover j) inf_le_left
    (T.cover_eq j) (T.cover_eq i) heqUV (T.algCocycle i j) (T.gen j) (T.gen i)
    ⟨fun y ↦ H.cocycle i j y.1, H.holomorphic_cocycle i j⟩
    (Subtype.ext <| funext fun y ↦ T.cocycle_eq i j y.1 y.2.1 y.2.2)
    (T.eq_coord_smul i inf_le_left (ℱ.presheaf.map (homOfLE inf_le_right).op (T.gen j)))
  let O : Opens M := (W ⊓ H.cover i) ⊓ (W ⊓ H.cover j)
  have hOij : O ≤ H.cover i ⊓ H.cover j := fun _ hx ↦ ⟨hx.1.2, hx.2.2⟩
  change modRes (homOfLE inf_le_left : O ⟶ W ⊓ H.cover i) (T.adjInvLoc g W α i) =
    modRes (homOfLE inf_le_right : O ⟶ W ⊓ H.cover j) (T.adjInvLoc g W α j)
  dsimp only [adjInvLoc]; rw [modRes_smul, modRes_smul]
  have h1 := (congrArg (modRes (homOfLE hOij)) hn).trans (modRes_smul (homOfLE hOij) _ _)
  rw [modRes_comp_eq (homOfLE hOij) (homOfLE inf_le_right)
      (homOfLE inf_le_right) (homOfLE inf_le_right),
    modRes_comp_eq (homOfLE hOij) (homOfLE inf_le_left)
      (homOfLE inf_le_left) (homOfLE inf_le_right)] at h1
  rw [h1, smul_smul]; congr 1; apply Subtype.ext; funext y
  change (holomorphicBundleFormZeroCoord H W α i).1 ⟨y.1, y.2.1.1, y.2.1.2⟩ =
    (holomorphicBundleFormZeroCoord H W α j).1 ⟨y.1, y.2.2.1, y.2.2.2⟩ * H.cocycle i j y.1
  rw [holomorphicBundleFormZeroCoord_apply, holomorphicBundleFormZeroCoord_apply, mul_comm]
  exact α.1.compat i j y.1 y.2.1.1 y.2.1.2 y.2.2.2 0

private lemma adjInvFun_existsUnique (g : ℱ ⟶ (modulePushforward ι).obj N) (W : Opens M)
    (α : HolomorphicBundleForm H W 0) :
    ∃! s : N.val.obj (op W), ∀ i : H.ι,
      modRes (homOfLE inf_le_left : W ⊓ H.cover i ⟶ W) s = T.adjInvLoc g W α i := by
  let Nsh : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of M) := ⟨N.val.presheaf, N.isSheaf⟩
  exact Nsh.existsUnique_gluing' (fun i : H.ι ↦ W ⊓ H.cover i) W
    (fun _ ↦ homOfLE inf_le_left) (cover_le_iSup H W) (T.adjInvLoc g W α)
    (T.adjInvLoc_compat g W α)

private def adjInvFun (g : ℱ ⟶ (modulePushforward ι).obj N) (W : Opens M)
    (α : HolomorphicBundleForm H W 0) : N.val.obj (op W) :=
  (T.adjInvFun_existsUnique g W α).choose

private lemma adjInvFun_res (g : ℱ ⟶ (modulePushforward ι).obj N) (W : Opens M)
    (α : HolomorphicBundleForm H W 0) (i : H.ι) :
    modRes (homOfLE inf_le_left : W ⊓ H.cover i ⟶ W) (T.adjInvFun g W α) =
      T.adjInvLoc g W α i := (T.adjInvFun_existsUnique g W α).choose_spec.1 i

private lemma adjInvFun_add (g : ℱ ⟶ (modulePushforward ι).obj N) (W : Opens M)
    (α β : HolomorphicBundleForm H W 0) :
    T.adjInvFun g W (α + β) = T.adjInvFun g W α + T.adjInvFun g W β :=
  eq_of_locally_eq_cover H W fun i ↦ by
    rw [modRes_add, T.adjInvFun_res, T.adjInvFun_res, T.adjInvFun_res]
    dsimp only [adjInvLoc]; rw [← add_smul]; congr 1; apply Subtype.ext; funext y
    change (holomorphicBundleFormZeroCoord H W (α + β) i).1 y =
      (holomorphicBundleFormZeroCoord H W α i).1 y + (holomorphicBundleFormZeroCoord H W β i).1 y
    simp only [holomorphicBundleFormZeroCoord_apply]; rfl

private lemma adjInvFun_smul (g : ℱ ⟶ (modulePushforward ι).obj N)
    (W : (Opens (TopCat.of M))ᵒᵖ)
    (r : (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf.obj.obj W)
    (α : HolomorphicBundleForm H W.unop 0) :
    T.adjInvFun g W.unop (r • α) = r • T.adjInvFun g W.unop α :=
  eq_of_locally_eq_cover H W.unop fun i ↦ by
    rw [modRes_smul, T.adjInvFun_res, T.adjInvFun_res]
    dsimp only [adjInvLoc]; rw [smul_smul]; congr 1; apply Subtype.ext; funext y
    change (holomorphicBundleFormZeroCoord H W.unop (r • α) i).1 y =
      r.1 ⟨y.1, y.2.1⟩ * (holomorphicBundleFormZeroCoord H W.unop α i).1 y
    simp only [holomorphicBundleFormZeroCoord_apply]
    exact smulHolomorphicBundleForm_apply H W r α i y 0

private lemma adjInvFun_map (g : ℱ ⟶ (modulePushforward ι).obj N) {U V : Opens M} (h : V ⟶ U)
    (α : HolomorphicBundleForm H U 0) :
    modRes h (T.adjInvFun g U α) = T.adjInvFun g V (holomorphicBundleFormRestrict H h.le 0 α) :=
  eq_of_locally_eq_cover H V fun i ↦ by
    have hinf : V ⊓ H.cover i ≤ U ⊓ H.cover i := inf_le_inf_right (H.cover i) h.le
    rw [modRes_comp_eq (homOfLE inf_le_left) h (homOfLE hinf) (homOfLE inf_le_left),
      T.adjInvFun_res, T.adjInvFun_res]
    dsimp only [adjInvLoc]; rw [modRes_smul]; congr 1
    · apply Subtype.ext; funext y
      exact (holomorphicBundleFormZeroCoord_apply H U α i ⟨y.1, h.le y.2.1, y.2.2⟩).trans <|
        (BundleDolbeaultForm.restrict_apply h.le α.1 i y 0).symm.trans
          (holomorphicBundleFormZeroCoord_apply H V
            (holomorphicBundleFormRestrict H h.le 0 α) i y).symm
    · exact (modRes_comp_eq (homOfLE hinf) (homOfLE inf_le_right)
        (𝟙 _) (homOfLE inf_le_right) _).trans (modRes_id _)

private def adjInvHom (g : ℱ ⟶ (modulePushforward ι).obj N) :
    holomorphicBundleFormSheafZeroModule H ⟶ N where
  val :=
    { app W := ModuleCat.ofHom
        { toFun := T.adjInvFun g W.unop
          map_add' := T.adjInvFun_add g W.unop
          map_smul' := T.adjInvFun_smul g W }
      naturality {_ _} h := ModuleCat.hom_ext <| LinearMap.ext fun α ↦
        (T.adjInvFun_map g h.unop α).symm }

private lemma adjInvFun_toPushforwardApp (g : ℱ ⟶ (modulePushforward ι).obj N) (U : X.Opens)
    (s : Γ(ℱ, U)) :
    T.adjInvFun g ((Opens.map ι.base).obj U) (T.toPushforwardApp U s) =
      (g.val.app (op U) s : N.val.obj (op ((Opens.map ι.base).obj U))) :=
  eq_of_locally_eq_cover H ((Opens.map ι.base).obj U) fun i ↦ by
    let V : Opens M := (Opens.map ι.base).obj U
    have hEqV : V ⊓ H.cover i = (Opens.map ι.base).obj (U ⊓ T.openX i) := by
      rw [T.cover_eq i]; rfl
    have hzc : holomorphicBundleFormZeroCoord H V (T.toPushforwardApp U s) i =
        (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf.obj.map (eqToHom hEqV).op
          (ι.c.app (op (U ⊓ T.openX i))
            (T.coord i inf_le_right (ℱ.presheaf.map (homOfLE inf_le_left).op s))) :=
      Subtype.ext <| funext fun y ↦
        (holomorphicBundleFormZeroCoord_apply H V (T.toPushforwardApp U s) i y).trans
          (holomorphicBundleFormZeroOfLocal_apply H V _ _ i y 0)
    have hgen := modRes_pushforward_smul_gen g inf_le_left inf_le_right inf_le_left inf_le_right
      (rfl : V = (Opens.map ι.base).obj U) (T.cover_eq i) hEqV
      (T.coord i inf_le_right (ℱ.presheaf.map (homOfLE inf_le_left).op s)) s (T.gen i)
      (holomorphicBundleFormZeroCoord H V (T.toPushforwardApp U s) i) hzc
      (T.eq_coord_smul i inf_le_right (ℱ.presheaf.map (homOfLE inf_le_left).op s))
    exact (T.adjInvFun_res g V (T.toPushforwardApp U s) i).trans <|
      hgen.symm.trans (congrArg (modRes (homOfLE inf_le_left)) (modRes_id _))

private theorem adjInvHom_comp (g : ℱ ⟶ (modulePushforward ι).obj N) :
    T.toPushforwardHom ≫ (modulePushforward ι).map (T.adjInvHom g) = g :=
  SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun ⟨U⟩ ↦
    ModuleCat.hom_ext <| LinearMap.ext fun s ↦ T.adjInvFun_toPushforwardApp g U s

end AdjInv

private def localBasisForm (i : H.ι) : HolomorphicBundleForm H (H.cover i) 0 :=
  holomorphicBundleFormRestrict H (eqToHom (T.cover_eq i)).le 0
    (T.toPushforwardApp (T.openX i) (T.gen i))

private lemma restrict_eq_coord_smul_localBasisForm (W : Opens M)
    (α : HolomorphicBundleForm H W 0) (i : H.ι) :
    holomorphicBundleFormRestrict H (V := W ⊓ H.cover i) inf_le_left 0 α =
      smulHolomorphicBundleForm H (op (W ⊓ H.cover i))
        (holomorphicBundleFormZeroCoord H W α i)
        (holomorphicBundleFormRestrict H (V := W ⊓ H.cover i) inf_le_right 0
          (T.localBasisForm i)) := by
  refine Subtype.ext <| BundleDolbeaultForm.ext fun j x v ↦ ?_
  have hv : v = 0 := funext fun k ↦ Fin.elim0 k; subst hv
  have hb : ((T.localBasisForm i).1.localForm j).1.1 ⟨x.1, x.2.1.2, x.2.2⟩ 0 =
      H.cocycle j i x.1 :=
    (BundleDolbeaultForm.restrict_apply (eqToHom (T.cover_eq i)).le
      (T.toPushforwardApp (T.openX i) (T.gen i)).1 j ⟨x.1, x.2.1.2, x.2.2⟩ 0).trans
      (T.toPushforwardHom_gen_apply i j ⟨x.1, T.mem_openX i x.2.1.2, x.2.2⟩ 0)
  refine (BundleDolbeaultForm.restrict_apply inf_le_left α.1 j x 0).trans <| Eq.trans ?_
    ((smulHolomorphicBundleForm_apply H (op (W ⊓ H.cover i))
      (holomorphicBundleFormZeroCoord H W α i)
      (holomorphicBundleFormRestrict H inf_le_right 0 (T.localBasisForm i)) j x 0).trans <|
      congrArg₂ (· * ·) (holomorphicBundleFormZeroCoord_apply H W α i ⟨x.1, x.2.1⟩)
        ((BundleDolbeaultForm.restrict_apply inf_le_right (T.localBasisForm i).1 j x 0).trans
          hb)).symm
  rw [mul_comm]; exact α.1.compat j i x.1 x.2.1.1 x.2.2 x.2.1.2 0

/-- **Universal-property isomorphism**: `T.pullbackHom` is an isomorphism of `𝒪_M`-module sheaves
`(modulePullback ι).obj ℱ ≅ holomorphicBundleFormSheafZeroModule H`. -/
instance isIso_pullbackHom : IsIso T.pullbackHom := by
  refine isIso_of_coyoneda_map_bijective T.pullbackHom fun N ↦ ?_
  rw [← ((modulePullbackPushforwardAdjunction ι).homEquiv ℱ N).bijective.of_comp_iff']
  have hcomp : ((modulePullbackPushforwardAdjunction ι).homEquiv ℱ N) ∘
      (fun f : holomorphicBundleFormSheafZeroModule H ⟶ N ↦ T.pullbackHom ≫ f) =
      fun f ↦ T.toPushforwardHom ≫ (modulePushforward ι).map f := funext fun f ↦ by
    simp only [Function.comp_apply, Adjunction.homEquiv_naturality_right, homEquiv_pullbackHom]
  rw [hcomp]
  refine ⟨fun f₁ f₂ hEq ↦ SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun ⟨W⟩ ↦
        ModuleCat.hom_ext <| LinearMap.ext fun α ↦ eq_of_locally_eq_cover H W fun i ↦ ?_,
    fun g ↦ ⟨T.adjInvHom g, T.adjInvHom_comp g⟩⟩
  have hb_eq (f : holomorphicBundleFormSheafZeroModule H ⟶ N) :
      modRes (homOfLE inf_le_left : W ⊓ H.cover i ⟶ W) (f.val.app (op W) α) =
        holomorphicBundleFormZeroCoord H W α i •
          modRes (homOfLE inf_le_right : W ⊓ H.cover i ⟶ H.cover i)
            (modRes (eqToHom (T.cover_eq i))
              ((T.toPushforwardHom ≫ (modulePushforward ι).map f).val.app (op (T.openX i))
                (T.gen i))) := by
    rw [← zeroModuleHom_naturality f (homOfLE (inf_le_left : W ⊓ H.cover i ≤ W)) α,
      T.restrict_eq_coord_smul_localBasisForm W α i]
    refine ((f.val.app (op (W ⊓ H.cover i))).hom.map_smul _ _).trans <| congrArg (_ • ·) <|
      (zeroModuleHom_naturality f (homOfLE inf_le_right) (T.localBasisForm i)).trans <|
        congrArg (modRes (homOfLE inf_le_right))
          (zeroModuleHom_naturality f (eqToHom (T.cover_eq i)) _)
  exact (hb_eq f₁).trans <| (congrArg (fun k : ℱ ⟶ (modulePushforward ι).obj N ↦
    holomorphicBundleFormZeroCoord H W α i •
      modRes (homOfLE inf_le_right : W ⊓ H.cover i ⟶ H.cover i)
        (modRes (eqToHom (T.cover_eq i)) (k.val.app (op (T.openX i)) (T.gen i)))) hEq).trans
    (hb_eq f₂).symm

/-- Canonical isomorphism `(modulePullback ι).obj ℱ ≅ Ω^0(H)`. -/
def pullbackIso : (modulePullback ι).obj ℱ ≅ holomorphicBundleFormSheafZeroModule H :=
  asIso T.pullbackHom

/-- The forward morphism of `T.pullbackIso` is `T.pullbackHom`. -/
@[simp]
theorem pullbackIso_hom : T.pullbackIso.hom = T.pullbackHom := by rfl

/-- Canonical isomorphism on underlying sheaves of abelian groups between
`(modulePullback ι).obj ℱ` and `holomorphicBundleFormSheaf H 0`. -/
def pullbackToSheafIso :
    (SheafOfModules.toSheaf (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf).obj
        ((modulePullback ι).obj ℱ) ≅
      (sheafCompose (Opens.grothendieckTopology (TopCat.of M))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj (holomorphicBundleFormSheaf H 0) :=
  (SheafOfModules.toSheaf _).mapIso T.pullbackIso ≪≫
    holomorphicBundleFormSheafZeroModuleToSheafIso H

end SingleTriv

/-- Compatibility of `α : ℱ₁ ⟶ ℱ₂` with `φ : H₁ ⟶ H₂`: locally `α` sends `T₁.gen i` to a section
whose `j`-th analytic coordinate agrees with `φ.map j i`. -/
@[expose] def MatchesHom {ℱ₁ ℱ₂ : X.Modules} {H₁ H₂ : HolomorphicLineBundle E M}
    (T₁ : CompatibleTrivialization ι ℱ₁ H₁) (T₂ : CompatibleTrivialization ι ℱ₂ H₂)
    (α : ℱ₁ ⟶ ℱ₂) (φ : HolomorphicLineBundleHom H₁ H₂) : Prop :=
  ∀ (j : H₂.ι) (i : H₁.ι) (x : M) (hj : x ∈ H₂.cover j) (hi : x ∈ H₁.cover i),
    (ι.c.app (op (T₂.openX j ⊓ T₁.openX i)) (T₂.coord j inf_le_left
      (α.app (T₂.openX j ⊓ T₁.openX i) (ℱ₁.presheaf.map (homOfLE inf_le_right).op (T₁.gen i)))))
      ⟨x, T₂.mem_openX j hj, T₁.mem_openX i hi⟩ = φ.map j i x

/-- **Naturality of `pullbackIso`**: if `T₁.MatchesHom T₂ α φ`, then `(modulePullback ι).map α`
corresponds to `holomorphicBundleFormSheafZeroModuleMap φ`. -/
theorem pullbackIso_naturality {ℱ₁ ℱ₂ : X.Modules} {H₁ H₂ : HolomorphicLineBundle E M}
    (T₁ : CompatibleTrivialization ι ℱ₁ H₁) (T₂ : CompatibleTrivialization ι ℱ₂ H₂)
    (α : ℱ₁ ⟶ ℱ₂) (φ : HolomorphicLineBundleHom H₁ H₂) (hgen : T₁.MatchesHom T₂ α φ) :
    (modulePullback ι).map α ≫ T₂.pullbackIso.hom =
      T₁.pullbackIso.hom ≫ holomorphicBundleFormSheafZeroModuleMap φ := by
  apply ((modulePullbackPushforwardAdjunction ι).homEquiv ℱ₁
    (holomorphicBundleFormSheafZeroModule H₂)).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    pullbackIso_hom, pullbackIso_hom, homEquiv_pullbackHom, homEquiv_pullbackHom]
  refine SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun ⟨U⟩ ↦
    ModuleCat.hom_ext <| LinearMap.ext fun s ↦ Subtype.ext <|
      BundleDolbeaultForm.ext fun j x v ↦ ?_
  obtain ⟨i, hi⟩ := H₁.exists_mem_cover x.1
  refine (T₂.toPushforwardHom_apply U (α.app U s) j x v).trans <| Eq.trans ?_
    ((BundleDolbeaultForm.mapHom_apply_of_mem φ _ 0 0 _ j i x hi v).trans <|
      congrArg (φ.map j i x.1 * ·) (T₁.toPushforwardHom_apply U s i ⟨x.1, x.2.1, hi⟩ v)).symm
  let W : X.Opens := U ⊓ (T₂.openX j ⊓ T₁.openX i)
  have hW_U2 : W ≤ U ⊓ T₂.openX j := fun _ hy ↦ ⟨hy.1, hy.2.1⟩
  have hW_U1 : W ≤ U ⊓ T₁.openX i := fun _ hy ↦ ⟨hy.1, hy.2.2⟩
  have hxW : x.1 ∈ (Opens.map ι.base).obj W :=
    ⟨x.2.1, T₂.mem_openX j x.2.2, T₁.mem_openX i hi⟩
  have hLHS : (ι.c.app (op (U ⊓ T₂.openX j))
        (T₂.coord j inf_le_right (ℱ₂.presheaf.map (homOfLE inf_le_left).op (α.app U s))))
        ⟨x.1, x.2.1, T₂.mem_openX j x.2.2⟩ =
      (ι.c.app (op W) (T₂.coord j (hW_U2.trans inf_le_right)
        (α.app W (ℱ₁.presheaf.map (homOfLE inf_le_left).op s)))) ⟨x.1, hxW⟩ :=
    (T₂.c_app_coord_map j hW_U2 inf_le_right _ ⟨x.1, hxW⟩).trans <|
      congrArg (fun m ↦ (ι.c.app (op W) (T₂.coord j (hW_U2.trans inf_le_right) m)) ⟨x.1, hxW⟩)
        ((modMap_comp_apply hW_U2 inf_le_left (α.app U s)).trans
          (ConcreteCategory.congr_hom (α.val.naturality (homOfLE inf_le_left).op) s).symm)
  have hRHS_s : (ι.c.app (op (U ⊓ T₁.openX i))
        (T₁.coord i inf_le_right (ℱ₁.presheaf.map (homOfLE inf_le_left).op s)))
        ⟨x.1, x.2.1, T₁.mem_openX i hi⟩ =
      (ι.c.app (op W) (T₁.coord i (hW_U1.trans inf_le_right)
        (ℱ₁.presheaf.map (homOfLE inf_le_left).op s))) ⟨x.1, hxW⟩ :=
    (T₁.c_app_coord_map i hW_U1 inf_le_right _ ⟨x.1, hxW⟩).trans <|
      congrArg (fun m ↦ (ι.c.app (op W) (T₁.coord i (hW_U1.trans inf_le_right) m)) ⟨x.1, hxW⟩)
        (modMap_comp_apply hW_U1 inf_le_left s)
  have hRHS_φ : φ.map j i x.1 = (ι.c.app (op W) (T₂.coord j (hW_U2.trans inf_le_right)
      (α.app W (ℱ₁.presheaf.map (homOfLE (hW_U1.trans inf_le_right)).op (T₁.gen i)))))
      ⟨x.1, hxW⟩ :=
    (hgen j i x.1 x.2.2 hi).symm.trans <|
      (T₂.c_app_coord_map j inf_le_right inf_le_left _ ⟨x.1, hxW⟩).trans <|
        congrArg (fun m ↦ (ι.c.app (op W) (T₂.coord j (hW_U2.trans inf_le_right) m)) ⟨x.1, hxW⟩)
          ((ConcreteCategory.congr_hom (α.val.naturality (homOfLE inf_le_right).op) _).symm.trans
            (congrArg (α.app W) (modMap_comp_apply inf_le_right inf_le_right (T₁.gen i))))
  rw [hLHS, hRHS_s, hRHS_φ]
  have hα_s : α.app W (ℱ₁.presheaf.map (homOfLE inf_le_left).op s) =
      T₁.coord i (hW_U1.trans inf_le_right) (ℱ₁.presheaf.map (homOfLE inf_le_left).op s) •
        α.app W (ℱ₁.presheaf.map (homOfLE (hW_U1.trans inf_le_right)).op (T₁.gen i)) := by
    conv_lhs => rw [T₁.eq_coord_smul i (hW_U1.trans inf_le_right)
      (ℱ₁.presheaf.map (homOfLE inf_le_left).op s)]
    exact Scheme.Modules.Hom.app_smul α _ _
  have hmul : (ι.c.app (op W) (T₂.coord j (hW_U2.trans inf_le_right)
        (α.app W (ℱ₁.presheaf.map (homOfLE inf_le_left).op s)))).1 ⟨x.1, hxW⟩ =
      (ι.c.app (op W) (T₁.coord i (hW_U1.trans inf_le_right)
        (ℱ₁.presheaf.map (homOfLE inf_le_left).op s))).1 ⟨x.1, hxW⟩ *
      (ι.c.app (op W) (T₂.coord j (hW_U2.trans inf_le_right)
        (α.app W (ℱ₁.presheaf.map (homOfLE (hW_U1.trans inf_le_right)).op (T₁.gen i))))).1
        ⟨x.1, hxW⟩ := by rw [hα_s, (T₂.coord j _).map_smul, smul_eq_mul, map_mul]; rfl
  exact hmul.trans (mul_comm _ _)

/-- Underlying abelian-sheaf naturality of `pullbackToSheafIso`. -/
theorem pullbackToSheafIso_naturality {ℱ₁ ℱ₂ : X.Modules}
    {H₁ H₂ : HolomorphicLineBundle E M}
    (T₁ : CompatibleTrivialization ι ℱ₁ H₁) (T₂ : CompatibleTrivialization ι ℱ₂ H₂)
    (α : ℱ₁ ⟶ ℱ₂) (φ : HolomorphicLineBundleHom H₁ H₂) (hgen : T₁.MatchesHom T₂ α φ) :
    (SheafOfModules.toSheaf _).map ((modulePullback ι).map α) ≫ T₂.pullbackToSheafIso.hom =
      T₁.pullbackToSheafIso.hom ≫
        (sheafCompose (Opens.grothendieckTopology (TopCat.of M))
          (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map
          (holomorphicBundleFormSheafMap φ 0) := by
  simp only [pullbackToSheafIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, ← Functor.map_comp,
    pullbackIso_naturality T₁ T₂ α φ hgen, Functor.map_comp, Category.assoc,
    holomorphicBundleFormSheafZeroModuleToSheafIso_naturality, ← Category.assoc]

end PullbackIso

end CompatibleTrivialization

end CompatibleTrivializations

end AlgebraicGeometry.Kollar

end
