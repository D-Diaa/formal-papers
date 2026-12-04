module

public import PaperLib.AlgebraicGeometry.RiemannRoch.CurveResolution
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.SerreDuality

import TauCeti.AlgebraicGeometry.Modules.Dual
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.LocallyPrincipal

/-!
# Divisor-sheaf and iterated-biproduct Serre duality on curves

This module extracts the divisor-sheaf Hom classification, principal-parts multiplication, and
natural Serre duality for divisor sheaves and their iterated biproducts on a smooth or regular
proper integral curve `C` over an exact constant field `K`.

## Main definitions

* `PaperLib.AlgebraicGeometry.homBaseModule`: `K`-module structure on `M ⟶ N` via precomposition
  with `globalSectionsSmul`.
* `PaperLib.AlgebraicGeometry.precompHomLinear`, `PaperLib.AlgebraicGeometry.postcompHomLinear`,
  `PaperLib.AlgebraicGeometry.precompHomLinearEquiv`,
  `PaperLib.AlgebraicGeometry.postcompHomLinearEquiv`: `K`-linear maps and equivalences induced by
  pre- and postcomposition on sheaf Hom spaces.
* `PaperLib.AlgebraicGeometry.homEquivCohomologyZeroDualTensor`: `K`-linear equivalence
  `(E ⟶ B) ≃ₗ[K] H⁰(C, E^\vee ⊗ B)` for a finite locally free sheaf `E`.
* `PaperLib.AlgebraicGeometry.homSheafEquivGlobalSections`,
  `PaperLib.AlgebraicGeometry.homSheafEquivCohomologyZero`: classification of sheaf morphisms
  `(𝒪_C(D₁) ⟶ 𝒪_C(D₀)) ≃ₗ[K] Γ(𝒪_C(D₀ - D₁), ⊤) ≃ₗ[K] H⁰(C, 𝒪_C(D₀ - D₁))`.
* `PaperLib.AlgebraicGeometry.serreDualityDivisor`: Serre duality
  `H¹(C, 𝒪_C(D))^* ≃ₗ[K] (𝒪_C(D) ⟶ 𝒪_C(K_div))` for divisor sheaves.
* `PaperLib.AlgebraicGeometry.serreDualityIterBiprod`: recursive extension of divisor Serre
  duality to iterated biproducts `iterBiprod m 𝒪_C(D)`.

## Main results

* `PaperLib.AlgebraicGeometry.precompHomLinear_zero`,
  `PaperLib.AlgebraicGeometry.precompHomLinear_id`,
  `PaperLib.AlgebraicGeometry.postcompHomLinear_zero`,
  `PaperLib.AlgebraicGeometry.postcompHomLinear_id`: simp identities for pre- and postcomposition.
* `PaperLib.AlgebraicGeometry.serreDualityDivisor_naturality`: naturality of `serreDualityDivisor`
  with respect to arbitrary morphisms `𝒪_C(D₁) ⟶ 𝒪_C(D₀)`.
* `PaperLib.AlgebraicGeometry.serreDualityIterBiprod_naturality`: naturality of
  `serreDualityIterBiprod` with respect to arbitrary morphisms between iterated biproducts.

* Corresponds 1-to-1.

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977.
* E. Arbarello, M. Cornalba, P. A. Griffiths, J. Harris, *Geometry of Algebraic Curves*, Vol. I,
  Grundlehren der mathematischen Wissenschaften 267, Springer, 1985.
* J.-P. Serre, *Un théorème de dualité*, Comment. Math. Helv. 29 (1955), 9–26.
-/

public section

namespace PaperLib.AlgebraicGeometry

open TauCeti
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.SchemeWeilDivisor
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite TopologicalSpace Order
open Module (finrank)
open _root_.AlgebraicGeometry

universe u

noncomputable section

/-! ### Section 1: Base-field linearity on `Hom` of sheaves of modules -/

section HomModule

variable (K : Type u) [Field K] (C : Scheme.{u}) [C.Over (Spec (.of K))]

/-- Base-ring action on `M ⟶ N` by precomposition with `globalSectionsSmul`. -/
@[expose, instance_reducible]
def homBaseModule (M N : C.Modules) : Module K (M ⟶ N) where
  smul r φ := Scheme.Modules.globalSectionsSmul M
    (Scheme.Modules.baseRingToGlobalSections K C r) ≫ φ
  one_smul φ := by
    change Scheme.Modules.globalSectionsSmul M
      (Scheme.Modules.baseRingToGlobalSections K C 1) ≫ φ = φ
    rw [map_one, Scheme.Modules.globalSectionsSmul_one, Category.id_comp]
  mul_smul r s φ := by
    change Scheme.Modules.globalSectionsSmul M
      (Scheme.Modules.baseRingToGlobalSections K C (r * s)) ≫ φ =
      Scheme.Modules.globalSectionsSmul M (Scheme.Modules.baseRingToGlobalSections K C r) ≫
        Scheme.Modules.globalSectionsSmul M (Scheme.Modules.baseRingToGlobalSections K C s) ≫ φ
    rw [map_mul, mul_comm, Scheme.Modules.globalSectionsSmul_mul, Category.assoc]
  smul_zero r := Limits.comp_zero
  smul_add r φ₁ φ₂ := Preadditive.comp_add _ _ _ _ _ _
  add_smul r s φ := by
    change Scheme.Modules.globalSectionsSmul M
      (Scheme.Modules.baseRingToGlobalSections K C (r + s)) ≫ φ = _
    rw [map_add, Scheme.Modules.globalSectionsSmul_add, Preadditive.add_comp]
    rfl
  zero_smul φ := by
    change Scheme.Modules.globalSectionsSmul M
      (Scheme.Modules.baseRingToGlobalSections K C 0) ≫ φ = 0
    rw [map_zero, Scheme.Modules.globalSectionsSmul_zero, Limits.zero_comp]

attribute [local instance] homBaseModule

private lemma base_smul_hom {M N : C.Modules} (r : K) (φ : M ⟶ N) :
    r • φ = Scheme.Modules.globalSectionsSmul M
      (Scheme.Modules.baseRingToGlobalSections K C r) ≫ φ :=
  rfl

private lemma base_smul_hom_eq_comp {M N : C.Modules} (r : K) (φ : M ⟶ N) :
    r • φ = φ ≫ Scheme.Modules.globalSectionsSmul N
      (Scheme.Modules.baseRingToGlobalSections K C r) :=
  Scheme.Modules.globalSectionsSmul_naturality φ
    (Scheme.Modules.baseRingToGlobalSections K C r)

/-- Precomposition with a morphism of `𝒪_C`-modules is `K`-linear. -/
@[expose]
def precompHomLinear {M₁ M₀ : C.Modules} (f : M₁ ⟶ M₀) (N : C.Modules) :
    (M₀ ⟶ N) →ₗ[K] (M₁ ⟶ N) where
  toFun φ := f ≫ φ
  map_add' φ₁ φ₂ := Preadditive.comp_add _ _ _ _ _ _
  map_smul' r φ := by
    rw [RingHom.id_apply]
    change f ≫ (Scheme.Modules.globalSectionsSmul M₀
      (Scheme.Modules.baseRingToGlobalSections K C r) ≫ φ) =
      Scheme.Modules.globalSectionsSmul M₁
        (Scheme.Modules.baseRingToGlobalSections K C r) ≫ (f ≫ φ)
    rw [Scheme.Modules.globalSectionsSmul_naturality_assoc]

/-- Postcomposition with a morphism of `𝒪_C`-modules is `K`-linear. -/
@[expose]
def postcompHomLinear (M : C.Modules) {N₁ N₀ : C.Modules} (g : N₁ ⟶ N₀) :
    (M ⟶ N₁) →ₗ[K] (M ⟶ N₀) where
  toFun φ := φ ≫ g
  map_add' φ₁ φ₂ := Preadditive.add_comp _ _ _ _ _ _
  map_smul' r φ := by
    rw [RingHom.id_apply]
    exact Category.assoc _ φ g

/-- Precomposition with the zero morphism induces the zero `K`-linear map on `Hom`. -/
@[simp]
theorem precompHomLinear_zero {M₁ M₀ : C.Modules} (N : C.Modules) :
    precompHomLinear K C (0 : M₁ ⟶ M₀) N = 0 :=
  LinearMap.ext fun _ ↦ by
    dsimp [precompHomLinear]
    exact Limits.zero_comp

/-- Precomposition with the identity morphism induces the identity `K`-linear map on `Hom`. -/
@[simp]
theorem precompHomLinear_id {M : C.Modules} (N : C.Modules) :
    precompHomLinear K C (𝟙 M) N = LinearMap.id :=
  LinearMap.ext fun φ ↦ by
    dsimp [precompHomLinear]
    exact Category.id_comp φ

/-- Postcomposition with the zero morphism induces the zero `K`-linear map on `Hom`. -/
@[simp]
theorem postcompHomLinear_zero (M : C.Modules) {N₁ N₀ : C.Modules} :
    postcompHomLinear K C M (0 : N₁ ⟶ N₀) = 0 :=
  LinearMap.ext fun _ ↦ by
    dsimp [postcompHomLinear]
    exact Limits.comp_zero

/-- Postcomposition with the identity morphism induces the identity `K`-linear map on `Hom`. -/
@[simp]
theorem postcompHomLinear_id (M : C.Modules) {N : C.Modules} :
    postcompHomLinear K C M (𝟙 N) = LinearMap.id :=
  LinearMap.ext fun φ ↦ by
    dsimp [postcompHomLinear]
    exact Category.comp_id φ

/-- Postcomposition with an isomorphism of `𝒪_C`-modules is a `K`-linear equivalence. -/
@[expose]
def postcompHomLinearEquiv (M : C.Modules) {N₁ N₀ : C.Modules} (e : N₁ ≅ N₀) :
    (M ⟶ N₁) ≃ₗ[K] (M ⟶ N₀) :=
  LinearEquiv.ofLinearMap (postcompHomLinear K C M e.hom) (postcompHomLinear K C M e.inv)
    (LinearMap.ext fun φ ↦ by
      dsimp [postcompHomLinear]
      rw [Category.assoc, e.inv_hom_id, Category.comp_id])
    (LinearMap.ext fun φ ↦ by
      dsimp [postcompHomLinear]
      rw [Category.assoc, e.hom_inv_id, Category.comp_id])

/-- Precomposition with an isomorphism of `𝒪_C`-modules is a `K`-linear equivalence. -/
@[expose]
def precompHomLinearEquiv {M₁ M₀ : C.Modules} (e : M₁ ≅ M₀) (N : C.Modules) :
    (M₀ ⟶ N) ≃ₗ[K] (M₁ ⟶ N) :=
  LinearEquiv.ofLinearMap (precompHomLinear K C e.hom N) (precompHomLinear K C e.inv N)
    (LinearMap.ext fun φ ↦ by
      dsimp [precompHomLinear]
      rw [← Category.assoc, e.hom_inv_id, Category.id_comp])
    (LinearMap.ext fun φ ↦ by
      dsimp [precompHomLinear]
      rw [← Category.assoc, e.inv_hom_id, Category.id_comp])

/-- Evaluation on `1 ∈ Γ(C, ⊤)` gives a `K`-linear equivalence
`(𝒪_C ⟶ M) ≃ₗ[K] Γ(M, ⊤)`. -/
private def unitHomBaseLinearEquiv (M : C.Modules) :
    (𝟙_ C.Modules ⟶ M) ≃ₗ[K] Γ(M, ⊤) where
  toFun f := M.unitHomEquivTop f
  invFun t := M.unitHomEquivTop.symm t
  left_inv f := M.unitHomEquivTop.left_inv f
  right_inv t := M.unitHomEquivTop.right_inv t
  map_add' f g := by
    exact (Scheme.Modules.unitHomEquivTop_apply M (f + g)).trans
      (by rw [Scheme.Modules.unitHomEquivTop_apply M f,
        Scheme.Modules.unitHomEquivTop_apply M g]; rfl)
  map_smul' r f := by
    rw [base_smul_hom_eq_comp K C r f, RingHom.id_apply, Scheme.Modules.base_smul_globalSections]
    let f' : SheafOfModules.unit C.ringCatSheaf ⟶ M := f
    have h1 : M.unitHomEquivTop (f' ≫ Scheme.Modules.globalSectionsSmul M
          (Scheme.Modules.baseRingToGlobalSections K C r)) =
        (Scheme.Modules.globalSectionsSmul M
          (Scheme.Modules.baseRingToGlobalSections K C r)).app ⊤ (M.unitHomEquivTop f') :=
      Scheme.Modules.unitHomEquivTop_comp M f' _
    refine h1.trans ?_
    have h := ConcreteCategory.congr_hom (Scheme.Modules.globalSectionsSmul_app M
      (Scheme.Modules.baseRingToGlobalSections K C r) ⊤) (M.unitHomEquivTop f')
    refine h.trans ?_
    change C.presheaf.map (⊤ : C.Opens).leTop.op
        (Scheme.Modules.baseRingToGlobalSections K C r) • M.unitHomEquivTop f' = _
    rw [show (⊤ : C.Opens).leTop = 𝟙 (⊤ : C.Opens) from rfl, op_id, C.presheaf.map_id]
    rfl

/-- For a finite locally free sheaf `E` and any `B : C.Modules`, we have a `K`-linear equivalence
`(E ⟶ B) ≃ₗ[K] H⁰(C, E^\vee ⊗ B)`. -/
def homEquivCohomologyZeroDualTensor (E : FiniteLocallyFreeSheaf C) (B : C.Modules) :
    (E.obj ⟶ B) ≃ₗ[K]
      Scheme.Modules.Cohomology ((FiniteLocallyFreeSheaf.dual E).obj ⊗ B) 0 := by
  have instLocFree : E.obj.IsLocallyFree := E.2.1
  have instFinPres : E.obj.IsFinitePresentation := E.2.2
  have instFinType : E.obj.IsFiniteType :=
    SheafOfModules.instIsFiniteTypeOfIsFinitePresentation E.obj
  have instIsoDualTensor : IsIso (dualTensorIhom (C := C.Modules) E.obj) :=
    Scheme.Modules.isIso_dualTensorIhom_of_isLocallyFree E.obj
  have instIsoApp : IsIso ((dualTensorIhom (C := C.Modules) E.obj).app B) := inferInstance
  have instRightAdj : (ihom E.obj).IsRightAdjoint := (ihom.adjunction E.obj).isRightAdjoint
  have instAdditive : (ihom E.obj).Additive :=
    (ihom E.obj).additive_of_preserves_binary_products
  let e₁ : (E.obj ⟶ B) ≃ₗ[K] (𝟙_ C.Modules ⟶ (ihom E.obj).obj B) :=
    { toEquiv :=
        (precompHomLinearEquiv K C (ρ_ E.obj) B).toEquiv.trans
          ((ihom.adjunction E.obj).homEquiv (𝟙_ C.Modules) B)
      map_add' := fun f g ↦ by
        change ((ihom.adjunction E.obj).homEquiv (𝟙_ C.Modules) B) ((ρ_ E.obj).hom ≫ (f + g)) =
          ((ihom.adjunction E.obj).homEquiv (𝟙_ C.Modules) B) ((ρ_ E.obj).hom ≫ f) +
            ((ihom.adjunction E.obj).homEquiv (𝟙_ C.Modules) B) ((ρ_ E.obj).hom ≫ g)
        rw [Preadditive.comp_add, Adjunction.homEquiv_apply, Adjunction.homEquiv_apply,
          Adjunction.homEquiv_apply, Functor.map_add, Preadditive.comp_add]
      map_smul' := fun r f ↦ by
        change ((ihom.adjunction E.obj).homEquiv (𝟙_ C.Modules) B) ((ρ_ E.obj).hom ≫ (r • f)) =
          r • ((ihom.adjunction E.obj).homEquiv (𝟙_ C.Modules) B) ((ρ_ E.obj).hom ≫ f)
        rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply, base_smul_hom_eq_comp K C r f,
          ← Category.assoc, Functor.map_comp, Scheme.Modules.ihom_map_globalSectionsSmul,
          base_smul_hom_eq_comp K C r, Category.assoc] }
  let e₂ : (𝟙_ C.Modules ⟶ (ihom E.obj).obj B) ≃ₗ[K]
      (𝟙_ C.Modules ⟶ (FiniteLocallyFreeSheaf.dual E).obj ⊗ B) :=
    postcompHomLinearEquiv K C (𝟙_ C.Modules)
      (asIso ((dualTensorIhom (C := C.Modules) E.obj).app B)).symm
  exact e₁.trans (e₂.trans ((unitHomBaseLinearEquiv K C _).trans
    (Scheme.Modules.cohomologyZeroBaseLinearEquiv K C _).symm))

end HomModule

/-! ### Section 2: Classification of morphisms between divisor sheaves -/

section DivisorHom

variable {K : Type u} [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))]

attribute [local instance] homBaseModule

variable [IsIntegral C]

local instance instNonemptyTopDiv : Nonempty (⊤ : C.Opens) :=
  ⟨⟨genericPoint C, trivial⟩⟩

variable [IsNoetherian C]
  [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]

/-- Complement of the finite support of a Weil divisor on a curve. -/
private def supportCompl (hdim : ∀ y : C, coheight y ≤ 1) (D : SchemeWeilDivisor C) : C.Opens :=
  ⟨(⋃ y ∈ D.support, ({(y : C)} : Set C))ᶜ,
    (Set.Finite.isClosed_biUnion D.support.finite_toSet fun y _ ↦
      isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
        hdim y.property).isOpen_compl⟩

omit [AlgebraicGeometry.IsNoetherian C]
  [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))] in
private lemma genericPoint_mem_supportCompl (hdim : ∀ y : C, coheight y ≤ 1)
    (D : SchemeWeilDivisor C) : genericPoint C ∈ supportCompl hdim D := by
  intro hmem
  simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hmem
  obtain ⟨y, _, hy⟩ := hmem
  have h0 : Order.coheight (y : C) = 0 :=
    hy ▸ Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
  have h1 : Order.coheight (y : C) = 1 := y.property
  rw [h0] at h1
  exact zero_ne_one h1

omit [AlgebraicGeometry.IsNoetherian C]
  [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))] in
private lemma nonempty_supportCompl (hdim : ∀ y : C, coheight y ≤ 1)
    (D : SchemeWeilDivisor C) : Nonempty (supportCompl hdim D) :=
  ⟨⟨genericPoint C, genericPoint_mem_supportCompl hdim D⟩⟩

omit [AlgebraicGeometry.IsIntegral C] [AlgebraicGeometry.IsNoetherian C]
  [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))] in
private lemma coeff_eq_zero_of_mem_supportCompl (hdim : ∀ y : C, coheight y ≤ 1)
    (D : SchemeWeilDivisor C) (y : CodimensionOnePoint C)
    (hy : (y : C) ∈ supportCompl hdim D) : WeilDivisor.coeff D y = 0 := by
  by_contra hne
  apply hy
  exact Set.mem_biUnion (Finsupp.mem_support_iff.mpr hne) rfl

/-- The constant rational function `1` viewed as a section of `𝒪_C(D)` off `supp(D)`. -/
private def unitSectionOffSupport (hdim : ∀ y : C, coheight y ≤ 1) (D : SchemeWeilDivisor C) :
    Γ(sheaf D, supportCompl hdim D) :=
  have : Nonempty (supportCompl hdim D) := nonempty_supportCompl hdim D
  sectionMk ((Scheme.rationalFunctionsEquiv _).symm 1) <|
    mem_sections.mpr fun y hy ↦ Or.inr <| by
      rw [LinearEquiv.apply_symm_apply, Scheme.ord_one, Pi.zero_apply,
        coeff_eq_zero_of_mem_supportCompl hdim D y hy, neg_zero]

private lemma rationalFunctionsEquiv_unitSectionOffSupport (hdim : ∀ y : C, coheight y ≤ 1)
    (D : SchemeWeilDivisor C) :
    have : Nonempty (supportCompl hdim D) := nonempty_supportCompl hdim D
    Scheme.rationalFunctionsEquiv (supportCompl hdim D)
      ((sheafι D).app (supportCompl hdim D) (unitSectionOffSupport hdim D)) = 1 := by
  dsimp only [unitSectionOffSupport]
  rw [sheafι_app_sectionMk, LinearEquiv.apply_symm_apply]

/-- The rational function associated to a morphism `φ : 𝒪_C(D₁) ⟶ 𝒪_C(D₀)`. -/
private def rationalCoeff (hdim : ∀ y : C, coheight y ≤ 1) {D₁ D₀ : SchemeWeilDivisor C}
    (φ : sheaf D₁ ⟶ sheaf D₀) : C.functionField :=
  have : Nonempty (supportCompl hdim D₁) := nonempty_supportCompl hdim D₁
  Scheme.rationalFunctionsEquiv (supportCompl hdim D₁)
    ((sheafι D₀).app (supportCompl hdim D₁) (φ.app (supportCompl hdim D₁)
      (unitSectionOffSupport hdim D₁)))

/-- Every morphism `φ : 𝒪_C(D₁) ⟶ 𝒪_C(D₀)` is multiplication by `rationalCoeff hdim φ`
inside the sheaf of rational functions `𝒦_C`. -/
private lemma comp_sheafι_eq_rationalFunctionsMul (hdim : ∀ y : C, coheight y ≤ 1)
    {D₁ D₀ : SchemeWeilDivisor C} (φ : sheaf D₁ ⟶ sheaf D₀) :
    φ ≫ sheafι D₀ =
      sheafι D₁ ≫ Scheme.rationalFunctionsMul C (rationalCoeff hdim φ) := by
  let U₀ := supportCompl hdim D₁
  have instNonemptyU₀ : Nonempty U₀ := nonempty_supportCompl hdim D₁
  refine Scheme.Modules.hom_ext _ _ fun W ↦ ?_
  ext s
  rcases isEmpty_or_nonempty W with hEmpty | hNonempty
  · have hbot : W = ⊥ := by ext z; simpa using fun hz ↦ hEmpty.elim ⟨z, hz⟩
    have instSubsingleton := Scheme.subsingleton_rationalFunctions W hbot
    exact Subsingleton.elim _ _
  · let V : C.Opens := W ⊓ U₀
    have hneV : Nonempty V :=
      ⟨⟨genericPoint C, Scheme.genericPoint_mem W, genericPoint_mem_supportCompl hdim D₁⟩⟩
    have hiVW : V ≤ W := inf_le_left
    have hiVU : V ≤ U₀ := inf_le_right
    apply (Scheme.rationalFunctionsEquiv W).injective
    rw [← Scheme.rationalFunctionsEquiv_map (homOfLE hiVW),
      ← Scheme.rationalFunctionsEquiv_map (homOfLE hiVW)]
    have hnatL := (φ ≫ sheafι D₀).mapPresheaf.naturality_apply (homOfLE hiVW).op s
    have hnatR := (sheafι D₁ ≫ Scheme.rationalFunctionsMul C
        (rationalCoeff hdim φ)).mapPresheaf.naturality_apply (homOfLE hiVW).op s
    change (φ ≫ sheafι D₀).app V _ =
      (Scheme.rationalFunctions C).presheaf.map (homOfLE hiVW).op ((φ ≫ sheafι D₀).app W s)
      at hnatL
    change (sheafι D₁ ≫ Scheme.rationalFunctionsMul C (rationalCoeff hdim φ)).app V _ =
      (Scheme.rationalFunctions C).presheaf.map (homOfLE hiVW).op
        ((sheafι D₁ ≫ Scheme.rationalFunctionsMul C (rationalCoeff hdim φ)).app W s)
      at hnatR
    rw [← hnatL, ← hnatR]
    let s' : Γ(sheaf D₁, V) := (sheaf D₁).presheaf.map (homOfLE hiVW).op s
    have hs'_mem : (sheafι D₁).app V s' ∈ sections (0 : SchemeWeilDivisor C) V := by
      rw [sections_congr (D := 0) (E := D₁) fun y hy ↦ by
        simp [coeff_eq_zero_of_mem_supportCompl hdim D₁ y (hiVU hy)]]
      exact sheafι_app_mem D₁ V s'
    obtain ⟨r, hr⟩ := (mem_sections_zero_iff (fun y _ ↦ hdim y) _).mp hs'_mem
    have hs'_eq : s' = r • (sheaf D₁).presheaf.map (homOfLE hiVU).op
        (unitSectionOffSupport hdim D₁) := by
      apply sheafι_app_injective D₁ V
      apply (Scheme.rationalFunctionsEquiv V).injective
      rw [← hr, Scheme.rationalFunctionsEquiv_toRationalFunctions_app,
        Scheme.Modules.Hom.app_smul, map_smul]
      have hnat1 := (sheafι D₁).mapPresheaf.naturality_apply (homOfLE hiVU).op
        (unitSectionOffSupport hdim D₁)
      change (sheafι D₁).app V _ =
        (Scheme.rationalFunctions C).presheaf.map (homOfLE hiVU).op
          ((sheafι D₁).app U₀ (unitSectionOffSupport hdim D₁)) at hnat1
      rw [hnat1, Scheme.rationalFunctionsEquiv_map]
      dsimp only [U₀]
      rw [rationalFunctionsEquiv_unitSectionOffSupport hdim D₁, Algebra.smul_def, mul_one]
      rfl
    have hLHS : Scheme.rationalFunctionsEquiv V ((φ ≫ sheafι D₀).app V s') =
        C.germToFunctionField V r * rationalCoeff hdim φ := by
      rw [hs'_eq, Scheme.Modules.Hom.app_smul, map_smul]
      have hnat2 := (φ ≫ sheafι D₀).mapPresheaf.naturality_apply (homOfLE hiVU).op
        (unitSectionOffSupport hdim D₁)
      change (φ ≫ sheafι D₀).app V _ =
        (Scheme.rationalFunctions C).presheaf.map (homOfLE hiVU).op
          ((φ ≫ sheafι D₀).app U₀ (unitSectionOffSupport hdim D₁)) at hnat2
      rw [hnat2, Scheme.rationalFunctionsEquiv_map]
      change C.germToFunctionField V r * rationalCoeff hdim φ = _
      rfl
    have hRHS : Scheme.rationalFunctionsEquiv V
        ((sheafι D₁ ≫ Scheme.rationalFunctionsMul C (rationalCoeff hdim φ)).app V s') =
        rationalCoeff hdim φ * C.germToFunctionField V r := by
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.rationalFunctionsEquiv_rationalFunctionsMul_app, ← hr,
        Scheme.rationalFunctionsEquiv_toRationalFunctions_app]
    rw [hLHS, hRHS, mul_comm]

private lemma rationalCoeff_eq_of_comp_sheafι (hdim : ∀ y : C, coheight y ≤ 1)
    {D₁ D₀ : SchemeWeilDivisor C} (φ : sheaf D₁ ⟶ sheaf D₀) (g : C.functionField)
    (h : φ ≫ sheafι D₀ = sheafι D₁ ≫ Scheme.rationalFunctionsMul C g) :
    rationalCoeff hdim φ = g := by
  let U₀ := supportCompl hdim D₁
  have instNonemptyU₀ : Nonempty U₀ := nonempty_supportCompl hdim D₁
  have h1 := ConcreteCategory.congr_hom (congrArg (fun ψ ↦ Scheme.Modules.Hom.app ψ U₀) h)
    (unitSectionOffSupport hdim D₁)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h1
  have h2 := congrArg (Scheme.rationalFunctionsEquiv U₀) h1
  rw [Scheme.rationalFunctionsEquiv_rationalFunctionsMul_app,
    rationalFunctionsEquiv_unitSectionOffSupport hdim D₁, mul_one] at h2
  exact h2

private lemma rationalCoeff_zero (hdim : ∀ y : C, coheight y ≤ 1)
    (D₁ D₀ : SchemeWeilDivisor C) :
    rationalCoeff hdim (0 : sheaf D₁ ⟶ sheaf D₀) = 0 := by
  let U₀ := supportCompl hdim D₁
  have instNonemptyU₀ : Nonempty U₀ := nonempty_supportCompl hdim D₁
  change Scheme.rationalFunctionsEquiv U₀ ((sheafι D₀).app U₀
    ((0 : sheaf D₁ ⟶ sheaf D₀).app U₀ (unitSectionOffSupport hdim D₁))) = 0
  have h0 : (0 : sheaf D₁ ⟶ sheaf D₀).app U₀ (unitSectionOffSupport hdim D₁) = 0 := rfl
  rw [h0, map_zero, map_zero]

private lemma rationalCoeff_comp (hdim : ∀ y : C, coheight y ≤ 1)
    {D₂ D₁ D₀ : SchemeWeilDivisor C}
    (φ : sheaf D₂ ⟶ sheaf D₁) (ψ : sheaf D₁ ⟶ sheaf D₀) :
    rationalCoeff hdim (φ ≫ ψ) = rationalCoeff hdim ψ * rationalCoeff hdim φ := by
  apply rationalCoeff_eq_of_comp_sheafι hdim (φ ≫ ψ)
  rw [Category.assoc, comp_sheafι_eq_rationalFunctionsMul hdim ψ, ← Category.assoc,
    comp_sheafι_eq_rationalFunctionsMul hdim φ, Category.assoc, Scheme.rationalFunctionsMul_mul]

/-- The rational function of `φ : 𝒪_C(D₁) ⟶ 𝒪_C(D₀)` is a global section of
`𝒪_C(D₀ - D₁)`. -/
private lemma rationalCoeff_mem_sections_sub (hdim : ∀ y : C, coheight y ≤ 1)
    {D₁ D₀ : SchemeWeilDivisor C} (φ : sheaf D₁ ⟶ sheaf D₀) :
    (Scheme.rationalFunctionsEquiv (⊤ : C.Opens)).symm (rationalCoeff hdim φ) ∈
      sections (D₀ - D₁) ⊤ := by
  refine mem_sections.mpr fun y _ ↦ ?_
  rw [LinearEquiv.apply_symm_apply]
  by_cases hg : rationalCoeff hdim φ = 0
  · exact Or.inl hg
  · refine Or.inr ?_
    obtain ⟨U, hyU, h, hh⟩ :=
      isLocallyPrincipal_iff.mp (isLocallyPrincipal_of_forall_coheight_le_one hdim D₁) (y : C)
    have instNonemptyU : Nonempty U := ⟨⟨y, hyU⟩⟩
    have ha := inv_localEquation_mem_sections (D := D₁) (U := U) hh
    let s : Γ(sheaf D₁, U) := sectionMk _ ha
    have hmem := mem_sections.mp (sheafι_app_mem D₀ U (φ.app U s)) y hyU
    have heq : Scheme.rationalFunctionsEquiv U ((sheafι D₀).app U (φ.app U s)) =
        rationalCoeff hdim φ *
          ((Additive.toMul h : C.functionFieldˣ) : C.functionField)⁻¹ := by
      have h1 := ConcreteCategory.congr_hom
        (congrArg (fun ψ ↦ Scheme.Modules.Hom.app ψ U)
          (comp_sheafι_eq_rationalFunctionsMul hdim φ)) s
      simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h1
      rw [h1, Scheme.rationalFunctionsEquiv_rationalFunctionsMul_app,
        sheafι_app_sectionMk, LinearEquiv.apply_symm_apply]
    have hprod_ne : rationalCoeff hdim φ *
        ((Additive.toMul h : C.functionFieldˣ) : C.functionField)⁻¹ ≠ 0 :=
      mul_ne_zero hg (inv_ne_zero (Units.ne_zero _))
    rw [heq] at hmem
    have hineq := hmem.resolve_left hprod_ne
    rw [Scheme.ord_mul hg (inv_ne_zero (Units.ne_zero _)), Scheme.ord_inv, ← orderAt_apply,
      ← hh y hyU] at hineq
    rw [WeilDivisor.coeff_sub]
    omega

/-- Any nonzero morphism `φ : 𝒪_C(D₁) ⟶ 𝒪_C(D₀)` factors as
`sheafMul g D₁ ≫ sheafHomOfLE hle`. -/
private lemma eq_sheafMul_comp_sheafHomOfLE (hdim : ∀ y : C, coheight y ≤ 1)
    {D₁ D₀ : SchemeWeilDivisor C} (φ : sheaf D₁ ⟶ sheaf D₀)
    (hg : rationalCoeff hdim φ ≠ 0) :
    let g : Additive C.functionFieldˣ := Additive.ofMul (Units.mk0 (rationalCoeff hdim φ) hg)
    ∃ hle : D₁ - (WeilDivisor.OrderSystem.ofScheme C).principalDivisor g ≤ D₀,
      φ = sheafMul g D₁ ≫ sheafHomOfLE hle := by
  intro g
  have hmem := mem_sections.mp (rationalCoeff_mem_sections_sub hdim φ)
  have hle : D₁ - (WeilDivisor.OrderSystem.ofScheme C).principalDivisor g ≤ D₀ := by
    intro y
    have hy := (hmem y trivial).resolve_left (by simpa using hg)
    rw [LinearEquiv.apply_symm_apply, WeilDivisor.coeff_sub] at hy
    change WeilDivisor.coeff (D₁ - (WeilDivisor.OrderSystem.ofScheme C).principalDivisor g) y ≤
      WeilDivisor.coeff D₀ y
    rw [WeilDivisor.coeff_sub, WeilDivisor.OrderSystem.coeff_principalDivisor,
      WeilDivisor.OrderSystem.ofScheme_ord, orderAt_apply]
    change WeilDivisor.coeff D₁ y - C.ord (rationalCoeff hdim φ) y ≤ WeilDivisor.coeff D₀ y
    omega
  refine ⟨hle, ?_⟩
  rw [← cancel_mono (sheafι D₀), Category.assoc, sheafHomOfLE_ι, sheafMul_ι]
  exact comp_sheafι_eq_rationalFunctionsMul hdim φ

/-- A morphism `φ : 𝒪_C(D₁) ⟶ 𝒪_C(D₀)` with `rationalCoeff hdim φ = 0` is zero. -/
private lemma eq_zero_of_rationalCoeff_eq_zero (hdim : ∀ y : C, coheight y ≤ 1)
    {D₁ D₀ : SchemeWeilDivisor C} (φ : sheaf D₁ ⟶ sheaf D₀)
    (hg : rationalCoeff hdim φ = 0) : φ = 0 := by
  rw [← cancel_mono (sheafι D₀), Limits.zero_comp,
    comp_sheafι_eq_rationalFunctionsMul hdim φ, hg]
  refine Scheme.Modules.hom_ext _ _ fun W ↦ ?_
  ext s
  rcases isEmpty_or_nonempty W with hEmpty | hNonempty
  · have hbot : W = ⊥ := by ext z; simpa using fun hz ↦ hEmpty.elim ⟨z, hz⟩
    have instSubsingleton := Scheme.subsingleton_rationalFunctions W hbot
    exact Subsingleton.elim _ _
  · apply (Scheme.rationalFunctionsEquiv W).injective
    simp [Scheme.rationalFunctionsEquiv_rationalFunctionsMul_app]

/-- `K`-linear equivalence `(𝒪_C(D₁) ⟶ 𝒪_C(D₀)) ≃ₗ[K] Γ(𝒪_C(D₀ - D₁), ⊤)`. -/
def homSheafEquivGlobalSections
    (hdim : ∀ y : C, coheight y ≤ 1) (D₁ D₀ : SchemeWeilDivisor C) :
    (sheaf D₁ ⟶ sheaf D₀) ≃ₗ[K] Γ(sheaf (D₀ - D₁), ⊤) where
  toFun φ := sectionMk
    ((Scheme.rationalFunctionsEquiv (⊤ : C.Opens)).symm (rationalCoeff hdim φ))
    (rationalCoeff_mem_sections_sub hdim φ)
  invFun s :=
    let g := Scheme.rationalFunctionsEquiv (⊤ : C.Opens) ((sheafι (D₀ - D₁)).app ⊤ s)
    sheafLift D₀ (sheafι D₁ ≫ Scheme.rationalFunctionsMul C g) fun U a ↦ by
      refine mem_sections.mpr fun y hy ↦ ?_
      have instNonemptyU : Nonempty U := ⟨⟨y, hy⟩⟩
      simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.rationalFunctionsEquiv_rationalFunctionsMul_app]
      by_cases hg : g = 0
      · exact Or.inl (by rw [hg, zero_mul])
      · by_cases ha : Scheme.rationalFunctionsEquiv U ((sheafι D₁).app U a) = 0
        · exact Or.inl (by rw [ha, mul_zero])
        · refine Or.inr ?_
          have h1 :=
            (mem_sections.mp (sheafι_app_mem (D₀ - D₁) ⊤ s) y trivial).resolve_left hg
          have h2 := (mem_sections.mp (sheafι_app_mem D₁ U a) y hy).resolve_left ha
          rw [WeilDivisor.coeff_sub] at h1
          change -(WeilDivisor.coeff D₀ y - WeilDivisor.coeff D₁ y) ≤ C.ord g y at h1
          rw [Scheme.ord_mul hg ha]
          omega
  map_add' φ₁ φ₂ := by
    let U₀ := supportCompl hdim D₁
    have instNonemptyU₀ : Nonempty U₀ := nonempty_supportCompl hdim D₁
    apply sheafι_app_injective (D₀ - D₁) ⊤
    apply (Scheme.rationalFunctionsEquiv (⊤ : C.Opens)).injective
    simp only [map_add, sheafι_app_sectionMk, LinearEquiv.apply_symm_apply]
    change Scheme.rationalFunctionsEquiv U₀ ((sheafι D₀).app U₀
        (φ₁.app U₀ (unitSectionOffSupport hdim D₁) +
          φ₂.app U₀ (unitSectionOffSupport hdim D₁))) = _
    rw [map_add, map_add]
    rfl
  map_smul' r φ := by
    let U₀ := supportCompl hdim D₁
    have instNonemptyU₀ : Nonempty U₀ := nonempty_supportCompl hdim D₁
    apply sheafι_app_injective (D₀ - D₁) ⊤
    apply (Scheme.rationalFunctionsEquiv (⊤ : C.Opens)).injective
    simp only [RingHom.id_apply, Scheme.Modules.base_smul_globalSections,
      Scheme.Modules.Hom.app_smul, map_smul, sheafι_app_sectionMk, LinearEquiv.apply_symm_apply]
    have hsmul : (r • φ).app U₀ (unitSectionOffSupport hdim D₁) =
        C.presheaf.map U₀.leTop.op (Scheme.Modules.baseRingToGlobalSections K C r) •
          φ.app U₀ (unitSectionOffSupport hdim D₁) := by
      rw [base_smul_hom_eq_comp K C r φ, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
      exact ConcreteCategory.congr_hom (Scheme.Modules.globalSectionsSmul_app (sheaf D₀)
        (Scheme.Modules.baseRingToGlobalSections K C r) U₀) _
    change Scheme.rationalFunctionsEquiv U₀
        ((sheafι D₀).app U₀ ((r • φ).app U₀ (unitSectionOffSupport hdim D₁))) = _
    rw [hsmul, Scheme.Modules.Hom.app_smul, map_smul]
    change C.germToFunctionField U₀
        (C.presheaf.map U₀.leTop.op (Scheme.Modules.baseRingToGlobalSections K C r)) *
          rationalCoeff hdim φ =
      C.germToFunctionField ⊤ (Scheme.Modules.baseRingToGlobalSections K C r) *
        rationalCoeff hdim φ
    congr 1
    exact C.presheaf.germ_res_apply U₀.leTop (genericPoint C)
      (genericPoint_mem_supportCompl hdim D₁) (Scheme.Modules.baseRingToGlobalSections K C r)
  left_inv φ := by
    rw [← cancel_mono (sheafι D₀), sheafLift_ι, sheafι_app_sectionMk,
      LinearEquiv.apply_symm_apply]
    exact (comp_sheafι_eq_rationalFunctionsMul hdim φ).symm
  right_inv s := by
    apply sheafι_app_injective (D₀ - D₁) ⊤
    apply (Scheme.rationalFunctionsEquiv (⊤ : C.Opens)).injective
    rw [sheafι_app_sectionMk, LinearEquiv.apply_symm_apply]
    exact rationalCoeff_eq_of_comp_sheafι hdim _ _ (sheafLift_ι _ _ _)

/-- `K`-linear equivalence `(𝒪_C(D₁) ⟶ 𝒪_C(D₀)) ≃ₗ[K] H⁰(C, 𝒪_C(D₀ - D₁))`. -/
def homSheafEquivCohomologyZero
    (hdim : ∀ y : C, coheight y ≤ 1) (D₁ D₀ : SchemeWeilDivisor C) :
    (sheaf D₁ ⟶ sheaf D₀) ≃ₗ[K] Scheme.Modules.Cohomology (sheaf (D₀ - D₁)) 0 :=
  (homSheafEquivGlobalSections (K := K) hdim D₁ D₀).trans
    (Scheme.Modules.cohomologyZeroBaseLinearEquiv K C (sheaf (D₀ - D₁))).symm

private lemma rationalFunctionsEquiv_homSheafEquivCohomologyZero
    (hdim : ∀ y : C, coheight y ≤ 1) {D₁ D₀ : SchemeWeilDivisor C}
    (φ : sheaf D₁ ⟶ sheaf D₀) :
    Scheme.rationalFunctionsEquiv (⊤ : C.Opens)
        ((sheafι (D₀ - D₁)).app ⊤
          (Scheme.Modules.cohomologyZeroEquiv _
            (homSheafEquivCohomologyZero (K := K) hdim D₁ D₀ φ))) =
      rationalCoeff hdim φ := by
  rw [← Scheme.Modules.cohomologyZeroBaseLinearEquiv_apply K C, homSheafEquivCohomologyZero,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  change Scheme.rationalFunctionsEquiv (⊤ : C.Opens)
      ((sheafι (D₀ - D₁)).app ⊤ (sectionMk _ _)) = _
  rw [sheafι_app_sectionMk, LinearEquiv.apply_symm_apply]

end DivisorHom

/-! ### Section 3: Principal-parts multiplication and `repartitionToCohomologyOne_sheafMul` -/

section PrincipalPartsMul

variable {K : Type u} [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))]
  [IsIntegral C] [IsNoetherian C]
  [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]

/-- Multiplication by a rational function on `K(C)` as a stalk-linear endomorphism. -/
private def mulFunctionFieldLinear (x : CodimensionOnePoint C) (f : C.functionField) :
    C.functionField →ₗ[C.presheaf.stalk (x : C)] C.functionField where
  toFun u := f * u
  map_add' u v := mul_add f u v
  map_smul' r u := by
    simp only [RingHom.id_apply, Algebra.smul_def]
    ring

/-- Local principal-part map induced by multiplication by a nonzero rational function `g`. -/
private def principalPartMul (g : Additive C.functionFieldˣ) (D : SchemeWeilDivisor C)
    (x : CodimensionOnePoint C) :
    PrincipalPart D x →ₗ[C.presheaf.stalk (x : C)]
      PrincipalPart (D - (WeilDivisor.OrderSystem.ofScheme C).principalDivisor g) x :=
  Submodule.mapQ (stalkSubmodule D x)
    (stalkSubmodule (D - (WeilDivisor.OrderSystem.ofScheme C).principalDivisor g) x)
    (mulFunctionFieldLinear x ((Additive.toMul g : C.functionFieldˣ) : C.functionField)) <| by
    intro u hu
    rw [Submodule.mem_comap, mem_stalkSubmodule]
    rcases mem_stalkSubmodule.mp hu with rfl | hord
    · exact Or.inl (by simp [mulFunctionFieldLinear])
    · by_cases hu0 : u = 0
      · exact Or.inl (by simp [mulFunctionFieldLinear, hu0])
      · refine Or.inr ?_
        change -WeilDivisor.coeff
            (D - (WeilDivisor.OrderSystem.ofScheme C).principalDivisor g) x ≤
          C.ord (((Additive.toMul g : C.functionFieldˣ) : C.functionField) * u) x
        rw [WeilDivisor.coeff_sub, WeilDivisor.OrderSystem.coeff_principalDivisor,
          WeilDivisor.OrderSystem.ofScheme_ord, orderAt_apply,
          Scheme.ord_mul (Units.ne_zero _) hu0]
        omega

private lemma principalPartMul_mk (g : Additive C.functionFieldˣ) (D : SchemeWeilDivisor C)
    (x : CodimensionOnePoint C) (u : C.functionField) :
    principalPartMul g D x (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (((Additive.toMul g : C.functionFieldˣ) : C.functionField) * u) :=
  rfl

private def principalPartsMulApp (g : Additive C.functionFieldˣ) (D : SchemeWeilDivisor C)
    (U : C.Opens) :
    Γ(principalParts D, U) →+
      Γ(principalParts (D - (WeilDivisor.OrderSystem.ofScheme C).principalDivisor g), U) :=
  (principalPartsSectionsEquiv _ U).symm.toAddMonoidHom.comp <|
    (DFinsupp.mapRange.addMonoidHom fun (x : {x : CodimensionOnePoint C // (x : C) ∈ U}) ↦
      (principalPartMul g D x.1).toAddMonoidHom).comp
      (principalPartsSectionsEquiv D U).toAddMonoidHom

private lemma principalPartsMulApp_apply (g : Additive C.functionFieldˣ) (D : SchemeWeilDivisor C)
    (U : C.Opens) (s : Γ(principalParts D, U))
    (x : {x : CodimensionOnePoint C // (x : C) ∈ U}) :
    principalPartsSectionsEquiv _ U (principalPartsMulApp g D U s) x =
      principalPartMul g D x.1 (principalPartsSectionsEquiv D U s x) := by
  simp only [principalPartsMulApp, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe]
  change principalPartsSectionsEquiv _ U ((principalPartsSectionsEquiv _ U).symm _) x = _
  rw [AddEquiv.apply_symm_apply]
  rfl

/-- Morphism of principal-parts sheaves induced by multiplication by a nonzero rational
function `g`. -/
private def principalPartsMul (g : Additive C.functionFieldˣ) (D : SchemeWeilDivisor C) :
    principalParts D ⟶
      principalParts (D - (WeilDivisor.OrderSystem.ofScheme C).principalDivisor g) :=
  ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom (principalPartsMulApp g D U.unop)
      naturality {U V} i := by
        ext s
        apply (principalPartsSectionsEquiv _ V.unop).injective
        apply DFinsupp.ext
        intro x
        change principalPartsSectionsEquiv _ V.unop
            (principalPartsMulApp g D V.unop ((principalParts D).presheaf.map i s)) x =
          principalPartsSectionsEquiv _ V.unop
            ((principalParts _).presheaf.map i (principalPartsMulApp g D U.unop s)) x
        erw [principalPartsMulApp_apply, principalParts_presheaf_map_apply,
          principalParts_presheaf_map_apply, principalPartsMulApp_apply] }
    (by
      intro U r s
      apply (principalPartsSectionsEquiv _ U.unop).injective
      apply DFinsupp.ext
      intro x
      change principalPartsSectionsEquiv _ U.unop
          (principalPartsMulApp g D U.unop ((show Γ(C, U.unop) from r) •
            (show Γ(principalParts D, U.unop) from s))) x =
        principalPartsSectionsEquiv _ U.unop
          ((show Γ(C, U.unop) from r) • principalPartsMulApp g D U.unop s) x
      erw [principalPartsMulApp_apply, principalPartsSectionsEquiv_smul_apply,
        principalPartsSectionsEquiv_smul_apply, principalPartsMulApp_apply, map_smul])⟩

private lemma principalPartsMul_app_apply (g : Additive C.functionFieldˣ) (D : SchemeWeilDivisor C)
    (U : C.Opens) (s : Γ(principalParts D, U))
    (x : {x : CodimensionOnePoint C // (x : C) ∈ U}) :
    principalPartsSectionsEquiv _ U ((principalPartsMul g D).app U s) x =
      principalPartMul g D x.1 (principalPartsSectionsEquiv D U s x) :=
  principalPartsMulApp_apply g D U s x

private lemma toPrincipalParts_principalPartsMul (g : Additive C.functionFieldˣ)
    (D : SchemeWeilDivisor C) :
    toPrincipalParts D ≫ principalPartsMul g D =
      Scheme.rationalFunctionsMul C
        ((Additive.toMul g : C.functionFieldˣ) : C.functionField) ≫
        toPrincipalParts (D - (WeilDivisor.OrderSystem.ofScheme C).principalDivisor g) := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  ext s
  apply (principalPartsSectionsEquiv _ U).injective
  apply DFinsupp.ext
  intro x
  have instNonemptyU : Nonempty U := ⟨⟨x.1, x.2⟩⟩
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    principalPartsMul_app_apply, toPrincipalParts_app_apply, principalPartAt_eq,
    principalPartMul_mk, Scheme.rationalFunctionsEquiv_rationalFunctionsMul_app]

private def principalPartsShortComplexMapMul (g : Additive C.functionFieldˣ)
    (D : SchemeWeilDivisor C) :
    principalPartsShortComplex D ⟶
      principalPartsShortComplex
        (D - (WeilDivisor.OrderSystem.ofScheme C).principalDivisor g) where
  τ₁ := sheafMul g D
  τ₂ := Scheme.rationalFunctionsMul C ((Additive.toMul g : C.functionFieldˣ) : C.functionField)
  τ₃ := principalPartsMul g D
  comm₁₂ := sheafMul_ι g D
  comm₂₃ := (toPrincipalParts_principalPartsMul g D).symm

private lemma principalPartsBoundary_sheafMul
    (hclosed : ∀ x : CodimensionOnePoint C, IsClosed ({(x : C)} : Set C))
    (g : Additive C.functionFieldˣ) (D : SchemeWeilDivisor C) (p : Γ(principalParts D, ⊤)) :
    Scheme.Modules.cohomologyMapBaseLinear K C (sheafMul g D) 1
        (principalPartsBoundary K hclosed D p) =
      principalPartsBoundary K hclosed _ ((principalPartsMul g D).app ⊤ p) := by
  rw [Scheme.Modules.cohomologyMapBaseLinear_apply,
    TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor_map,
    principalPartsBoundary_apply, principalPartsBoundary_apply]
  have hn := Scheme.Modules.cohomologyδ_naturality
    (principalPartsShortComplex_shortExact hclosed D)
    (principalPartsShortComplex_shortExact hclosed _)
    (principalPartsShortComplexMapMul g D) 0 1 rfl
    ((Scheme.Modules.cohomologyZeroBaseLinearEquiv K C (principalParts D)).symm p)
  rw [show (principalPartsShortComplexMapMul g D).τ₁ = sheafMul g D from rfl,
    show (principalPartsShortComplexMapMul g D).τ₃ = principalPartsMul g D from rfl] at hn
  erw [hn]
  congr 1
  apply (Scheme.Modules.cohomologyZeroBaseLinearEquiv K C (principalParts _)).injective
  have hm (z : Scheme.Modules.Cohomology (principalParts D) 0) :
      Scheme.Modules.cohomologyMap (principalPartsMul g D) 0 z =
        Scheme.Modules.cohomologyMapBaseLinear K C (principalPartsMul g D) 0 z := by
    rw [Scheme.Modules.cohomologyMapBaseLinear_apply,
      TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor_map]
    rfl
  erw [hm, Scheme.Modules.cohomologyZeroBaseLinearEquiv_naturality,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Multiplication by `g` on `H¹(C, 𝒪_C(D))` corresponds to `repartitionMul` on repartitions. -/
private lemma repartitionToCohomologyOne_sheafMul [C.IsSeparated]
    (hex : ValuativeCriterion.Existence (C ↘ Spec (.of K)))
    (hdim : ∀ x : C, coheight x ≤ 1) (hF : IsFunctionField K C.functionField)
    (g : Additive C.functionFieldˣ) (D : SchemeWeilDivisor C)
    (a : repartitionSpace K C.functionField) :
    Scheme.Modules.cohomologyMapBaseLinear K C (sheafMul g D) 1
        (repartitionToCohomologyOne hex hdim D a) =
      repartitionToCohomologyOne hex hdim _
        (repartitionMul hF ((Additive.toMul g : C.functionFieldˣ) : C.functionField) a) := by
  rw [repartitionToCohomologyOne_apply, repartitionToCohomologyOne_apply,
    principalPartsBoundary_sheafMul]
  congr 1
  apply (principalPartsSectionsEquiv
    (D - (WeilDivisor.OrderSystem.ofScheme C).principalDivisor g) ⊤).injective
  apply DFinsupp.ext
  intro x
  rw [principalPartsMul_app_apply, repartitionToPrincipalParts_apply,
    repartitionToPrincipalParts_apply, principalPartMul_mk]
  exact congrArg Submodule.Quotient.mk
    (congrFun (coe_repartitionMul_apply hF _ a) (C.toPlace (k := K) (x.1 : C))).symm

end PrincipalPartsMul

/-! ### Section 4: Natural Serre duality on divisor sheaves and iterated biproducts -/

section NaturalDuality

variable {K : Type u} [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))]

attribute [local instance] homBaseModule

variable [IsIntegral C]

local instance instNonemptyTopNat : Nonempty (⊤ : C.Opens) :=
  ⟨⟨genericPoint C, trivial⟩⟩

variable [IsNoetherian C] [C.IsSeparated]
  [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]

variable (hex : ValuativeCriterion.Existence (C ↘ Spec (.of K)))
  (hdim : ∀ y : C, coheight y ≤ 1)
  (hF : IsFunctionField K C.functionField)
  (hk : IsIntegrallyClosedIn K C.functionField)
  {ω : Module.Dual K (repartitionSpace K C.functionField)}
  {K_div : SchemeWeilDivisor C}
  (hK : IsGreatest {E : Divisor K C.functionField | ω ∈ weilDifferentialFiltration E}
    (equivFunctionFieldDivisor hex hdim K_div))

/-- Serre duality for divisor sheaves as a `K`-linear equivalence
`H¹(C, 𝒪_C(D))^* ≃ₗ[K] (𝒪_C(D) ⟶ 𝒪_C(K_div))`. -/
def serreDualityDivisor (D : SchemeWeilDivisor C) :
    Module.Dual K (Scheme.Modules.Cohomology (sheaf D) 1) ≃ₗ[K] (sheaf D ⟶ sheaf K_div) :=
  (cohomologyOneDualEquivCohomologyZero hex hdim hF hk hK D).trans
    (homSheafEquivCohomologyZero (K := K) hdim D K_div).symm

private lemma serreDualityDivisor_symm_apply_repartition (D : SchemeWeilDivisor C)
    (ψ : sheaf D ⟶ sheaf K_div) (a : repartitionSpace K C.functionField) :
    (serreDualityDivisor hex hdim hF hk hK D).symm ψ (repartitionToCohomologyOne hex hdim D a) =
      ω (repartitionMul hF (rationalCoeff hdim ψ) a) := by
  simp only [serreDualityDivisor, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply]
  rw [cohomologyOneDualEquivCohomologyZero_symm_apply_repartitionToCohomologyOne,
    rationalFunctionsEquiv_homSheafEquivCohomologyZero]

/-- Naturality of `serreDualityDivisor` for any morphism `φ : 𝒪_C(D₁) ⟶ 𝒪_C(D₀)`. -/
theorem serreDualityDivisor_naturality {D₁ D₀ : SchemeWeilDivisor C}
    (φ : sheaf D₁ ⟶ sheaf D₀)
    (μ : Module.Dual K (Scheme.Modules.Cohomology (sheaf D₀) 1)) :
    serreDualityDivisor hex hdim hF hk hK D₁
        ((Scheme.Modules.cohomologyMapBaseLinear K C φ 1).dualMap μ) =
      φ ≫ serreDualityDivisor hex hdim hF hk hK D₀ μ := by
  let ψ := serreDualityDivisor hex hdim hF hk hK D₀ μ
  have hμ : μ = (serreDualityDivisor hex hdim hF hk hK D₀).symm ψ :=
    ((serreDualityDivisor hex hdim hF hk hK D₀).symm_apply_apply μ).symm
  apply (serreDualityDivisor hex hdim hF hk hK D₁).symm.injective
  rw [LinearEquiv.symm_apply_apply, hμ, LinearEquiv.apply_symm_apply]
  ext x
  obtain ⟨a, rfl⟩ := repartitionToCohomologyOne_surjective hex hdim D₁ x
  rw [LinearMap.dualMap_apply, serreDualityDivisor_symm_apply_repartition]
  by_cases hg : rationalCoeff hdim φ = 0
  · have hφ0 : φ = 0 := eq_zero_of_rationalCoeff_eq_zero hdim φ hg
    subst hφ0
    simp only [Scheme.Modules.cohomologyMapBaseLinear_zero, LinearMap.zero_apply, map_zero,
      Limits.zero_comp]
    rw [rationalCoeff_zero, map_zero, LinearMap.zero_apply, map_zero]
  · obtain ⟨hle, hφ_eq⟩ := eq_sheafMul_comp_sheafHomOfLE hdim φ hg
    let gu : Additive C.functionFieldˣ := Additive.ofMul (Units.mk0 (rationalCoeff hdim φ) hg)
    rw [hφ_eq, Scheme.Modules.cohomologyMapBaseLinear_comp, LinearMap.comp_apply,
      repartitionToCohomologyOne_sheafMul hex hdim hF gu D₁ a,
      repartitionToCohomologyOne_naturality hex hdim hle,
      serreDualityDivisor_symm_apply_repartition]
    rw [← hφ_eq, rationalCoeff_comp hdim φ ψ, map_mul]
    rfl

end NaturalDuality

/-! #### Abstract biproduct, isomorphism, and zero transfer of Serre duality -/

section AbstractSerreTransfer

variable {K : Type u} [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))]

attribute [local instance] homBaseModule

/-- Transport Serre duality across an isomorphism `i : A₂ ≅ A₁`. -/
private def serreDualityOfIso {A₁ A₂ Ω : C.Modules}
    (eA₁ : Module.Dual K (Scheme.Modules.Cohomology A₁ 1) ≃ₗ[K] (A₁ ⟶ Ω))
    (i : A₂ ≅ A₁) :
    Module.Dual K (Scheme.Modules.Cohomology A₂ 1) ≃ₗ[K] (A₂ ⟶ Ω) :=
  ((Scheme.Modules.cohomologyBaseLinearEquivOfIso K i 1).dualMap.symm.trans eA₁).trans
    (precompHomLinearEquiv K C i Ω)

private lemma serreDualityOfIso_refl {A Ω : C.Modules}
    (eA : Module.Dual K (Scheme.Modules.Cohomology A 1) ≃ₗ[K] (A ⟶ Ω)) :
    serreDualityOfIso eA (Iso.refl A) = eA := by
  apply LinearEquiv.ext
  intro ξ
  change (Iso.refl A).hom ≫ eA ((Scheme.Modules.cohomologyBaseLinearEquivOfIso K
      (Iso.refl A) 1).dualMap.symm ξ) = eA ξ
  rw [Iso.refl_hom, Category.id_comp]
  congr 1
  ext y
  simp only [LinearEquiv.dualMap_symm, LinearEquiv.dualMap_apply,
    Scheme.Modules.cohomologyBaseLinearEquivOfIso_symm_apply, Iso.refl_inv,
    Scheme.Modules.cohomologyMapBaseLinear_id, LinearMap.id_apply]

private lemma serreDuality_naturality_iso {A₁ A₂ B₁ B₂ : C.Modules} {Ω : C.Modules}
    (eA₁ : Module.Dual K (Scheme.Modules.Cohomology A₁ 1) ≃ₗ[K] (A₁ ⟶ Ω))
    (eB₁ : Module.Dual K (Scheme.Modules.Cohomology B₁ 1) ≃ₗ[K] (B₁ ⟶ Ω))
    (iA : A₂ ≅ A₁) (iB : B₂ ≅ B₁)
    (hnat : ∀ (f : A₁ ⟶ B₁) (μ : Module.Dual K (Scheme.Modules.Cohomology B₁ 1)),
      eA₁ ((Scheme.Modules.cohomologyMapBaseLinear K C f 1).dualMap μ) = f ≫ eB₁ μ)
    (f : A₂ ⟶ B₂) (μ : Module.Dual K (Scheme.Modules.Cohomology B₂ 1)) :
    serreDualityOfIso eA₁ iA ((Scheme.Modules.cohomologyMapBaseLinear K C f 1).dualMap μ) =
      f ≫ serreDualityOfIso eB₁ iB μ := by
  let μ₁ : Module.Dual K (Scheme.Modules.Cohomology B₁ 1) :=
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso K iB 1).dualMap.symm μ
  have h1 : (Scheme.Modules.cohomologyBaseLinearEquivOfIso K iA 1).dualMap.symm
      ((Scheme.Modules.cohomologyMapBaseLinear K C f 1).dualMap μ) =
      (Scheme.Modules.cohomologyMapBaseLinear K C (iA.inv ≫ f ≫ iB.hom) 1).dualMap μ₁ := by
    ext x
    simp only [LinearEquiv.dualMap_symm, LinearEquiv.dualMap_apply, LinearMap.dualMap_apply, μ₁,
      Scheme.Modules.cohomologyBaseLinearEquivOfIso_symm_apply,
      Scheme.Modules.cohomologyMapBaseLinear_comp, LinearMap.comp_apply]
    have hcomp :
        Scheme.Modules.cohomologyMapBaseLinear K C iB.inv 1
          (Scheme.Modules.cohomologyMapBaseLinear K C iB.hom 1
            (Scheme.Modules.cohomologyMapBaseLinear K C f 1
              (Scheme.Modules.cohomologyMapBaseLinear K C iA.inv 1 x))) =
          Scheme.Modules.cohomologyMapBaseLinear K C f 1
            (Scheme.Modules.cohomologyMapBaseLinear K C iA.inv 1 x) := by
      rw [← LinearMap.comp_apply, ← Scheme.Modules.cohomologyMapBaseLinear_comp, iB.hom_inv_id,
        Scheme.Modules.cohomologyMapBaseLinear_id, LinearMap.id_apply]
    exact congrArg μ hcomp.symm
  change iA.hom ≫ eA₁ ((Scheme.Modules.cohomologyBaseLinearEquivOfIso K iA 1).dualMap.symm
      ((Scheme.Modules.cohomologyMapBaseLinear K C f 1).dualMap μ)) =
    f ≫ (iB.hom ≫ eB₁ μ₁)
  rw [h1, hnat (iA.inv ≫ f ≫ iB.hom) μ₁]
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

private lemma serreDuality_naturality_iso_left {A₁ A₂ B Ω : C.Modules}
    (eA₁ : Module.Dual K (Scheme.Modules.Cohomology A₁ 1) ≃ₗ[K] (A₁ ⟶ Ω))
    (eB : Module.Dual K (Scheme.Modules.Cohomology B 1) ≃ₗ[K] (B ⟶ Ω))
    (iA : A₂ ≅ A₁)
    (hnat : ∀ (f : A₁ ⟶ B) (μ : Module.Dual K (Scheme.Modules.Cohomology B 1)),
      eA₁ ((Scheme.Modules.cohomologyMapBaseLinear K C f 1).dualMap μ) = f ≫ eB μ)
    (f : A₂ ⟶ B) (μ : Module.Dual K (Scheme.Modules.Cohomology B 1)) :
    serreDualityOfIso eA₁ iA ((Scheme.Modules.cohomologyMapBaseLinear K C f 1).dualMap μ) =
      f ≫ eB μ :=
  (serreDuality_naturality_iso eA₁ eB iA (Iso.refl B) hnat f μ).trans
    (congrArg (fun e : Module.Dual K _ ≃ₗ[K] _ ↦ f ≫ e μ) (serreDualityOfIso_refl eB))

private lemma serreDuality_naturality_iso_right {A B₁ B₂ Ω : C.Modules}
    (eA : Module.Dual K (Scheme.Modules.Cohomology A 1) ≃ₗ[K] (A ⟶ Ω))
    (eB₁ : Module.Dual K (Scheme.Modules.Cohomology B₁ 1) ≃ₗ[K] (B₁ ⟶ Ω))
    (iB : B₂ ≅ B₁)
    (hnat : ∀ (f : A ⟶ B₁) (μ : Module.Dual K (Scheme.Modules.Cohomology B₁ 1)),
      eA ((Scheme.Modules.cohomologyMapBaseLinear K C f 1).dualMap μ) = f ≫ eB₁ μ)
    (f : A ⟶ B₂) (μ : Module.Dual K (Scheme.Modules.Cohomology B₂ 1)) :
    eA ((Scheme.Modules.cohomologyMapBaseLinear K C f 1).dualMap μ) =
      f ≫ serreDualityOfIso eB₁ iB μ :=
  (congrArg (fun e : Module.Dual K _ ≃ₗ[K] _ ↦
      e ((Scheme.Modules.cohomologyMapBaseLinear K C f 1).dualMap μ))
    (serreDualityOfIso_refl eA).symm).trans
    (serreDuality_naturality_iso eA eB₁ (Iso.refl A) iB hnat f μ)

/-- Trivial Serre duality on a zero sheaf. -/
private def serreDualityOfIsZero {Z Ω : C.Modules} (hZ : IsZero Z) :
    Module.Dual K (Scheme.Modules.Cohomology Z 1) ≃ₗ[K] (Z ⟶ Ω) :=
  have hsub : Subsingleton (Scheme.Modules.Cohomology Z 1) := by
    refine Subsingleton.intro fun a b ↦ ?_
    have h1 : (𝟙 Z : Z ⟶ Z) = 0 := hZ.eq_of_src _ _
    have h0 (x : Scheme.Modules.Cohomology Z 1) : x = 0 := by
      have hx := LinearMap.congr_fun (congrArg (fun f ↦
        Scheme.Modules.cohomologyMapBaseLinear K C f 1) h1) x
      simpa only [Scheme.Modules.cohomologyMapBaseLinear_id, LinearMap.id_apply,
        Scheme.Modules.cohomologyMapBaseLinear_zero, LinearMap.zero_apply] using hx
    exact (h0 a).trans (h0 b).symm
  have instSubsingletonDual : Subsingleton (Module.Dual K (Scheme.Modules.Cohomology Z 1)) :=
    Subsingleton.intro fun f g ↦ LinearMap.ext fun x ↦ by
      rw [Subsingleton.elim x 0, map_zero, map_zero]
  have instSubsingletonHom : Subsingleton (Z ⟶ Ω) :=
    Subsingleton.intro fun f g ↦ hZ.eq_of_src f g
  { toFun := fun _ ↦ 0
    invFun := fun _ ↦ 0
    map_add' := fun _ _ ↦ (add_zero 0).symm
    map_smul' := fun _ _ ↦ (smul_zero _).symm
    left_inv := fun _ ↦ Subsingleton.elim _ _
    right_inv := fun _ ↦ Subsingleton.elim _ _ }

/-- Binary biproduct of Serre duality equivalences. -/
private def serreDualityBiprod {M N Ω : C.Modules}
    (eM : Module.Dual K (Scheme.Modules.Cohomology M 1) ≃ₗ[K] (M ⟶ Ω))
    (eN : Module.Dual K (Scheme.Modules.Cohomology N 1) ≃ₗ[K] (N ⟶ Ω)) :
    Module.Dual K (Scheme.Modules.Cohomology (M ⊞ N) 1) ≃ₗ[K] (M ⊞ N ⟶ Ω) where
  toFun μ := biprod.desc
    (eM ((Scheme.Modules.cohomologyMapBaseLinear K C biprod.inl 1).dualMap μ))
    (eN ((Scheme.Modules.cohomologyMapBaseLinear K C biprod.inr 1).dualMap μ))
  invFun ψ :=
    (Scheme.Modules.cohomologyMapBaseLinear K C biprod.fst 1).dualMap
        (eM.symm (biprod.inl ≫ ψ)) +
      (Scheme.Modules.cohomologyMapBaseLinear K C biprod.snd 1).dualMap
        (eN.symm (biprod.inr ≫ ψ))
  map_add' μ₁ μ₂ := by
    apply biprod.hom_ext' <;>
      simp only [Preadditive.comp_add, biprod.inl_desc, biprod.inr_desc, map_add]
  map_smul' r μ := by
    simp only [RingHom.id_apply, map_smul, base_smul_hom]
    apply biprod.hom_ext'
    · rw [biprod.inl_desc, ← Category.assoc, ← Scheme.Modules.globalSectionsSmul_naturality,
        Category.assoc, biprod.inl_desc]
    · rw [biprod.inr_desc, ← Category.assoc, ← Scheme.Modules.globalSectionsSmul_naturality,
        Category.assoc, biprod.inr_desc]
  left_inv μ := by
    ext x
    simp only [LinearMap.add_apply, LinearMap.dualMap_apply, biprod.inl_desc, biprod.inr_desc,
      LinearEquiv.symm_apply_apply]
    rw [← map_add]
    congr 1
    have htot := LinearMap.congr_fun (by
      rw [← Scheme.Modules.cohomologyMapBaseLinear_comp,
        ← Scheme.Modules.cohomologyMapBaseLinear_comp,
        ← Scheme.Modules.cohomologyMapBaseLinear_add, biprod.total,
        Scheme.Modules.cohomologyMapBaseLinear_id] :
      (Scheme.Modules.cohomologyMapBaseLinear K C biprod.inl 1).comp
          (Scheme.Modules.cohomologyMapBaseLinear K C biprod.fst 1) +
        (Scheme.Modules.cohomologyMapBaseLinear K C biprod.inr 1).comp
          (Scheme.Modules.cohomologyMapBaseLinear K C biprod.snd 1) = LinearMap.id) x
    exact htot
  right_inv ψ := by
    let inl : M ⟶ M ⊞ N := biprod.inl
    let inr : N ⟶ M ⊞ N := biprod.inr
    let fst : M ⊞ N ⟶ M := biprod.fst
    let snd : M ⊞ N ⟶ N := biprod.snd
    have hinl : (Scheme.Modules.cohomologyMapBaseLinear K C inl 1).dualMap
        ((Scheme.Modules.cohomologyMapBaseLinear K C fst 1).dualMap
            (eM.symm (inl ≫ ψ)) +
          (Scheme.Modules.cohomologyMapBaseLinear K C snd 1).dualMap
            (eN.symm (inr ≫ ψ))) = eM.symm (inl ≫ ψ) := by
      ext x
      have h1 : Scheme.Modules.cohomologyMapBaseLinear K C fst 1
          (Scheme.Modules.cohomologyMapBaseLinear K C inl 1 x) = x := by
        have hc := LinearMap.congr_fun
          (Scheme.Modules.cohomologyMapBaseLinear_comp K C inl fst 1).symm x
        rw [biprod.inl_fst, Scheme.Modules.cohomologyMapBaseLinear_id, LinearMap.id_apply] at hc
        exact hc
      have h2 : Scheme.Modules.cohomologyMapBaseLinear K C snd 1
          (Scheme.Modules.cohomologyMapBaseLinear K C inl 1 x) = 0 := by
        have hc := LinearMap.congr_fun
          (Scheme.Modules.cohomologyMapBaseLinear_comp K C inl snd 1).symm x
        rw [biprod.inl_snd, Scheme.Modules.cohomologyMapBaseLinear_zero,
          LinearMap.zero_apply] at hc
        exact hc
      change eM.symm (inl ≫ ψ) (Scheme.Modules.cohomologyMapBaseLinear K C fst 1
            (Scheme.Modules.cohomologyMapBaseLinear K C inl 1 x)) +
          eN.symm (inr ≫ ψ) (Scheme.Modules.cohomologyMapBaseLinear K C snd 1
            (Scheme.Modules.cohomologyMapBaseLinear K C inl 1 x)) = _
      rw [h1, h2, map_zero, add_zero]
    have hinr : (Scheme.Modules.cohomologyMapBaseLinear K C inr 1).dualMap
        ((Scheme.Modules.cohomologyMapBaseLinear K C fst 1).dualMap
            (eM.symm (inl ≫ ψ)) +
          (Scheme.Modules.cohomologyMapBaseLinear K C snd 1).dualMap
            (eN.symm (inr ≫ ψ))) = eN.symm (inr ≫ ψ) := by
      ext x
      have h1 : Scheme.Modules.cohomologyMapBaseLinear K C fst 1
          (Scheme.Modules.cohomologyMapBaseLinear K C inr 1 x) = 0 := by
        have hc := LinearMap.congr_fun
          (Scheme.Modules.cohomologyMapBaseLinear_comp K C inr fst 1).symm x
        rw [biprod.inr_fst, Scheme.Modules.cohomologyMapBaseLinear_zero,
          LinearMap.zero_apply] at hc
        exact hc
      have h2 : Scheme.Modules.cohomologyMapBaseLinear K C snd 1
          (Scheme.Modules.cohomologyMapBaseLinear K C inr 1 x) = x := by
        have hc := LinearMap.congr_fun
          (Scheme.Modules.cohomologyMapBaseLinear_comp K C inr snd 1).symm x
        rw [biprod.inr_snd, Scheme.Modules.cohomologyMapBaseLinear_id, LinearMap.id_apply] at hc
        exact hc
      change eM.symm (inl ≫ ψ) (Scheme.Modules.cohomologyMapBaseLinear K C fst 1
            (Scheme.Modules.cohomologyMapBaseLinear K C inr 1 x)) +
          eN.symm (inr ≫ ψ) (Scheme.Modules.cohomologyMapBaseLinear K C snd 1
            (Scheme.Modules.cohomologyMapBaseLinear K C inr 1 x)) = _
      rw [h1, h2, map_zero, zero_add]
    dsimp only
    rw [hinl, hinr, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    apply biprod.hom_ext' <;> simp only [inl, inr, biprod.inl_desc, biprod.inr_desc]

private lemma serreDualityBiprod_naturality_left {M₁ M₂ B Ω : C.Modules}
    (eM₁ : Module.Dual K (Scheme.Modules.Cohomology M₁ 1) ≃ₗ[K] (M₁ ⟶ Ω))
    (eM₂ : Module.Dual K (Scheme.Modules.Cohomology M₂ 1) ≃ₗ[K] (M₂ ⟶ Ω))
    (eB : Module.Dual K (Scheme.Modules.Cohomology B 1) ≃ₗ[K] (B ⟶ Ω))
    (f : M₁ ⊞ M₂ ⟶ B) (μ : Module.Dual K (Scheme.Modules.Cohomology B 1))
    (h₁ : eM₁ ((Scheme.Modules.cohomologyMapBaseLinear K C (biprod.inl ≫ f) 1).dualMap μ) =
      (biprod.inl ≫ f) ≫ eB μ)
    (h₂ : eM₂ ((Scheme.Modules.cohomologyMapBaseLinear K C (biprod.inr ≫ f) 1).dualMap μ) =
      (biprod.inr ≫ f) ≫ eB μ) :
    serreDualityBiprod eM₁ eM₂ ((Scheme.Modules.cohomologyMapBaseLinear K C f 1).dualMap μ) =
      f ≫ eB μ := by
  apply biprod.hom_ext'
  · have hc :
        (Scheme.Modules.cohomologyMapBaseLinear K C (biprod.inl : M₁ ⟶ M₁ ⊞ M₂) 1).dualMap
          ((Scheme.Modules.cohomologyMapBaseLinear K C f 1).dualMap μ) =
          (Scheme.Modules.cohomologyMapBaseLinear K C (biprod.inl ≫ f) 1).dualMap μ := by
      ext x
      simp only [LinearMap.dualMap_apply]
      exact congrArg μ
        (LinearMap.congr_fun
          (Scheme.Modules.cohomologyMapBaseLinear_comp K C biprod.inl f 1).symm x)
    change biprod.inl ≫ biprod.desc _ _ = _
    rw [biprod.inl_desc, hc, h₁, Category.assoc]
  · have hc :
        (Scheme.Modules.cohomologyMapBaseLinear K C (biprod.inr : M₂ ⟶ M₁ ⊞ M₂) 1).dualMap
          ((Scheme.Modules.cohomologyMapBaseLinear K C f 1).dualMap μ) =
          (Scheme.Modules.cohomologyMapBaseLinear K C (biprod.inr ≫ f) 1).dualMap μ := by
      ext x
      simp only [LinearMap.dualMap_apply]
      exact congrArg μ
        (LinearMap.congr_fun
          (Scheme.Modules.cohomologyMapBaseLinear_comp K C biprod.inr f 1).symm x)
    change biprod.inr ≫ biprod.desc _ _ = _
    rw [biprod.inr_desc, hc, h₂, Category.assoc]

private lemma serreDualityBiprod_naturality_right {A N₁ N₂ Ω : C.Modules}
    (eA : Module.Dual K (Scheme.Modules.Cohomology A 1) ≃ₗ[K] (A ⟶ Ω))
    (eN₁ : Module.Dual K (Scheme.Modules.Cohomology N₁ 1) ≃ₗ[K] (N₁ ⟶ Ω))
    (eN₂ : Module.Dual K (Scheme.Modules.Cohomology N₂ 1) ≃ₗ[K] (N₂ ⟶ Ω))
    (f : A ⟶ N₁ ⊞ N₂) (μ : Module.Dual K (Scheme.Modules.Cohomology (N₁ ⊞ N₂) 1))
    (h₁ : ∀ ν, eA
        ((Scheme.Modules.cohomologyMapBaseLinear K C (f ≫ biprod.fst) 1).dualMap ν) =
      (f ≫ biprod.fst) ≫ eN₁ ν)
    (h₂ : ∀ ν, eA
        ((Scheme.Modules.cohomologyMapBaseLinear K C (f ≫ biprod.snd) 1).dualMap ν) =
      (f ≫ biprod.snd) ≫ eN₂ ν) :
    eA ((Scheme.Modules.cohomologyMapBaseLinear K C f 1).dualMap μ) =
      f ≫ serreDualityBiprod eN₁ eN₂ μ := by
  have hsplit : f = (f ≫ biprod.fst) ≫ biprod.inl + (f ≫ biprod.snd) ≫ biprod.inr := by
    rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, biprod.total, Category.comp_id]
  have hdual : (Scheme.Modules.cohomologyMapBaseLinear K C f 1).dualMap μ =
      (Scheme.Modules.cohomologyMapBaseLinear K C (f ≫ biprod.fst) 1).dualMap
        ((Scheme.Modules.cohomologyMapBaseLinear K C biprod.inl 1).dualMap μ) +
      (Scheme.Modules.cohomologyMapBaseLinear K C (f ≫ biprod.snd) 1).dualMap
        ((Scheme.Modules.cohomologyMapBaseLinear K C biprod.inr 1).dualMap μ) := by
    ext x
    simp only [LinearMap.dualMap_apply, LinearMap.add_apply]
    rw [← map_add]
    congr 1
    have hadd := LinearMap.congr_fun
      (by rw [← Scheme.Modules.cohomologyMapBaseLinear_comp,
        ← Scheme.Modules.cohomologyMapBaseLinear_comp,
        ← Scheme.Modules.cohomologyMapBaseLinear_add, ← hsplit] :
        (Scheme.Modules.cohomologyMapBaseLinear K C biprod.inl 1).comp
            (Scheme.Modules.cohomologyMapBaseLinear K C (f ≫ biprod.fst) 1) +
          (Scheme.Modules.cohomologyMapBaseLinear K C biprod.inr 1).comp
            (Scheme.Modules.cohomologyMapBaseLinear K C (f ≫ biprod.snd) 1) =
        Scheme.Modules.cohomologyMapBaseLinear K C f 1) x
    exact hadd.symm
  rw [hdual, map_add, h₁, h₂]
  conv_rhs => rw [hsplit]
  rw [Preadditive.add_comp, Category.assoc, Category.assoc]
  change _ = (f ≫ biprod.fst) ≫ biprod.inl ≫ biprod.desc _ _ +
    (f ≫ biprod.snd) ≫ biprod.inr ≫ biprod.desc _ _
  rw [biprod.inl_desc, biprod.inr_desc, Category.assoc, Category.assoc]

end AbstractSerreTransfer

section IterBiprodDuality

variable {K : Type u} [Field K] {C : Scheme.{u}} [C.Over (Spec (.of K))]

attribute [local instance] homBaseModule

variable [IsIntegral C] [IsNoetherian C] [C.IsSeparated]
  [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]

variable (hex : ValuativeCriterion.Existence (C ↘ Spec (.of K)))
  (hdim : ∀ y : C, coheight y ≤ 1)
  (hF : IsFunctionField K C.functionField)
  (hk : IsIntegrallyClosedIn K C.functionField)
  {ω : Module.Dual K (repartitionSpace K C.functionField)}
  {K_div : SchemeWeilDivisor C}
  (hK : IsGreatest {E : Divisor K C.functionField | ω ∈ weilDifferentialFiltration E}
    (equivFunctionFieldDivisor hex hdim K_div))

/-- Serre duality for `iterBiprod m 𝒪_C(D)` constructed recursively. -/
def serreDualityIterBiprod (m : ℕ) (D : SchemeWeilDivisor C) :
    Module.Dual K (Scheme.Modules.Cohomology
        ((iterBiprod m (toInvertibleSheaf hdim D)).obj.obj) 1) ≃ₗ[K]
      ((iterBiprod m (toInvertibleSheaf hdim D)).obj.obj ⟶ sheaf K_div) :=
  match m with
  | 0 => serreDualityOfIsZero (isZero_fixedRank_free_zero C)
  | n + 1 =>
    let L := toInvertibleSheaf hdim D
    let eL : L.obj ≅ sheaf D := eqToIso (toInvertibleSheaf_obj hdim D)
    serreDualityOfIso
      (serreDualityBiprod (serreDualityIterBiprod n D)
        (serreDualityOfIso (serreDualityDivisor hex hdim hF hk hK D) eL))
      (iterBiprodSuccIso n L)

private lemma serreDualityIterBiprod_succ (n : ℕ) (D : SchemeWeilDivisor C) :
    serreDualityIterBiprod hex hdim hF hk hK (n + 1) D =
      serreDualityOfIso
        (serreDualityBiprod (serreDualityIterBiprod hex hdim hF hk hK n D)
          (serreDualityOfIso (serreDualityDivisor hex hdim hF hk hK D)
            (eqToIso (toInvertibleSheaf_obj hdim D))))
        (iterBiprodSuccIso n (toInvertibleSheaf hdim D)) :=
  rfl

/-- Naturality of `serreDualityIterBiprod` for any morphism
`α : iterBiprod m₁ 𝒪_C(D₁) ⟶ iterBiprod m₀ 𝒪_C(D₀)`. -/
theorem serreDualityIterBiprod_naturality {m₁ m₀ : ℕ} {D₁ D₀ : SchemeWeilDivisor C}
    (α : (iterBiprod m₁ (toInvertibleSheaf hdim D₁)).obj.obj ⟶
      (iterBiprod m₀ (toInvertibleSheaf hdim D₀)).obj.obj)
    (μ : Module.Dual K (Scheme.Modules.Cohomology
      ((iterBiprod m₀ (toInvertibleSheaf hdim D₀)).obj.obj) 1)) :
    serreDualityIterBiprod hex hdim hF hk hK m₁ D₁
        ((Scheme.Modules.cohomologyMapBaseLinear K C α 1).dualMap μ) =
      α ≫ serreDualityIterBiprod hex hdim hF hk hK m₀ D₀ μ := by
  induction m₁ generalizing m₀ with
  | zero =>
    exact (isZero_fixedRank_free_zero C).eq_of_src _ _
  | succ n₁ ih₁ =>
    let L₁ := toInvertibleSheaf hdim D₁
    let eL₁ : L₁.obj ≅ sheaf D₁ := eqToIso (toInvertibleSheaf_obj hdim D₁)
    let i₁ := iterBiprodSuccIso n₁ L₁
    have hstep_L₁ : ∀ (m : ℕ)
        (g : L₁.obj ⟶ (iterBiprod m (toInvertibleSheaf hdim D₀)).obj.obj)
        (ν : Module.Dual K (Scheme.Modules.Cohomology
          ((iterBiprod m (toInvertibleSheaf hdim D₀)).obj.obj) 1)),
        serreDualityOfIso (serreDualityDivisor hex hdim hF hk hK D₁) eL₁
            ((Scheme.Modules.cohomologyMapBaseLinear K C g 1).dualMap ν) =
          g ≫ serreDualityIterBiprod hex hdim hF hk hK m D₀ ν := by
      intro m
      induction m with
      | zero =>
        intro g ν
        have hzero : g = 0 := (isZero_fixedRank_free_zero C).eq_of_tgt _ _
        subst hzero
        rw [Scheme.Modules.cohomologyMapBaseLinear_zero]
        have h0 : (0 : Scheme.Modules.Cohomology L₁.obj 1 →ₗ[K] _).dualMap ν = 0 := by
          ext _; exact map_zero ν
        rw [h0, map_zero, Limits.zero_comp]
      | succ n₀ ih₀ =>
        intro g ν
        let L₀ := toInvertibleSheaf hdim D₀
        let eL₀ : L₀.obj ≅ sheaf D₀ := eqToIso (toInvertibleSheaf_obj hdim D₀)
        let i₀ := iterBiprodSuccIso n₀ L₀
        have h_L₁_L₀ : ∀ (h : L₁.obj ⟶ L₀.obj)
            (ξ : Module.Dual K (Scheme.Modules.Cohomology L₀.obj 1)),
            serreDualityOfIso (serreDualityDivisor hex hdim hF hk hK D₁) eL₁
                ((Scheme.Modules.cohomologyMapBaseLinear K C h 1).dualMap ξ) =
              h ≫ serreDualityOfIso (serreDualityDivisor hex hdim hF hk hK D₀) eL₀ ξ :=
          serreDuality_naturality_iso
            (serreDualityDivisor hex hdim hF hk hK D₁)
            (serreDualityDivisor hex hdim hF hk hK D₀) eL₁ eL₀
            (fun f ξ ↦ serreDualityDivisor_naturality hex hdim hF hk hK f ξ)
        rw [serreDualityIterBiprod_succ hex hdim hF hk hK n₀ D₀]
        exact serreDuality_naturality_iso_right
          (serreDualityOfIso (serreDualityDivisor hex hdim hF hk hK D₁) eL₁)
          (serreDualityBiprod (serreDualityIterBiprod hex hdim hF hk hK n₀ D₀)
            (serreDualityOfIso (serreDualityDivisor hex hdim hF hk hK D₀) eL₀))
          i₀
          (fun f ξ ↦ serreDualityBiprod_naturality_right
            (serreDualityOfIso (serreDualityDivisor hex hdim hF hk hK D₁) eL₁)
            (serreDualityIterBiprod hex hdim hF hk hK n₀ D₀)
            (serreDualityOfIso (serreDualityDivisor hex hdim hF hk hK D₀) eL₀)
            f ξ
            (fun ξ₁ ↦ ih₀ (f ≫ biprod.fst) ξ₁)
            (fun ξ₂ ↦ h_L₁_L₀ (f ≫ biprod.snd) ξ₂)) g ν
    rw [serreDualityIterBiprod_succ hex hdim hF hk hK n₁ D₁]
    exact serreDuality_naturality_iso_left
      (serreDualityBiprod (serreDualityIterBiprod hex hdim hF hk hK n₁ D₁)
        (serreDualityOfIso (serreDualityDivisor hex hdim hF hk hK D₁) eL₁))
      (serreDualityIterBiprod hex hdim hF hk hK m₀ D₀) i₁
      (fun f ν ↦ serreDualityBiprod_naturality_left
        (serreDualityIterBiprod hex hdim hF hk hK n₁ D₁)
        (serreDualityOfIso (serreDualityDivisor hex hdim hF hk hK D₁) eL₁)
        (serreDualityIterBiprod hex hdim hF hk hK m₀ D₀)
        f ν
        (ih₁ (biprod.inl ≫ f) ν) (hstep_L₁ m₀ (biprod.inr ≫ f) ν)) α μ

end IterBiprodDuality

end

end PaperLib.AlgebraicGeometry
