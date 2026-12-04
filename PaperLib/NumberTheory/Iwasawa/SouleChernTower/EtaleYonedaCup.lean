/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
public import TauCeti.AlgebraicGeometry.Sites.Etale.Monoidal

import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Basic

/-!
# Yoneda `Ext` Cup Product and Tate-Twist Étale Cohomology

Following A. Grothendieck (SGA 4, Exposés IV & VIII), N. Yoneda (*J. Fac. Sci. Univ. Tokyo* **7**
(1954), 193–227), and C. Soulé (*Invent. Math.* **55** (1979), 251–295, §I.3–II.2), this module
constructs unconditionally on top of Mathlib, TauCeti, and `EquivEtaleSite`:

1. **Monoidal Linearity and Stalkwise-Flat Exactness on the Small Étale Site**:
   proves joint faithfulness of geometric stalks on `Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)`
   (`hom_ext_of_forall_etaleStalk`), establishes `MonoidalPreadditive` and `MonoidalLinear Λ`
   instances for the symmetric monoidal category of small étale sheaves of `Λ`-modules, and proves
   that tensoring on the left or right with any stalkwise-flat sheaf `F` is an exact `Λ`-linear
   endofunctor (`exact_tensorLeft_of_isStalkwiseFlat`).
2. **General Yoneda `Ext` Cup Product**:
   for any `Λ`-linear monoidal abelian category `C` with `[MonoidalPreadditive C]` and
   `[MonoidalLinear Λ C]`, constructs the `Λ`-bilinear Yoneda cup product
   `yonedaExtCup Λ F G h : Ext (𝟙_ C) F p →ₗ[Λ] Ext (𝟙_ C) G q →ₗ[Λ] Ext (𝟙_ C) (F ⊗ G) r`
   (for `p + q = r` and exact `tensorLeft F`), and proves its degree-zero formula, left and right
   unit laws, associativity via the monoidal associator, naturality in coefficients, and
   compatibility with exact `Λ`-linear monoidal functors.
3. **`ULift (ZMod n)`-Module Roots of Unity `μ_n`, Tate Twists `μ_n^{⊗ k}`, and Geometric Stalks**:
   lifts `EquivEtaleSite.muEtaleSheaf S n` to `muModEtaleSheaf S n` in
   `Sheaf (smallEtaleTopology S) (ModuleCat.{u} (ULift.{u} (ZMod n)))`, constructs its monoidal
   Tate-twist powers `tateTwistEtaleSheaf S n k`, computes the geometric stalks unconditionally
   whenever `IsUnit (n : Γ(S, ⊤))` (`etaleStalkMuModEtaleSheafIsoSelf`), and deduces stalkwise
   flatness of every `tateTwistEtaleSheaf S n k` (`isStalkwiseFlat_tateTwistEtaleSheaf`).
4. **Bigraded Étale Tate-Twist Cohomology Ring**:
   defines `EtaleTateCohom S n p k = Ext^p(𝟙_, μ_n^{⊗ k})` with its unconditional unital
   associative `ULift (ZMod n)`-bilinear cup product `etaleTateCup`, together with a concrete
   ground witness `ground_etaleYonedaCup` on `ℙ^{27}_{ℤ[1/5]}` at modulus `n = 25`.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.Abelian
open Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open TauCeti TauCeti.AlgebraicGeometry.Scheme
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup

universe u w w'

/-! ### 1. Monoidal Linearity and Stalkwise-Flat Exactness on Small Étale Module Sheaves -/

section MonoidalEtaleSheaves

variable {S : Scheme.{u}} (Λ : Type u) [CommRing Λ]

/-- The geometric stalk functor `etaleStalk Λ s` is additive (`\label{lem:sct-eyc-monoidal}`). -/
instance additive_etaleStalk {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) :
    (etaleStalk Λ s).Additive where
  map_add {F G} f g := by
    apply (pointSmallEtale s).presheafFiber_hom_ext
    intro U u
    change (pointSmallEtale s).toPresheafFiber U u F.obj ≫
        (pointSmallEtale s).presheafFiber.map (f.hom + g.hom) =
      (pointSmallEtale s).toPresheafFiber U u F.obj ≫
        ((pointSmallEtale s).presheafFiber.map f.hom +
          (pointSmallEtale s).presheafFiber.map g.hom)
    rw [GrothendieckTopology.Point.toPresheafFiber_naturality, NatTrans.app_add,
      Preadditive.add_comp, Preadditive.comp_add,
      GrothendieckTopology.Point.toPresheafFiber_naturality,
      GrothendieckTopology.Point.toPresheafFiber_naturality]

/-- The geometric stalk functor `etaleStalk Λ s` is `Λ`-linear (`\label{lem:sct-eyc-monoidal}`). -/
instance linear_etaleStalk {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) :
    (etaleStalk Λ s).Linear Λ where
  map_smul {F G} f r := by
    apply (pointSmallEtale s).presheafFiber_hom_ext
    intro U u
    change (pointSmallEtale s).toPresheafFiber U u F.obj ≫
        (pointSmallEtale s).presheafFiber.map (r • f.hom) =
      (pointSmallEtale s).toPresheafFiber U u F.obj ≫
        (r • (pointSmallEtale s).presheafFiber.map f.hom)
    rw [GrothendieckTopology.Point.toPresheafFiber_naturality, NatTrans.app_smul,
      Linear.smul_comp, Linear.comp_smul, GrothendieckTopology.Point.toPresheafFiber_naturality]

/-- Geometric stalks are jointly faithful on small étale sheaves of `Λ`-modules
(`\label{lem:sct-eyc-monoidal}`). -/
theorem hom_ext_of_forall_etaleStalk
    {F G : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)} {f g : F ⟶ G}
    (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
      (etaleStalk Λ s).map f = (etaleStalk Λ s).map g) : f = g := by
  suffices h0 : f - g = 0 from sub_eq_zero.mp h0
  have hstalk0 : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
      (etaleStalk Λ s).map (f - g) = 0 := fun Ω _ _ s ↦ by
    rw [Functor.map_sub, h Ω s, sub_self]
  have hiso : IsIso (kernel.ι (f - g)) := by
    apply isIso_of_forall_isIso_etaleStalk
    intro Ω _ _ s
    have hker : IsLimit (KernelFork.ofι ((etaleStalk Λ s).map (kernel.ι (f - g)))
        (by rw [← Functor.map_comp, kernel.condition, Functor.map_zero] :
          (etaleStalk Λ s).map (kernel.ι (f - g)) ≫ (etaleStalk Λ s).map (f - g) = 0)) :=
      KernelFork.mapIsLimit _ (kernelIsKernel (f - g)) (etaleStalk Λ s)
    have hzero : IsLimit (KernelFork.ofι (𝟙 ((etaleStalk Λ s).obj F))
        (by rw [hstalk0 Ω s, comp_zero] :
          𝟙 ((etaleStalk Λ s).obj F) ≫ (etaleStalk Λ s).map (f - g) = 0)) :=
      KernelFork.IsLimit.ofι _ _ (fun k _ ↦ k) (fun _ _ ↦ Category.comp_id _)
        (fun _ _ _ hm ↦ (Category.comp_id _).symm.trans hm)
    let e := IsLimit.conePointUniqueUpToIso hker hzero
    have he : (etaleStalk Λ s).map (kernel.ι (f - g)) = e.hom := by
      have hfac := IsLimit.conePointUniqueUpToIso_hom_comp hker hzero WalkingParallelPair.zero
      exact (Category.comp_id _).symm.trans hfac.symm
    rw [he]
    infer_instance
  have hcond := kernel.condition (f - g)
  rw [← Category.id_comp (f - g), ← IsIso.inv_hom_id (kernel.ι (f - g)), Category.assoc,
    hcond, comp_zero]

/-- The tensor product of small étale sheaves of `Λ`-modules is preadditive in both variables
(`\label{thm:sct-eyc-monoidal}`). -/
instance monoidalPreadditive_sheaf_smallEtaleTopology :
    MonoidalPreadditive (Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)) where
  whiskerLeft_zero {F G H} := by
    apply hom_ext_of_forall_etaleStalk Λ
    intro Ω _ _ s
    rw [Functor.Monoidal.map_whiskerLeft, Functor.map_zero, Functor.map_zero,
      MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]
  zero_whiskerRight {F G H} := by
    apply hom_ext_of_forall_etaleStalk Λ
    intro Ω _ _ s
    rw [Functor.Monoidal.map_whiskerRight, Functor.map_zero, Functor.map_zero,
      MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
  whiskerLeft_add {F G H} f g := by
    apply hom_ext_of_forall_etaleStalk Λ
    intro Ω _ _ s
    rw [Functor.Monoidal.map_whiskerLeft, Functor.map_add, Functor.map_add,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add,
      Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerLeft]
  add_whiskerRight {F G H} f g := by
    apply hom_ext_of_forall_etaleStalk Λ
    intro Ω _ _ s
    rw [Functor.Monoidal.map_whiskerRight, Functor.map_add, Functor.map_add,
      MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerRight]

/-- The tensor product of small étale sheaves of `Λ`-modules is `Λ`-linear in both variables
(`\label{thm:sct-eyc-monoidal}`). -/
instance monoidalLinear_sheaf_smallEtaleTopology :
    MonoidalLinear Λ (Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)) where
  whiskerLeft_smul F {G H} r f := by
    apply hom_ext_of_forall_etaleStalk Λ
    intro Ω _ _ s
    rw [Functor.Monoidal.map_whiskerLeft, Functor.map_smul, Functor.map_smul,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
      Functor.Monoidal.map_whiskerLeft]
  smul_whiskerRight r {F G} f H := by
    apply hom_ext_of_forall_etaleStalk Λ
    intro Ω _ _ s
    rw [Functor.Monoidal.map_whiskerRight, Functor.map_smul, Functor.map_smul,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      Functor.Monoidal.map_whiskerRight]

/-- A small étale sheaf of `Λ`-modules is stalkwise flat if every geometric stalk is a flat
`Λ`-module (`\label{def:sct-eyc-flat}`). -/
def IsStalkwiseFlat (F : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
    Module.Flat Λ ((etaleStalk Λ s).obj F)

/-- Stalkwise flatness is invariant under isomorphism (`\label{lem:sct-eyc-flat}`). -/
theorem isStalkwiseFlat_of_iso {F G : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)}
    (e : F ≅ G) (hF : IsStalkwiseFlat Λ F) : IsStalkwiseFlat Λ G := fun Ω _ _ s ↦
  have : Module.Flat Λ ((etaleStalk Λ s).obj F) := hF Ω s
  Module.Flat.of_linearEquiv ((etaleStalk Λ s).mapIso e).symm.toLinearEquiv

/-- The monoidal unit sheaf `𝟙_` on the small étale site is stalkwise flat
(`\label{lem:sct-eyc-flat}`). -/
theorem isStalkwiseFlat_tensorUnit :
    IsStalkwiseFlat Λ (𝟙_ (Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ))) :=
  fun _ _ _ s ↦
    Module.Flat.of_linearEquiv (Functor.Monoidal.εIso (etaleStalk Λ s)).symm.toLinearEquiv

private theorem moduleCat_flat_tensor {M N : ModuleCat.{u} Λ}
    [Module.Flat Λ M] [Module.Flat Λ N] : Module.Flat Λ (M ⊗ N : ModuleCat.{u} Λ) := by
  rw [Module.Flat.iff_preservesFiniteLimits_tensorLeft]
  let e : tensorLeft (M ⊗ N) ≅ tensorLeft N ⋙ tensorLeft M :=
    NatIso.ofComponents (fun X ↦ α_ M N X) (fun f ↦ associator_naturality_right M N f)
  exact preservesFiniteLimits_of_natIso e.symm

/-- The tensor product of two stalkwise-flat small étale sheaves of `Λ`-modules is stalkwise flat
(`\label{lem:sct-eyc-flat}`). -/
theorem isStalkwiseFlat_tensor {F G : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)}
    (hF : IsStalkwiseFlat Λ F) (hG : IsStalkwiseFlat Λ G) :
    IsStalkwiseFlat Λ (F ⊗ G) := fun Ω _ _ s ↦ by
  have : Module.Flat Λ ((etaleStalk Λ s).obj F) := hF Ω s
  have : Module.Flat Λ ((etaleStalk Λ s).obj G) := hG Ω s
  have : Module.Flat Λ (((etaleStalk Λ s).obj F ⊗ (etaleStalk Λ s).obj G : ModuleCat.{u} Λ)) :=
    moduleCat_flat_tensor Λ
  exact Module.Flat.of_linearEquiv (Functor.Monoidal.μIso (etaleStalk Λ s) F G).symm.toLinearEquiv

/-- Tensoring on the left with a stalkwise-flat étale sheaf of `Λ`-modules is exact: it preserves
both finite limits and finite colimits (`\label{thm:sct-eyc-flat}`). -/
theorem exact_tensorLeft_of_isStalkwiseFlat
    {F : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)} (hF : IsStalkwiseFlat Λ F) :
    PreservesFiniteLimits (tensorLeft F) ∧ PreservesFiniteColimits (tensorLeft F) := by
  have hiff := (Functor.exact_tfae (tensorLeft F)).out 2 4
  rw [← hiff]
  intro K hK
  rw [ShortComplex.exact_iff_forall_exact_map_etaleStalk]
  intro Ω _ _ s
  have : Module.Flat Λ ((etaleStalk Λ s).obj F) := hF Ω s
  let isoK : (K.map (etaleStalk Λ s)).map (tensorLeft ((etaleStalk Λ s).obj F)) ≅
      (K.map (tensorLeft F)).map (etaleStalk Λ s) :=
    ShortComplex.isoMk
      (Functor.Monoidal.μIso (etaleStalk Λ s) F K.X₁)
      (Functor.Monoidal.μIso (etaleStalk Λ s) F K.X₂)
      (Functor.Monoidal.μIso (etaleStalk Λ s) F K.X₃)
      (Functor.LaxMonoidal.μ_natural_right (etaleStalk Λ s) F K.f).symm
      (Functor.LaxMonoidal.μ_natural_right (etaleStalk Λ s) F K.g).symm
  exact (ShortComplex.exact_iff_of_iso isoK).mp
    (Module.Flat.lTensor_shortComplex_exact ((etaleStalk Λ s).obj F) _ (hK.map (etaleStalk Λ s)))

/-- Left tensoring by a stalkwise-flat sheaf preserves finite limits
(`\label{thm:sct-eyc-flat}`). -/
theorem preservesFiniteLimits_tensorLeft_of_isStalkwiseFlat
    {F : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)} (hF : IsStalkwiseFlat Λ F) :
    PreservesFiniteLimits (tensorLeft F) :=
  (exact_tensorLeft_of_isStalkwiseFlat Λ hF).1

/-- Left tensoring by a stalkwise-flat sheaf preserves finite colimits
(`\label{thm:sct-eyc-flat}`). -/
theorem preservesFiniteColimits_tensorLeft_of_isStalkwiseFlat
    {F : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)} (hF : IsStalkwiseFlat Λ F) :
    PreservesFiniteColimits (tensorLeft F) :=
  (exact_tensorLeft_of_isStalkwiseFlat Λ hF).2

/-- Right tensoring by a stalkwise-flat sheaf preserves finite limits
(`\label{thm:sct-eyc-flat}`). -/
theorem preservesFiniteLimits_tensorRight_of_isStalkwiseFlat
    {F : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)} (hF : IsStalkwiseFlat Λ F) :
    PreservesFiniteLimits (tensorRight F) :=
  have := preservesFiniteLimits_tensorLeft_of_isStalkwiseFlat Λ hF
  preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight F)

/-- Right tensoring by a stalkwise-flat sheaf preserves finite colimits
(`\label{thm:sct-eyc-flat}`). -/
theorem preservesFiniteColimits_tensorRight_of_isStalkwiseFlat
    {F : Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)} (hF : IsStalkwiseFlat Λ F) :
    PreservesFiniteColimits (tensorRight F) :=
  have := preservesFiniteColimits_tensorLeft_of_isStalkwiseFlat Λ hF
  preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight F)

end MonoidalEtaleSheaves

/-! ### 2. General Yoneda `Ext` Cup Product in Linear Monoidal Abelian Categories -/

section YonedaExtCup

variable (Λ : Type*) [CommRing Λ]
variable {C : Type*} [Category* C] [Abelian C] [CategoryTheory.Linear Λ C]
variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear Λ C] [HasExt.{w} C]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
private lemma ext_comp_assoc_zero_left {X Y Z W : C} {b c bc : ℕ}
    (α : Ext.{w} X Y 0) (β : Ext.{w} Y Z b) (γ : Ext.{w} Z W c) (hbc : b + c = bc) :
    (α.comp β (zero_add b)).comp γ hbc = α.comp (β.comp γ hbc) (zero_add bc) :=
  Ext.comp_assoc α β γ (zero_add b) hbc (by rw [zero_add, hbc])

instance preservesFiniteLimits_tensorLeft_unit :
    PreservesFiniteLimits (tensorLeft (𝟙_ C)) :=
  preservesFiniteLimits_of_natIso (leftUnitorNatIso C).symm

instance preservesFiniteColimits_tensorLeft_unit :
    PreservesFiniteColimits (tensorLeft (𝟙_ C)) :=
  preservesFiniteColimits_of_natIso (leftUnitorNatIso C).symm

/-- The `Λ`-bilinear Yoneda `Ext` cup product
`Ext^p(𝟙_, F) × Ext^q(𝟙_, G) → Ext^r(𝟙_, F ⊗ G)` for `p + q = r` and exact `tensorLeft F`
(`\label{def:sct-eyc-cup}`). -/
@[expose] def yonedaExtCup (F G : C) [PreservesFiniteLimits (tensorLeft F)]
    [PreservesFiniteColimits (tensorLeft F)] {p q r : ℕ} (h : p + q = r) :
    Ext.{w} (𝟙_ C) F p →ₗ[Λ] Ext.{w} (𝟙_ C) G q →ₗ[Λ] Ext.{w} (𝟙_ C) (F ⊗ G) r where
  toFun α :=
    (Ext.precompOfLinear α Λ (F ⊗ G) h).comp <|
      (Ext.precompOfLinear (Ext.mk₀ (ρ_ F).inv) Λ (F ⊗ G) (zero_add q)).comp <|
        (tensorLeft F).mapExtLinearMap Λ (𝟙_ C) G q
  map_add' α₁ α₂ := by
    ext β
    change (α₁ + α₂).comp _ h = α₁.comp _ h + α₂.comp _ h
    exact Ext.add_comp α₁ α₂ _ h
  map_smul' c α := by
    ext β
    change (c • α).comp _ h = c • (α.comp _ h)
    exact Ext.smul_comp α _ h c

/-- Explicit formula for `yonedaExtCup` in terms of `Ext.comp` and `Ext.mapExactFunctor`
(`\label{def:sct-eyc-cup}`). -/
lemma yonedaExtCup_apply (F G : C) [PreservesFiniteLimits (tensorLeft F)]
    [PreservesFiniteColimits (tensorLeft F)] {p q r : ℕ} (h : p + q = r)
    (α : Ext.{w} (𝟙_ C) F p) (β : Ext.{w} (𝟙_ C) G q) :
    yonedaExtCup Λ F G h α β =
      α.comp ((Ext.mk₀ (ρ_ F).inv).comp (β.mapExactFunctor (tensorLeft F)) (zero_add q)) h :=
  rfl

/-- On degree `0` morphisms `Ext.mk₀ f` and `Ext.mk₀ g`, `yonedaExtCup` agrees with the monoidal
product `f ⊗ₘ g` precomposed with `(λ_ (𝟙_ C)).inv` (`\label{prop:sct-eyc-cup}`). -/
theorem yonedaExtCup_mk₀ (F G : C) [PreservesFiniteLimits (tensorLeft F)]
    [PreservesFiniteColimits (tensorLeft F)] (f : 𝟙_ C ⟶ F) (g : 𝟙_ C ⟶ G) :
    yonedaExtCup Λ F G (rfl : 0 + 0 = 0) (Ext.mk₀ f) (Ext.mk₀ g) =
      Ext.mk₀ ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g)) := by
  rw [yonedaExtCup_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  congr 1
  calc f ≫ (ρ_ F).inv ≫ (F ◁ g)
      = (f ≫ (ρ_ F).inv) ≫ (F ◁ g) := (Category.assoc _ _ _).symm
    _ = ((ρ_ (𝟙_ C)).inv ≫ (f ▷ 𝟙_ C)) ≫ (F ◁ g) := by
          rw [rightUnitor_inv_naturality f]
    _ = (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) := by
          rw [Category.assoc, ← unitors_inv_equal, ← tensorHom_def]

/-- Left unit law for `yonedaExtCup` (`\label{thm:sct-eyc-cup}`). -/
theorem yonedaExtCup_one_left (G : C) {q : ℕ} (β : Ext.{w} (𝟙_ C) G q) :
    yonedaExtCup Λ (𝟙_ C) G (zero_add q) (Ext.mk₀ (𝟙 (𝟙_ C))) β =
      β.comp (Ext.mk₀ (λ_ G).inv) (add_zero q) := by
  rw [yonedaExtCup_apply, Ext.mk₀_id_comp]
  have hnat := Ext.mapExactFunctor_comp_mk₀_natTransApp β (leftUnitorNatIso C).inv
  rw [Ext.id_mapExactFunctor] at hnat
  change (Ext.mk₀ (ρ_ (𝟙_ C)).inv).comp (β.mapExactFunctor (tensorLeft (𝟙_ C))) (zero_add q) =
    β.comp (Ext.mk₀ (λ_ G).inv) (add_zero q)
  rw [← unitors_inv_equal]
  exact hnat.symm

/-- Right unit law for `yonedaExtCup` (`\label{thm:sct-eyc-cup}`). -/
theorem yonedaExtCup_one_right (F : C) [PreservesFiniteLimits (tensorLeft F)]
    [PreservesFiniteColimits (tensorLeft F)] {p : ℕ} (α : Ext.{w} (𝟙_ C) F p) :
    yonedaExtCup Λ F (𝟙_ C) (add_zero p) α (Ext.mk₀ (𝟙 (𝟙_ C))) =
      α.comp (Ext.mk₀ (ρ_ F).inv) (add_zero p) := by
  rw [yonedaExtCup_apply, Ext.mapExactFunctor_mk₀, CategoryTheory.Functor.map_id]
  change α.comp ((Ext.mk₀ (ρ_ F).inv).comp (Ext.mk₀ (𝟙 (F ⊗ 𝟙_ C))) (zero_add 0)) (add_zero p) = _
  rw [Ext.comp_mk₀_id]

/-- Associativity of `yonedaExtCup` with respect to the monoidal associator `α_ F G H`
(`\label{thm:sct-eyc-cup}`). -/
theorem yonedaExtCup_assoc (F G H : C)
    [PreservesFiniteLimits (tensorLeft F)] [PreservesFiniteColimits (tensorLeft F)]
    [PreservesFiniteLimits (tensorLeft G)] [PreservesFiniteColimits (tensorLeft G)]
    [PreservesFiniteLimits (tensorLeft (F ⊗ G))] [PreservesFiniteColimits (tensorLeft (F ⊗ G))]
    {p q r pq qr s : ℕ} (h₁₂ : p + q = pq) (h₂₃ : q + r = qr)
    (h₁ : pq + r = s) (h₂ : p + qr = s)
    (α : Ext.{w} (𝟙_ C) F p) (β : Ext.{w} (𝟙_ C) G q) (γ : Ext.{w} (𝟙_ C) H r) :
    (yonedaExtCup Λ (F ⊗ G) H h₁ (yonedaExtCup Λ F G h₁₂ α β) γ).comp
        (Ext.mk₀ (α_ F G H).hom) (add_zero s) =
      yonedaExtCup Λ F (G ⊗ H) h₂ α (yonedaExtCup Λ G H h₂₃ β γ) := by
  let τ : tensorLeft (F ⊗ G) ⟶ tensorLeft G ⋙ tensorLeft F :=
    { app := fun X ↦ (α_ F G X).hom
      naturality := fun X Y f ↦ by
        change ((F ⊗ G) ◁ f) ≫ (α_ F G Y).hom = (α_ F G X).hom ≫ (F ◁ (G ◁ f))
        exact associator_naturality_right F G f }
  have hγ : (γ.mapExactFunctor (tensorLeft (F ⊗ G))).comp (Ext.mk₀ (α_ F G H).hom) (add_zero r) =
      (Ext.mk₀ (α_ F G (𝟙_ C)).hom).comp
        ((γ.mapExactFunctor (tensorLeft G)).mapExactFunctor (tensorLeft F)) (zero_add r) := by
    have hnat := Ext.mapExactFunctor_comp_mk₀_natTransApp γ τ
    rw [Ext.comp_mapExactFunctor] at hnat
    exact hnat
  have hρ : (ρ_ (F ⊗ G)).inv ≫ (α_ F G (𝟙_ C)).hom = F ◁ (ρ_ G).inv := by
    rw [Iso.inv_comp_eq, rightUnitor_tensor_hom, Category.assoc, ← whiskerLeft_comp,
      Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]
  have hmρ : Ext.mk₀ (F ◁ (ρ_ G).inv) = (Ext.mk₀ (ρ_ G).inv).mapExactFunctor (tensorLeft F) :=
    (Ext.mapExactFunctor_mk₀ (tensorLeft F) (ρ_ G).inv).symm
  rw [yonedaExtCup_apply, yonedaExtCup_apply, yonedaExtCup_apply, yonedaExtCup_apply]
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, hγ]
  rw [← ext_comp_assoc_zero_left (Ext.mk₀ (ρ_ (F ⊗ G)).inv) (Ext.mk₀ (α_ F G (𝟙_ C)).hom) _
    (zero_add r), Ext.mk₀_comp_mk₀, hρ, hmρ]
  rw [← Ext.mapExactFunctor_comp (tensorLeft F) (Ext.mk₀ (ρ_ G).inv)
    (γ.mapExactFunctor (tensorLeft G)) (zero_add r)]
  rw [Ext.comp_assoc α _ _ h₁₂ h₂₃ (by lia)]
  congr 1
  rw [Ext.comp_assoc (Ext.mk₀ (ρ_ F).inv) _ _ (zero_add q) h₂₃ (by lia)]
  rw [← Ext.mapExactFunctor_comp (tensorLeft F) β _ h₂₃]

/-- Naturality of `yonedaExtCup` under coefficient morphisms `f : F ⟶ F'` and `g : G ⟶ G'`
(`\label{prop:sct-eyc-cup}`). -/
theorem yonedaExtCup_naturality {F F' G G' : C}
    [PreservesFiniteLimits (tensorLeft F)] [PreservesFiniteColimits (tensorLeft F)]
    [PreservesFiniteLimits (tensorLeft F')] [PreservesFiniteColimits (tensorLeft F')]
    (f : F ⟶ F') (g : G ⟶ G') {p q r : ℕ} (h : p + q = r)
    (α : Ext.{w} (𝟙_ C) F p) (β : Ext.{w} (𝟙_ C) G q) :
    (yonedaExtCup Λ F G h α β).comp (Ext.mk₀ (f ⊗ₘ g)) (add_zero r) =
      yonedaExtCup Λ F' G' h
        (α.comp (Ext.mk₀ f) (add_zero p)) (β.comp (Ext.mk₀ g) (add_zero q)) := by
  let τ : tensorLeft F ⟶ tensorLeft F' := (tensoringLeft C).map f
  have hnat : (β.mapExactFunctor (tensorLeft F)).comp (Ext.mk₀ (f ▷ G)) (add_zero q) =
      (Ext.mk₀ (f ▷ 𝟙_ C)).comp (β.mapExactFunctor (tensorLeft F')) (zero_add q) :=
    Ext.mapExactFunctor_comp_mk₀_natTransApp β τ
  have hmg : Ext.mk₀ (F' ◁ g) = (Ext.mk₀ g).mapExactFunctor (tensorLeft F') :=
    (Ext.mapExactFunctor_mk₀ (tensorLeft F') g).symm
  rw [yonedaExtCup_apply, yonedaExtCup_apply, tensorHom_def, ← Ext.mk₀_comp_mk₀]
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero]
  rw [← Ext.comp_assoc_of_third_deg_zero (β.mapExactFunctor (tensorLeft F))
    (Ext.mk₀ (f ▷ G)) (Ext.mk₀ (F' ◁ g))]
  rw [hnat]
  rw [ext_comp_assoc_zero_left (Ext.mk₀ (f ▷ 𝟙_ C)) (β.mapExactFunctor (tensorLeft F'))
    (Ext.mk₀ (F' ◁ g)) (add_zero q), hmg]
  rw [← Ext.mapExactFunctor_comp (tensorLeft F') β (Ext.mk₀ g) (add_zero q)]
  rw [← ext_comp_assoc_zero_left (Ext.mk₀ (ρ_ F).inv) (Ext.mk₀ (f ▷ 𝟙_ C)) _ (zero_add q),
    Ext.mk₀_comp_mk₀, ← rightUnitor_inv_naturality f, ← Ext.mk₀_comp_mk₀]
  rw [ext_comp_assoc_zero_left (Ext.mk₀ f) (Ext.mk₀ (ρ_ F').inv) _ (zero_add q),
    ← Ext.comp_assoc α (Ext.mk₀ f) _ (add_zero p) (zero_add q) (by lia)]

/-- Naturality of `yonedaExtCup` under any exact `Λ`-linear monoidal functor `Φ : C ⥤ D`
(`\label{thm:sct-eyc-cup}`). -/
theorem yonedaExtCup_mapExactFunctor {D : Type*} [Category* D] [Abelian D]
    [CategoryTheory.Linear Λ D] [MonoidalCategory D] [MonoidalPreadditive D]
    [MonoidalLinear Λ D] [HasExt.{w'} D]
    (Φ : C ⥤ D) [Φ.Additive] [Φ.Monoidal]
    [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
    (F G : C)
    [PreservesFiniteLimits (tensorLeft F)] [PreservesFiniteColimits (tensorLeft F)]
    [PreservesFiniteLimits (tensorLeft (Φ.obj F))] [PreservesFiniteColimits (tensorLeft (Φ.obj F))]
    {p q r : ℕ} (h : p + q = r)
    (α : Ext.{w} (𝟙_ C) F p) (β : Ext.{w} (𝟙_ C) G q) :
    (Ext.mk₀ (Functor.LaxMonoidal.ε Φ)).comp
        (((yonedaExtCup Λ F G h α β).mapExactFunctor Φ).comp
          (Ext.mk₀ (Functor.OplaxMonoidal.δ Φ F G)) (add_zero r)) (zero_add r) =
      yonedaExtCup Λ (Φ.obj F) (Φ.obj G) h
        ((Ext.mk₀ (Functor.LaxMonoidal.ε Φ)).comp (α.mapExactFunctor Φ) (zero_add p))
        ((Ext.mk₀ (Functor.LaxMonoidal.ε Φ)).comp (β.mapExactFunctor Φ) (zero_add q)) := by
  let τ : tensorLeft F ⋙ Φ ⟶ Φ ⋙ tensorLeft (Φ.obj F) :=
    { app := fun X ↦ Functor.OplaxMonoidal.δ Φ F X
      naturality := fun X Y f ↦ by
        change Φ.map (F ◁ f) ≫ Functor.OplaxMonoidal.δ Φ F Y =
          Functor.OplaxMonoidal.δ Φ F X ≫ (Φ.obj F ◁ Φ.map f)
        exact (Functor.OplaxMonoidal.δ_natural_right Φ F f).symm }
  have hβ : ((β.mapExactFunctor (tensorLeft F)).mapExactFunctor Φ).comp
        (Ext.mk₀ (Functor.OplaxMonoidal.δ Φ F G)) (add_zero q) =
      (Ext.mk₀ (Functor.OplaxMonoidal.δ Φ F (𝟙_ C))).comp
        ((β.mapExactFunctor Φ).mapExactFunctor (tensorLeft (Φ.obj F))) (zero_add q) := by
    have hnat := Ext.mapExactFunctor_comp_mk₀_natTransApp β τ
    rw [Ext.comp_mapExactFunctor, Ext.comp_mapExactFunctor] at hnat
    exact hnat
  have hρ : Φ.map (ρ_ F).inv ≫ Functor.OplaxMonoidal.δ Φ F (𝟙_ C) =
      (ρ_ (Φ.obj F)).inv ≫ (Φ.obj F ◁ Functor.LaxMonoidal.ε Φ) := by
    rw [Functor.OplaxMonoidal.oplax_right_unitality, Category.assoc, Category.assoc,
      ← whiskerLeft_comp, Functor.Monoidal.η_ε, whiskerLeft_id, Category.comp_id]
  have hmε : Ext.mk₀ (Φ.obj F ◁ Functor.LaxMonoidal.ε Φ) =
      (Ext.mk₀ (Functor.LaxMonoidal.ε Φ)).mapExactFunctor (tensorLeft (Φ.obj F)) :=
    (Ext.mapExactFunctor_mk₀ (tensorLeft (Φ.obj F)) (Functor.LaxMonoidal.ε Φ)).symm
  rw [yonedaExtCup_apply, yonedaExtCup_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀]
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, hβ]
  rw [← ext_comp_assoc_zero_left (Ext.mk₀ (Φ.map (ρ_ F).inv))
    (Ext.mk₀ (Functor.OplaxMonoidal.δ Φ F (𝟙_ C))) _ (zero_add q),
    Ext.mk₀_comp_mk₀, hρ, ← Ext.mk₀_comp_mk₀]
  rw [ext_comp_assoc_zero_left (Ext.mk₀ (ρ_ (Φ.obj F)).inv)
    (Ext.mk₀ (Φ.obj F ◁ Functor.LaxMonoidal.ε Φ)) _ (zero_add q), hmε]
  rw [← Ext.mapExactFunctor_comp (tensorLeft (Φ.obj F)) (Ext.mk₀ (Functor.LaxMonoidal.ε Φ))
    (β.mapExactFunctor Φ) (zero_add q)]
  rw [← ext_comp_assoc_zero_left (Ext.mk₀ (Functor.LaxMonoidal.ε Φ))
    (α.mapExactFunctor Φ) _ h]

end YonedaExtCup

/-! ### 3. `ULift (ZMod n)`-Module Roots of Unity `μ_n`, Tate Twists `μ_n^{⊗ k}`, and Stalks -/

section TateTwistEtale

/-- Universe-lifted coefficient ring `ULift.{u} (ZMod n)` matching `Scheme.{u}`
(`\label{def:sct-eyc-mu}`). -/
abbrev ZModULift (n : ℕ) : Type u := ULift.{u} (ZMod n)

/-- Canonical `ZMod n`-module structure on any additive abelian group annihilated by `n`
(`\label{def:sct-eyc-mu}`). -/
@[instance_reducible] def zmodModuleOfNsmulZero {M : Type*} [AddCommGroup M] (n : ℕ)
    (hn : ∀ x : M, n • x = 0) : Module (ZMod n) M :=
  match n with
  | 0 => inferInstanceAs (Module ℤ M)
  | k + 1 =>
    have hmod : ∀ (m : ℕ) (x : M), (m % (k + 1)) • x = m • x := fun m x ↦ by
      have hd := Nat.div_add_mod m (k + 1)
      calc (m % (k + 1)) • x
          = (m / (k + 1)) • ((k + 1) • x) + (m % (k + 1)) • x := by
              rw [hn x, smul_zero, zero_add]
        _ = ((k + 1) * (m / (k + 1)) + m % (k + 1)) • x := by
              rw [← mul_nsmul', mul_comm (m / (k + 1)), ← add_nsmul]
        _ = m • x := by rw [hd]
    { smul := fun a x ↦ a.val • x
      one_smul := fun x ↦ by
        change ((1 : ℕ) : ZMod (k + 1)).val • x = x
        rw [ZMod.val_natCast, hmod, one_nsmul]
      mul_smul := fun a b x ↦ by
        change (a * b).val • x = a.val • (b.val • x)
        rw [ZMod.val_mul, hmod, mul_nsmul']
      smul_zero := fun a ↦ nsmul_zero a.val
      smul_add := fun a x y ↦ nsmul_add x y a.val
      add_smul := fun a b x ↦ by
        change (a + b).val • x = a.val • x + b.val • x
        rw [ZMod.val_add, hmod, add_nsmul]
      zero_smul := fun x ↦ by
        change (0 : ZMod (k + 1)).val • x = 0
        rw [ZMod.val_zero, zero_nsmul] }

/-- Additive group of `n`-th roots of unity in a commutative ring `A`, viewed as a
`ZModULift.{u} n`-module (`\label{def:sct-eyc-mu}`). -/
@[expose] def RootsOfUnityZMod (A : Type u) [CommRing A] (n : ℕ) : Type u :=
  Additive (rootsOfUnity n A)

instance instAddCommGroupRootsOfUnityZMod (A : Type u) [CommRing A] (n : ℕ) :
    AddCommGroup (RootsOfUnityZMod A n) :=
  inferInstanceAs (AddCommGroup (Additive (rootsOfUnity n A)))

lemma nsmul_rootsOfUnityZMod_eq_zero (A : Type u) [CommRing A] (n : ℕ)
    (u : RootsOfUnityZMod A n) : n • u = 0 := by
  change Additive.ofMul (u.toMul ^ n) = Additive.ofMul (1 : rootsOfUnity n A)
  apply congrArg Additive.ofMul
  apply Subtype.ext
  exact (mem_rootsOfUnity n _).mp u.toMul.prop

instance instModuleZModRootsOfUnityZMod (A : Type u) [CommRing A] (n : ℕ) :
    Module (ZMod n) (RootsOfUnityZMod A n) :=
  zmodModuleOfNsmulZero n (nsmul_rootsOfUnityZMod_eq_zero A n)

instance instModuleZModULiftRootsOfUnityZMod (A : Type u) [CommRing A] (n : ℕ) :
    Module (ZModULift.{u} n) (RootsOfUnityZMod A n) :=
  Module.compHom (RootsOfUnityZMod A n) ULift.ringEquiv.toRingHom

/-- Functorial `ZModULift.{u} n`-linear map on `RootsOfUnityZMod` induced by a ring homomorphism
(`\label{def:sct-eyc-mu}`). -/
@[expose] def rootsOfUnityZModMap {A B : Type u} [CommRing A] [CommRing B] (n : ℕ)
    (φ : A →+* B) : RootsOfUnityZMod A n →ₗ[ZModULift.{u} n] RootsOfUnityZMod B n where
  toFun u := Additive.ofMul ⟨Units.map φ.toMonoidHom u.toMul.1, by
    rw [mem_rootsOfUnity, ← map_pow, (mem_rootsOfUnity n _).mp u.toMul.2, map_one]⟩
  map_add' a b := Subtype.ext (Units.ext (map_mul φ _ _))
  map_smul' r u := by
    let fAdd : RootsOfUnityZMod A n →+ RootsOfUnityZMod B n :=
      { toFun := fun v ↦ Additive.ofMul ⟨Units.map φ.toMonoidHom v.toMul.1, by
          rw [mem_rootsOfUnity, ← map_pow, (mem_rootsOfUnity n _).mp v.toMul.2, map_one]⟩
        map_zero' := Subtype.ext (Units.ext (map_one φ))
        map_add' := fun a b ↦ Subtype.ext (Units.ext (map_mul φ _ _)) }
    cases n with
    | zero => exact map_zsmul fAdd r.down u
    | succ k => exact map_nsmul fAdd r.down.val u

@[simp]
lemma rootsOfUnityZModMap_apply {A B : Type u} [CommRing A] [CommRing B] (n : ℕ) (φ : A →+* B)
    (u : RootsOfUnityZMod A n) :
    (rootsOfUnityZModMap n φ u).toMul.1 = Units.map φ.toMonoidHom u.toMul.1 :=
  rfl

/-- Presheaf of `ZModULift.{u} n`-modules `U ↦ RootsOfUnityZMod Γ(U, ⊤) n` on the small étale site
of `S` (`\label{def:sct-eyc-mu}`). -/
@[expose] def muModEtalePresheaf (S : Scheme.{u}) (n : ℕ) :
    S.Etaleᵒᵖ ⥤ ModuleCat.{u} (ZModULift.{u} n) where
  obj U := ModuleCat.of (ZModULift.{u} n) (RootsOfUnityZMod Γ(U.unop.left, ⊤) n)
  map f := ModuleCat.ofHom (rootsOfUnityZModMap n f.unop.left.appTop.hom)
  map_id U := by
    ext u
    apply congrArg Additive.ofMul
    apply Subtype.ext
    apply Units.ext
    change (Scheme.Hom.appTop (𝟙 U.unop.left)).hom (u.toMul.1 : Γ(U.unop.left, ⊤)) =
      (u.toMul.1 : Γ(U.unop.left, ⊤))
    simp
  map_comp {U V W} f g := by
    ext u
    apply congrArg Additive.ofMul
    apply Subtype.ext
    apply Units.ext
    change (g.unop.left ≫ f.unop.left).appTop.hom (u.toMul.1 : Γ(U.unop.left, ⊤)) =
      g.unop.left.appTop.hom (f.unop.left.appTop.hom (u.toMul.1 : Γ(U.unop.left, ⊤)))
    rw [Scheme.Hom.comp_appTop]
    rfl

private def zmodULiftLinearOfAddHom {n : ℕ} {T : ModuleCat.{u} (ZModULift.{u} n)}
    {A : Type u} [CommRing A] (ψ : (forget₂ (ModuleCat.{u} (ZModULift.{u} n))
      AddCommGrpCat.{u}).obj T ⟶ AddCommGrpCat.of (Additive (rootsOfUnity n A))) :
    T ⟶ ModuleCat.of (ZModULift.{u} n) (RootsOfUnityZMod A n) :=
  ModuleCat.ofHom
    { toFun := ψ.hom
      map_add' := ψ.hom.map_add
      map_smul' := fun r t ↦ by
        cases n with
        | zero =>
          let z : ℤ := r.down
          let y : RootsOfUnityZMod A 0 := ψ.hom t
          have hr : r = z • (1 : ZModULift.{u} 0) :=
            ULift.ext (by change z = z • (1 : ℤ); simp)
          have h1 : r • t = z • t := by
            conv_lhs => rw [hr]
            rw [smul_assoc, one_smul]
          have h2 : r • y = z • y := by
            conv_lhs => rw [hr]
            rw [smul_assoc, one_smul]
          change ψ.hom (r • t) = r • y
          rw [h1, h2]
          exact map_zsmul ψ.hom z t
        | succ k =>
          let y : RootsOfUnityZMod A (k + 1) := ψ.hom t
          have hr : r = r.down.val • (1 : ZModULift.{u} (k + 1)) :=
            ULift.ext (by
              change r.down = r.down.val • (1 : ZMod (k + 1))
              rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val])
          have h1 : r • t = r.down.val • t := by
            conv_lhs => rw [hr]
            rw [smul_assoc, one_smul]
          have h2 : r • y = r.down.val • y := by
            conv_lhs => rw [hr]
            rw [smul_assoc, one_smul]
          change ψ.hom (r • t) = r • y
          rw [h1, h2]
          exact map_nsmul ψ.hom r.down.val t }

/-- The `ZModULift.{u} n`-module roots-of-unity sheaf `μ_{n, S}` on the small étale site of `S`
(`\label{def:sct-eyc-mu}`). -/
@[expose] def muModEtaleSheaf (S : Scheme.{u}) (n : ℕ) :
    Sheaf (smallEtaleTopology S) (ModuleCat.{u} (ZModULift.{u} n)) where
  obj := muModEtalePresheaf S n
  property := fun T ↦ by
    let F := forget₂ (ModuleCat.{u} (ZModULift.{u} n)) AddCommGrpCat.{u}
    have hsh : Presieve.IsSheaf (smallEtaleTopology S)
        ((muEtaleSheaf S n).obj ⋙ coyoneda.obj (op (F.obj T))) :=
      (muEtaleSheaf S n).2 (F.obj T)
    let e : (muEtaleSheaf S n).obj ⋙ coyoneda.obj (op (F.obj T)) ≅
        muModEtalePresheaf S n ⋙ coyoneda.obj (op T) :=
      NatIso.ofComponents
        (fun U ↦ Equiv.toIso
          { toFun := fun ψ ↦ zmodULiftLinearOfAddHom ψ
            invFun := fun φ ↦ AddCommGrpCat.ofHom φ.hom.toAddMonoidHom
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl })
        (fun _ ↦ by
          ext ψ
          rfl)
    exact Presieve.isSheaf_iso (smallEtaleTopology S) e hsh

/-- Evaluation of sections of `muModEtaleSheaf S n` at a geometric point `s : Spec Ω ⟶ S`,
giving a canonical `ZModULift.{u} n`-linear morphism from the geometric stalk into `μ_n(Ω)`
(`\label{def:sct-eyc-stalk}`). -/
def muModEtaleStalkEval (S : Scheme.{u}) (n : ℕ) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ S) :
    (etaleStalk (ZModULift.{u} n) s).obj (muModEtaleSheaf S n) ⟶
      ModuleCat.of (ZModULift.{u} n) (RootsOfUnityZMod Ω n) :=
  (pointSmallEtale s).presheafFiberDesc
    (fun U u ↦ ModuleCat.ofHom (rootsOfUnityZModMap n
      ((Scheme.ΓSpecIso (.of Ω)).hom.hom.comp u.left.appTop.hom)))
    (fun {U V} f u ↦ by
      ext α
      apply congrArg Additive.ofMul
      apply Subtype.ext
      apply Units.ext
      let uL : Spec (.of Ω) ⟶ U.left := u.left
      have hcomp : (uL ≫ f.left).appTop = f.left.appTop ≫ uL.appTop :=
        Scheme.Hom.comp_appTop uL f.left
      exact (congrArg (fun θ : Γ(V.left, ⊤) ⟶ Γ(Spec (.of Ω), ⊤) ↦
        (Scheme.ΓSpecIso (.of Ω)).hom.hom (θ.hom (α.toMul.1 : Γ(V.left, ⊤)))) hcomp).symm)

private lemma muModEtaleStalkEval_toPresheafFiber (S : Scheme.{u}) (n : ℕ)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (U : S.Etale) (u : (pointSmallEtale s).fiber.obj U) (α : RootsOfUnityZMod Γ(U.left, ⊤) n) :
    muModEtaleStalkEval S n s
        ((pointSmallEtale s).toPresheafFiber U u (muModEtaleSheaf S n).obj α) =
      rootsOfUnityZModMap n ((Scheme.ΓSpecIso (.of Ω)).hom.hom.comp u.left.appTop.hom) α := by
  unfold muModEtaleStalkEval
  exact ConcreteCategory.congr_hom
    ((pointSmallEtale s).toPresheafFiber_presheafFiberDesc
      (P := (muModEtaleSheaf S n).obj) _ _ U u) α

private lemma geom_sum_mul_sub_one {B : Type*} [CommRing B] (γ : B) :
    ∀ n : ℕ, (∑ i ∈ Finset.range n, γ ^ i) * (γ - 1) = γ ^ n - 1
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, add_mul, geom_sum_mul_sub_one γ k]
    ring

private lemma stalk_ker_vanish_on_affine {S : Scheme.{u}} {n : ℕ}
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) (hnΩ : IsUnit (n : Ω))
    (U : S.Etale) (u : (pointSmallEtale s).fiber.obj U) (α : RootsOfUnityZMod Γ(U.left, ⊤) n)
    (hαΩ : (Scheme.ΓSpecIso (.of Ω)).hom.hom (u.left.appTop.hom (α.toMul.1 : Γ(U.left, ⊤))) = 1)
    (B : CommRingCat.{u}) (f₁ : Spec B ⟶ U.left) [IsOpenImmersion f₁]
    (uB : Spec (.of Ω) ⟶ Spec B) (huB : uB ≫ f₁ = u.left) :
    (pointSmallEtale s).toPresheafFiber U u (muModEtaleSheaf S n).obj α = 0 := by
  have : Etale U.hom := U.prop
  have : Etale f₁ := inferInstance
  let ψB : B ⟶ CommRingCat.of Ω := Spec.preimage uB
  have huB_eq : Spec.map ψB = uB := Spec.map_preimage uB
  let gB : Γ(U.left, ⊤) ⟶ B := f₁.appTop ≫ (Scheme.ΓSpecIso B).hom
  let γ : B := gB.hom (α.toMul.1 : Γ(U.left, ⊤))
  have hγpow : γ ^ n = 1 := by
    rw [← map_pow]
    have hαpow : (α.toMul.1 : Γ(U.left, ⊤)) ^ n = 1 :=
      congrArg Units.val ((mem_rootsOfUnity n _).mp α.toMul.2)
    rw [hαpow, map_one]
  have hSpecΩ : ψB ≫ (Scheme.ΓSpecIso (.of Ω)).inv = (Scheme.ΓSpecIso B).inv ≫ uB.appTop := by
    rw [← huB_eq]
    exact (congrArg Quiver.Hom.unop (ΓSpec.adjunction.counit.naturality ψB.op)).symm
  have hψγ : ψB.hom γ = 1 := by
    have hspec' : (Scheme.ΓSpecIso (.of Ω)).hom.hom (uB.appTop.hom ((Scheme.ΓSpecIso B).inv.hom
        γ)) = ψB.hom γ :=
      congrArg (fun θ : B ⟶ CommRingCat.of Ω ↦ θ.hom γ)
        (show (Scheme.ΓSpecIso B).inv ≫ uB.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom = ψB by
          rw [← Category.assoc, ← hSpecΩ, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    rw [← hspec']
    have hid : (Scheme.ΓSpecIso B).inv.hom γ = f₁.appTop.hom (α.toMul.1 : Γ(U.left, ⊤)) :=
      congrArg (fun θ : Γ(Spec B, ⊤) ⟶ Γ(Spec B, ⊤) ↦
        θ.hom (f₁.appTop.hom (α.toMul.1 : Γ(U.left, ⊤)))) (Scheme.ΓSpecIso B).hom_inv_id
    rw [hid]
    have hcomp : uB.appTop.hom (f₁.appTop.hom (α.toMul.1 : Γ(U.left, ⊤))) =
        u.left.appTop.hom (α.toMul.1 : Γ(U.left, ⊤)) := by
      have h1 := Scheme.Hom.comp_appTop uB f₁
      rw [huB] at h1
      exact (congrArg (fun θ : Γ(U.left, ⊤) ⟶ Γ(Spec (.of Ω), ⊤) ↦
        θ.hom (α.toMul.1 : Γ(U.left, ⊤))) h1).symm
    rw [hcomp]
    exact hαΩ
  let d : B := ∑ k ∈ Finset.range n, γ ^ k
  have hd_unit : IsUnit (ψB.hom d) := by
    have hval : ψB.hom d = (n : Ω) := by
      simp only [d, map_sum, map_pow, hψγ, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
    rw [hval]
    exact hnΩ
  let B' : CommRingCat.{u} := CommRingCat.of (Localization.Away d)
  let ιLocHom : B ⟶ B' := CommRingCat.ofHom (algebraMap B (Localization.Away d))
  let ιLoc : Spec B' ⟶ Spec B := Spec.map ιLocHom
  have : IsOpenImmersion ιLoc := Scheme.isOpenImmersion_SpecMap_localizationAway (R := B) d
  have : Etale ιLoc := inferInstance
  let V : S.Etale := Etale.mk (ιLoc ≫ f₁ ≫ U.hom)
  let gVU : V ⟶ U :=
    (Etale.forgetFullyFaithful S).preimage (Over.homMk (ιLoc ≫ f₁) (Category.assoc _ _ _))
  let ψLoc : B' ⟶ CommRingCat.of Ω :=
    CommRingCat.ofHom (IsLocalization.Away.lift d hd_unit)
  have hψLoc : ιLocHom ≫ ψLoc = ψB := by
    ext b
    exact IsLocalization.Away.lift_eq d hd_unit b
  let uV : Spec (.of Ω) ⟶ V.left := Spec.map ψLoc
  have huV_comp : uV ≫ gVU.left = u.left := by
    change Spec.map ψLoc ≫ (ιLoc ≫ f₁) = u.left
    rw [← Category.assoc, ← Spec.map_comp, hψLoc, huB_eq, huB]
  let v : (pointSmallEtale s).fiber.obj V :=
    Over.homMk uV (by
      change uV ≫ (ιLoc ≫ f₁ ≫ U.hom) = s
      have huw : u.left ≫ U.hom = s := Over.w u
      exact (congrArg (uV ≫ ·) (Category.assoc ιLoc f₁ U.hom).symm).trans <|
        (Category.assoc uV (ιLoc ≫ f₁) U.hom).symm.trans <|
        (congrArg (· ≫ U.hom) huV_comp).trans huw)
  have hfv : (pointSmallEtale s).fiber.map gVU v = u :=
    Over.OverMorphism.ext huV_comp
  have hαV : (muModEtaleSheaf S n).obj.map gVU.op α = 0 := by
    apply congrArg Additive.ofMul
    apply Subtype.ext
    apply Units.ext
    have hspecLoc : ιLocHom ≫ (Scheme.ΓSpecIso B').inv =
        (Scheme.ΓSpecIso B).inv ≫ ιLoc.appTop :=
      (congrArg Quiver.Hom.unop (ΓSpec.adjunction.counit.naturality ιLocHom.op)).symm
    have hγloc : algebraMap B (Localization.Away d) γ = 1 := by
      have hmul : algebraMap B (Localization.Away d) d *
          (algebraMap B (Localization.Away d) γ - 1) = 0 := by
        rw [← map_one (algebraMap B (Localization.Away d)), ← map_sub, ← map_mul,
          geom_sum_mul_sub_one γ n, hγpow, sub_self, map_zero]
      have hu : IsUnit (algebraMap B (Localization.Away d) d) :=
        IsLocalization.Away.algebraMap_isUnit d
      exact sub_eq_zero.mp (hu.mul_right_eq_zero.mp hmul)
    have hcomp_app : gVU.left.appTop = f₁.appTop ≫ ιLoc.appTop :=
      Scheme.Hom.comp_appTop ιLoc f₁
    have h1 : gVU.left.appTop.hom (α.toMul.1 : Γ(U.left, ⊤)) =
        ιLoc.appTop.hom (f₁.appTop.hom (α.toMul.1 : Γ(U.left, ⊤))) :=
      congrArg (fun θ : Γ(U.left, ⊤) ⟶ Γ(V.left, ⊤) ↦ θ.hom (α.toMul.1 : Γ(U.left, ⊤))) hcomp_app
    change gVU.left.appTop.hom (α.toMul.1 : Γ(U.left, ⊤)) = 1
    rw [h1]
    have hid : (Scheme.ΓSpecIso B).inv.hom γ = f₁.appTop.hom (α.toMul.1 : Γ(U.left, ⊤)) :=
      congrArg (fun θ : Γ(Spec B, ⊤) ⟶ Γ(Spec B, ⊤) ↦
        θ.hom (f₁.appTop.hom (α.toMul.1 : Γ(U.left, ⊤)))) (Scheme.ΓSpecIso B).hom_inv_id
    rw [← hid]
    have happ := congrArg (fun θ : B ⟶ Γ(Spec B', ⊤) ↦ θ.hom γ) hspecLoc.symm
    refine happ.trans ?_
    change (Scheme.ΓSpecIso B').inv.hom (algebraMap B (Localization.Away d) γ) = 1
    rw [hγloc, map_one]
  have hstep := (pointSmallEtale s).toPresheafFiber_w_apply gVU v (muModEtaleSheaf S n).obj α
  rw [hfv, hαV, map_zero] at hstep
  exact hstep.symm

private lemma stalk_eval_surj_on_affine {S : Scheme.{u}} {n : ℕ} (hn : IsUnit (n : Γ(S, ⊤)))
    (hn0 : n ≠ 0) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (R₀ : CommRingCat.{u}) (f₁ : Spec R₀ ⟶ S) [IsOpenImmersion f₁]
    (sR : Spec (.of Ω) ⟶ Spec R₀) (hsR : sR ≫ f₁ = s) (ζ : RootsOfUnityZMod Ω n) :
    ∃ z, muModEtaleStalkEval S n s z = ζ := by
  have : Etale f₁ := inferInstance
  let ψR : R₀ ⟶ CommRingCat.of Ω := Spec.preimage sR
  have hsR_eq : Spec.map ψR = sR := Spec.map_preimage sR
  have hnR : IsUnit (n : R₀) := by
    simpa only [map_natCast] using
      (hn.map f₁.appTop.hom).map (Scheme.ΓSpecIso R₀).hom.hom
  let B : Type u := standardTameCover R₀ (1 : R₀) n
  have : Algebra.Etale R₀ B := standardTameCover_etale isUnit_one hnR
  let ιB : R₀ ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap R₀ B)
  let q : Spec (.of B) ⟶ Spec R₀ := Spec.map ιB
  have : Etale q :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  let U : S.Etale := Etale.mk (q ≫ f₁)
  let wB : B := AdjoinRoot.root (Polynomial.X ^ n - Polynomial.C (1 : R₀))
  have hwB_pow : wB ^ n = 1 := by
    have hrt : Polynomial.aeval wB (Polynomial.X ^ n - Polynomial.C (1 : R₀)) = 0 :=
      (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hrt
    exact hrt.trans (map_one (algebraMap R₀ B))
  let wBUnit : Bˣ :=
    ⟨wB, wB ^ (n - 1),
      by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0), hwB_pow],
      by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0), hwB_pow]⟩
  let zΩ : Ω := (ζ.toMul.1 : Ω)
  have hzΩ_pow : zΩ ^ n = 1 := congrArg Units.val ((mem_rootsOfUnity n _).mp ζ.toMul.2)
  have hlift_cond : Polynomial.eval₂ ψR.hom zΩ (Polynomial.X ^ n - Polynomial.C (1 : R₀)) = 0 := by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      map_one, hzΩ_pow, sub_self]
  let ψB : CommRingCat.of B ⟶ CommRingCat.of Ω :=
    CommRingCat.ofHom (AdjoinRoot.lift ψR.hom zΩ hlift_cond)
  have hψB_comp : ιB ≫ ψB = ψR := by
    ext r
    exact AdjoinRoot.lift_of hlift_cond
  let uL : Spec (.of Ω) ⟶ Spec (.of B) := Spec.map ψB
  let u : (pointSmallEtale s).fiber.obj U :=
    Over.homMk uL (by
      change Spec.map ψB ≫ (q ≫ f₁) = s
      rw [← Category.assoc, ← Spec.map_comp, hψB_comp, hsR_eq, hsR])
  let uB : Γ(Spec (.of B), ⊤)ˣ :=
    Units.map (Scheme.ΓSpecIso (.of B)).inv.hom.toMonoidHom wBUnit
  have huB : uB ^ n = 1 := Units.ext (by
    change ((Scheme.ΓSpecIso (.of B)).inv.hom wB) ^ n = 1
    exact (map_pow (Scheme.ΓSpecIso (.of B)).inv.hom wB n).symm.trans
      ((congrArg (Scheme.ΓSpecIso (.of B)).inv.hom hwB_pow).trans
        (map_one (Scheme.ΓSpecIso (.of B)).inv.hom)))
  let αU : RootsOfUnityZMod Γ(U.left, ⊤) n :=
    Additive.ofMul ⟨uB, (mem_rootsOfUnity n uB).mpr huB⟩
  refine ⟨(pointSmallEtale s).toPresheafFiber U u (muModEtaleSheaf S n).obj αU, ?_⟩
  rw [muModEtaleStalkEval_toPresheafFiber]
  apply congrArg Additive.ofMul
  apply Subtype.ext
  apply Units.ext
  change (Scheme.ΓSpecIso (.of Ω)).hom.hom
      (uL.appTop.hom ((Scheme.ΓSpecIso (.of B)).inv.hom wB)) = zΩ
  have hSpecB : ψB ≫ (Scheme.ΓSpecIso (.of Ω)).inv =
      (Scheme.ΓSpecIso (.of B)).inv ≫ uL.appTop :=
    (congrArg Quiver.Hom.unop (ΓSpec.adjunction.counit.naturality ψB.op)).symm
  have hcomm : (Scheme.ΓSpecIso (.of B)).inv ≫ uL.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom = ψB :=
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ (Scheme.ΓSpecIso (.of Ω)).hom) hSpecB.symm).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg (ψB ≫ ·) (Scheme.ΓSpecIso (.of Ω)).inv_hom_id).trans (Category.comp_id _)
  have h1 := congrArg (fun θ : CommRingCat.of B ⟶ CommRingCat.of Ω ↦ θ.hom wB) hcomm
  exact h1.trans (AdjoinRoot.lift_root hlift_cond)

/-- **Geometric Stalk of `μ_n`** (`\label{thm:sct-eyc-stalk}`): whenever `n` is invertible in
`Γ(S, ⊤)`, the evaluation map from the geometric stalk of `muModEtaleSheaf S n` at any geometric
point `s : Spec Ω ⟶ S` to `μ_n(Ω)` is an isomorphism of `ZModULift.{u} n`-modules. -/
theorem isIso_muModEtaleStalkEval (S : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤)))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) :
    IsIso (muModEtaleStalkEval S n s) := by
  let φS : Γ(S, ⊤) →+* Ω := (Scheme.ΓSpecIso (.of Ω)).hom.hom.comp s.appTop.hom
  have hnΩ : IsUnit (n : Ω) := by
    simpa only [map_natCast] using hn.map φS
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    exact hnΩ.ne_zero (Nat.cast_zero)
  let p0 : Spec (.of Ω) := ⟨⊥, inferInstance⟩
  have huniq : ∀ y : Spec (.of Ω), y = p0 := fun y ↦ Subsingleton.elim y p0
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨U, u, α, rfl⟩ := (pointSmallEtale s).toPresheafFiber_jointly_surjective z
    have hαΩ : (Scheme.ΓSpecIso (.of Ω)).hom.hom (u.left.appTop.hom (α.toMul.1 : Γ(U.left, ⊤))) =
        (1 : Ω) := by
      have hval := (muModEtaleStalkEval_toPresheafFiber S n s U u α).symm.trans hz
      exact congrArg (fun x : RootsOfUnityZMod Ω n ↦ (x.toMul.1 : Ω)) hval
    let xU : U.left := u.left p0
    let i := U.left.affineCover.idx xU
    let X₀ : Scheme.{u} := U.left.affineCover.X i
    let f₀ : X₀ ⟶ U.left := U.left.affineCover.f i
    let B : CommRingCat.{u} := Γ(X₀, ⊤)
    let f₁ : Spec B ⟶ U.left := X₀.isoSpec.inv ≫ f₀
    have : IsOpenImmersion f₀ := inferInstance
    have : IsOpenImmersion f₁ := inferInstance
    obtain ⟨x₀, hx₀⟩ := U.left.affineCover.covers xU
    have hrange : Set.range u.left ⊆ Set.range f₁ := by
      rintro _ ⟨y, rfl⟩
      rw [huniq y]
      refine ⟨X₀.isoSpec.hom x₀, ?_⟩
      change f₀ ((X₀.isoSpec.hom ≫ X₀.isoSpec.inv) x₀) = xU
      rw [X₀.isoSpec.hom_inv_id]
      exact hx₀
    let uB : Spec (.of Ω) ⟶ Spec B := IsOpenImmersion.lift f₁ u.left hrange
    exact stalk_ker_vanish_on_affine s hnΩ U u α hαΩ B f₁ uB
      (IsOpenImmersion.lift_fac f₁ u.left hrange)
  · intro ζ
    let xS : S := s p0
    let i := S.affineCover.idx xS
    let X₀ : Scheme.{u} := S.affineCover.X i
    let f₀ : X₀ ⟶ S := S.affineCover.f i
    let R₀ : CommRingCat.{u} := Γ(X₀, ⊤)
    let f₁ : Spec R₀ ⟶ S := X₀.isoSpec.inv ≫ f₀
    have : IsOpenImmersion f₀ := inferInstance
    have : IsOpenImmersion f₁ := inferInstance
    obtain ⟨x₀, hx₀⟩ := S.affineCover.covers xS
    have hrange : Set.range s ⊆ Set.range f₁ := by
      rintro _ ⟨y, rfl⟩
      rw [huniq y]
      refine ⟨X₀.isoSpec.hom x₀, ?_⟩
      change f₀ ((X₀.isoSpec.hom ≫ X₀.isoSpec.inv) x₀) = xS
      rw [X₀.isoSpec.hom_inv_id]
      exact hx₀
    let sR : Spec (.of Ω) ⟶ Spec R₀ := IsOpenImmersion.lift f₁ s hrange
    exact stalk_eval_surj_on_affine hn hn0 s R₀ f₁ sR (IsOpenImmersion.lift_fac f₁ s hrange) ζ

/-- For a separably closed field `Ω` with `n` invertible in `Ω`, `RootsOfUnityZMod Ω n` is
isomorphic as a `ZModULift.{u} n`-module to `ZModULift.{u} n` (`\label{lem:sct-eyc-stalk}`). -/
def rootsOfUnityZModLinearEquivSelf {Ω : Type u} [Field Ω] [IsSepClosed Ω] (n : ℕ)
    (hn : IsUnit (n : Ω)) : ZModULift.{u} n ≃ₗ[ZModULift.{u} n] RootsOfUnityZMod Ω n := by
  have : NeZero (n : Ω) := ⟨hn.ne_zero⟩
  have : NeZero n := NeZero.of_neZero_natCast Ω
  have : HasEnoughRootsOfUnity Ω n := IsSepClosed.hasEnoughRootsOfUnity Ω n
  let ζ0 : Ω := Classical.choose (HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω n)
  have hζ0 : IsPrimitiveRoot ζ0 n :=
    Classical.choose_spec (HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω n)
  have hζu : IsUnit ζ0 :=
    (isUnit_pow_iff (NeZero.ne n)).mp (by rw [hζ0.pow_eq_one]; exact isUnit_one)
  let ζ : RootsOfUnityZMod Ω n :=
    Additive.ofMul ⟨hζu.unit, by
      rw [mem_rootsOfUnity]
      exact Units.ext hζ0.pow_eq_one⟩
  let f : ZModULift.{u} n →ₗ[ZModULift.{u} n] RootsOfUnityZMod Ω n :=
    LinearMap.toSpanSingleton (ZModULift.{u} n) (RootsOfUnityZMod Ω n) ζ
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha1 : (ζ.toMul.1 : Ω) ^ a.down.val = 1 := by
      cases n with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ k =>
        exact congrArg (fun x : RootsOfUnityZMod Ω (k + 1) ↦ (x.toMul.1 : Ω)) ha
    have hdvd : n ∣ a.down.val := hζ0.dvd_of_pow_eq_one a.down.val ha1
    have hlt : a.down.val < n := ZMod.val_lt a.down
    have h0 : a.down.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact ULift.ext ((ZMod.val_eq_zero a.down).mp h0)
  have : Finite (rootsOfUnity n Ω) :=
    Nat.finite_of_card_ne_zero (hζ0.card_rootsOfUnity.symm ▸ NeZero.ne n)
  have : Finite (RootsOfUnityZMod Ω n) := Finite.of_equiv (rootsOfUnity n Ω) Additive.ofMul
  let hFin : Fintype (RootsOfUnityZMod Ω n) := Fintype.ofFinite _
  have hcard : Fintype.card (RootsOfUnityZMod Ω n) = Fintype.card (ZModULift.{u} n) := by
    rw [Fintype.card_ulift, ZMod.card, ← Nat.card_eq_fintype_card]
    exact hζ0.card_rootsOfUnity
  exact LinearEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, hcard.symm⟩)

/-- **Rank-1 Freeness of Geometric Stalks of `μ_n`** (`\label{thm:sct-eyc-stalk}`): whenever `n`
is invertible in `Γ(S, ⊤)`, every geometric stalk of `muModEtaleSheaf S n` is isomorphic to
`ZModULift.{u} n` as a `ZModULift.{u} n`-module. -/
def etaleStalkMuModEtaleSheafIsoSelf (S : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤)))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) :
    (etaleStalk (ZModULift.{u} n) s).obj (muModEtaleSheaf S n) ≅
      ModuleCat.of (ZModULift.{u} n) (ZModULift.{u} n) :=
  have hnΩ : IsUnit (n : Ω) := by
    simpa only [map_natCast] using (hn.map s.appTop.hom).map (Scheme.ΓSpecIso (.of Ω)).hom.hom
  have : IsIso (muModEtaleStalkEval S n s) := isIso_muModEtaleStalkEval S n hn s
  asIso (muModEtaleStalkEval S n s) ≪≫
    (rootsOfUnityZModLinearEquivSelf n hnΩ).symm.toModuleIso

/-- `muModEtaleSheaf S n` is stalkwise flat whenever `n` is invertible in `Γ(S, ⊤)`
(`\label{thm:sct-eyc-stalk}`). -/
theorem isStalkwiseFlat_muModEtaleSheaf (S : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤))) :
    IsStalkwiseFlat (ZModULift.{u} n) (muModEtaleSheaf S n) := fun _ _ _ s ↦
  Module.Flat.of_linearEquiv (etaleStalkMuModEtaleSheafIsoSelf S n hn s).toLinearEquiv

/-- The `k`-th Tate-twist étale sheaf `μ_{n, S}^{⊗ k}` in
`Sheaf (smallEtaleTopology S) (ModuleCat.{u} (ZModULift.{u} n))` (`\label{def:sct-eyc-tate}`). -/
abbrev tateTwistEtaleSheaf (S : Scheme.{u}) (n : ℕ) :
    ℕ → Sheaf (smallEtaleTopology S) (ModuleCat.{u} (ZModULift.{u} n))
  | 0 => 𝟙_ (Sheaf (smallEtaleTopology S) (ModuleCat.{u} (ZModULift.{u} n)))
  | k + 1 => tateTwistEtaleSheaf S n k ⊗ muModEtaleSheaf S n

/-- Every Tate-twist étale sheaf `μ_{n, S}^{⊗ k}` is stalkwise flat whenever `n` is invertible in
`Γ(S, ⊤)` (`\label{thm:sct-eyc-tate}`). -/
theorem isStalkwiseFlat_tateTwistEtaleSheaf (S : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤))) :
    ∀ k : ℕ, IsStalkwiseFlat (ZModULift.{u} n) (tateTwistEtaleSheaf S n k)
  | 0 => isStalkwiseFlat_tensorUnit (ZModULift.{u} n)
  | k + 1 => isStalkwiseFlat_tensor (ZModULift.{u} n)
      (isStalkwiseFlat_tateTwistEtaleSheaf S n hn k)
      (isStalkwiseFlat_muModEtaleSheaf S n hn)

/-- Canonical monoidal multiplication isomorphism
`μ_{n, S}^{⊗ a} ⊗ μ_{n, S}^{⊗ b} ≅ μ_{n, S}^{⊗ (a + b)}` (`\label{def:sct-eyc-tate}`). -/
@[expose] def tateTwistMulIso (S : Scheme.{u}) (n : ℕ) (a : ℕ) :
    ∀ b : ℕ, tateTwistEtaleSheaf S n a ⊗ tateTwistEtaleSheaf S n b ≅
      tateTwistEtaleSheaf S n (a + b)
  | 0 => ρ_ (tateTwistEtaleSheaf S n a)
  | b + 1 =>
    (α_ (tateTwistEtaleSheaf S n a) (tateTwistEtaleSheaf S n b) (muModEtaleSheaf S n)).symm ≪≫
      whiskerRightIso (tateTwistMulIso S n a b) (muModEtaleSheaf S n)

/-- Degree-reindexed Tate-twist multiplication isomorphism for `a + b = c`
(`\label{def:sct-eyc-tate}`). -/
@[expose] def tateTwistMulIsoOfEq (S : Scheme.{u}) (n : ℕ) {a b c : ℕ} (h : a + b = c) :
    tateTwistEtaleSheaf S n a ⊗ tateTwistEtaleSheaf S n b ≅ tateTwistEtaleSheaf S n c :=
  tateTwistMulIso S n a b ≪≫ eqToIso (congrArg (tateTwistEtaleSheaf S n) h)

private lemma eqToHom_tateTwist_succ (S : Scheme.{u}) (n : ℕ) {x y : ℕ} (h : x = y) :
    eqToHom (congrArg (fun k ↦ tateTwistEtaleSheaf S n k ⊗ muModEtaleSheaf S n) h) =
      eqToHom (congrArg (tateTwistEtaleSheaf S n) h) ▷ muModEtaleSheaf S n := by
  subst h
  simp

lemma tateTwistMulIso_zero_left (S : Scheme.{u}) (n : ℕ) :
    ∀ b : ℕ, (tateTwistMulIsoOfEq S n (zero_add b)).hom = (λ_ (tateTwistEtaleSheaf S n b)).hom
  | 0 => by
    change (ρ_ (𝟙_ _)).hom ≫ 𝟙 _ = (λ_ (𝟙_ _)).hom
    rw [Category.comp_id, unitors_equal]
  | b + 1 => by
    have ih : (tateTwistMulIso S n 0 b).hom ≫
        eqToHom (congrArg (tateTwistEtaleSheaf S n) (zero_add b)) =
        (λ_ (tateTwistEtaleSheaf S n b)).hom :=
      tateTwistMulIso_zero_left S n b
    change ((α_ (𝟙_ _) (tateTwistEtaleSheaf S n b) (muModEtaleSheaf S n)).inv ≫
        (tateTwistMulIso S n 0 b).hom ▷ muModEtaleSheaf S n) ≫
      eqToHom (congrArg (fun k ↦ tateTwistEtaleSheaf S n k ⊗ muModEtaleSheaf S n) (zero_add b)) =
        (λ_ (tateTwistEtaleSheaf S n b ⊗ muModEtaleSheaf S n)).hom
    rw [eqToHom_tateTwist_succ S n (zero_add b), Category.assoc, ← comp_whiskerRight, ih]
    exact (leftUnitor_tensor_hom (tateTwistEtaleSheaf S n b) (muModEtaleSheaf S n)).symm

lemma tateTwistMulIso_zero_right (S : Scheme.{u}) (n : ℕ) (a : ℕ) :
    (tateTwistMulIsoOfEq S n (add_zero a)).hom = (ρ_ (tateTwistEtaleSheaf S n a)).hom := by
  change (ρ_ (tateTwistEtaleSheaf S n a)).hom ≫ 𝟙 _ = _
  exact Category.comp_id _

lemma tateTwistMulIso_assoc (S : Scheme.{u}) (n : ℕ) (a b : ℕ) :
    ∀ c : ℕ,
      ((tateTwistMulIso S n a b).hom ▷ tateTwistEtaleSheaf S n c) ≫
          (tateTwistMulIso S n (a + b) c).hom ≫
          eqToHom (congrArg (tateTwistEtaleSheaf S n) (Nat.add_assoc a b c)) =
        (α_ (tateTwistEtaleSheaf S n a) (tateTwistEtaleSheaf S n b)
            (tateTwistEtaleSheaf S n c)).hom ≫
          (tateTwistEtaleSheaf S n a ◁ (tateTwistMulIso S n b c).hom) ≫
          (tateTwistMulIso S n a (b + c)).hom
  | 0 => by
    change ((tateTwistMulIso S n a b).hom ▷ 𝟙_ _) ≫ (ρ_ (tateTwistEtaleSheaf S n (a + b))).hom ≫
        𝟙 _ =
      (α_ (tateTwistEtaleSheaf S n a) (tateTwistEtaleSheaf S n b) (𝟙_ _)).hom ≫
        (tateTwistEtaleSheaf S n a ◁ (ρ_ (tateTwistEtaleSheaf S n b)).hom) ≫
        (tateTwistMulIso S n a b).hom
    rw [Category.comp_id, rightUnitor_naturality, ← Category.assoc, ← rightUnitor_tensor_hom]
  | c + 1 => by
    have ih := tateTwistMulIso_assoc S n a b c
    let A := tateTwistEtaleSheaf S n a
    let B := tateTwistEtaleSheaf S n b
    let C := tateTwistEtaleSheaf S n c
    let M := muModEtaleSheaf S n
    change ((tateTwistMulIso S n a b).hom ▷ (C ⊗ M)) ≫
        ((α_ (tateTwistEtaleSheaf S n (a + b)) C M).inv ≫
          (tateTwistMulIso S n (a + b) c).hom ▷ M) ≫
        eqToHom (congrArg (fun k ↦ tateTwistEtaleSheaf S n k ⊗ M) (Nat.add_assoc a b c)) =
      (α_ A B (C ⊗ M)).hom ≫
        (A ◁ ((α_ B C M).inv ≫ (tateTwistMulIso S n b c).hom ▷ M)) ≫
        (α_ A (tateTwistEtaleSheaf S n (b + c)) M).inv ≫
        (tateTwistMulIso S n a (b + c)).hom ▷ M
    rw [eqToHom_tateTwist_succ S n (Nat.add_assoc a b c)]
    have hnat1 : ((tateTwistMulIso S n a b).hom ▷ (C ⊗ M)) ≫
        (α_ (tateTwistEtaleSheaf S n (a + b)) C M).inv =
      (α_ (A ⊗ B) C M).inv ≫ (((tateTwistMulIso S n a b).hom ▷ C) ▷ M) :=
      associator_inv_naturality_left (tateTwistMulIso S n a b).hom C M
    have hstep1 :
        ((tateTwistMulIso S n a b).hom ▷ (C ⊗ M)) ≫
          ((α_ (tateTwistEtaleSheaf S n (a + b)) C M).inv ≫
            (tateTwistMulIso S n (a + b) c).hom ▷ M) ≫
          (eqToHom (congrArg (tateTwistEtaleSheaf S n) (Nat.add_assoc a b c)) ▷ M) =
        (α_ (A ⊗ B) C M).inv ≫
          (((α_ A B C).hom ≫ (A ◁ (tateTwistMulIso S n b c).hom) ≫
            (tateTwistMulIso S n a (b + c)).hom) ▷ M) := by
      rw [← Category.assoc ((tateTwistMulIso S n a b).hom ▷ (C ⊗ M)),
        ← Category.assoc ((tateTwistMulIso S n a b).hom ▷ (C ⊗ M)), hnat1,
        Category.assoc, Category.assoc,
        ← comp_whiskerRight, ← comp_whiskerRight, ih]
    rw [hstep1, comp_whiskerRight, comp_whiskerRight]
    have hnat2 : (A ◁ (α_ B C M).inv) ≫ (α_ A (B ⊗ C) M).inv =
        (α_ A B (C ⊗ M)).inv ≫ (α_ (A ⊗ B) C M).inv ≫ ((α_ A B C).hom ▷ M) := by
      rw [Iso.eq_inv_comp]
      rw [← cancel_mono ((α_ A B C).inv ▷ M), Category.assoc (α_ (A ⊗ B) C M).inv,
        ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
      rw [← cancel_epi (α_ (A ⊗ B) C M).hom, Iso.hom_inv_id]
      calc (α_ (A ⊗ B) C M).hom ≫
            ((α_ A B (C ⊗ M)).hom ≫ (A ◁ (α_ B C M).inv) ≫ (α_ A (B ⊗ C) M).inv) ≫
            ((α_ A B C).inv ▷ M)
          = ((α_ (A ⊗ B) C M).hom ≫ (α_ A B (C ⊗ M)).hom) ≫
              (A ◁ (α_ B C M).inv) ≫ (α_ A (B ⊗ C) M).inv ≫ ((α_ A B C).inv ▷ M) := by
                simp only [Category.assoc]
        _ = (((α_ A B C).hom ▷ M) ≫ (α_ A (B ⊗ C) M).hom ≫ (A ◁ (α_ B C M).hom)) ≫
              (A ◁ (α_ B C M).inv) ≫ (α_ A (B ⊗ C) M).inv ≫ ((α_ A B C).inv ▷ M) := by
                rw [← pentagon A B C M]
        _ = 𝟙 _ := by
                simp only [Category.assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id,
                  whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
                  ← comp_whiskerRight, id_whiskerRight]
    have hnat3 : (A ◁ ((tateTwistMulIso S n b c).hom ▷ M)) ≫
        (α_ A (tateTwistEtaleSheaf S n (b + c)) M).inv =
      (α_ A (B ⊗ C) M).inv ≫ ((A ◁ (tateTwistMulIso S n b c).hom) ▷ M) :=
      associator_inv_naturality_middle A (tateTwistMulIso S n b c).hom M
    rw [whiskerLeft_comp, Category.assoc]
    rw [← Category.assoc (A ◁ ((tateTwistMulIso S n b c).hom ▷ M)), hnat3,
      Category.assoc (α_ A (B ⊗ C) M).inv]
    rw [← Category.assoc (A ◁ (α_ B C M).inv), hnat2]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

end TateTwistEtale

/-! ### 4. Bigraded Étale Tate-Twist Cohomology Ring and Ground Witness -/

section BigradedEtaleTate

variable (S : Scheme.{u}) (n : ℕ)

/-- Bigraded étale Tate-twist cohomology `H^p_ét(S, μ_n^{⊗ k}) := Ext^p(𝟙_, μ_{n, S}^{⊗ k})`
as a `ZModULift.{u} n`-module in `Type u` (`\label{def:sct-eyc-ring}`). -/
abbrev EtaleTateCohom (p k : ℕ) : Type u :=
  Ext.{u} (𝟙_ (Sheaf (smallEtaleTopology S) (ModuleCat.{u} (ZModULift.{u} n))))
    (tateTwistEtaleSheaf S n k) p

/-- The unit element `1 ∈ EtaleTateCohom S n 0 0` (`\label{def:sct-eyc-ring}`). -/
@[expose] def etaleTateOne : EtaleTateCohom S n 0 0 :=
  Ext.mk₀ (𝟙 (𝟙_ (Sheaf (smallEtaleTopology S) (ModuleCat.{u} (ZModULift.{u} n)))))

/-- **Étale Tate-Twist Cup Product** (`\label{def:sct-eyc-ring}`): for any scheme `S` and any `n`
invertible in `Γ(S, ⊤)`, the `ZModULift.{u} n`-bilinear Yoneda cup product
`H^p_ét(S, μ_n^{⊗ a}) × H^q_ét(S, μ_n^{⊗ b}) → H^r_ét(S, μ_n^{⊗ c})` for `p + q = r` and
`a + b = c`. -/
@[expose] def etaleTateCup (hn : IsUnit (n : Γ(S, ⊤)))
    {p q r a b c : ℕ} (hdeg : p + q = r) (htw : a + b = c) :
    EtaleTateCohom S n p a →ₗ[ZModULift.{u} n] EtaleTateCohom S n q b →ₗ[ZModULift.{u} n]
      EtaleTateCohom S n r c where
  toFun α :=
    have := preservesFiniteLimits_tensorLeft_of_isStalkwiseFlat (ZModULift.{u} n)
      (isStalkwiseFlat_tateTwistEtaleSheaf S n hn a)
    have := preservesFiniteColimits_tensorLeft_of_isStalkwiseFlat (ZModULift.{u} n)
      (isStalkwiseFlat_tateTwistEtaleSheaf S n hn a)
    (Ext.postcompOfLinear (Ext.mk₀ (tateTwistMulIsoOfEq S n htw).hom)
      (ZModULift.{u} n) _ (add_zero r)).comp
      (yonedaExtCup (ZModULift.{u} n) (tateTwistEtaleSheaf S n a)
        (tateTwistEtaleSheaf S n b) hdeg α)
  map_add' α₁ α₂ := by
    have := preservesFiniteLimits_tensorLeft_of_isStalkwiseFlat (ZModULift.{u} n)
      (isStalkwiseFlat_tateTwistEtaleSheaf S n hn a)
    have := preservesFiniteColimits_tensorLeft_of_isStalkwiseFlat (ZModULift.{u} n)
      (isStalkwiseFlat_tateTwistEtaleSheaf S n hn a)
    ext β
    simp [map_add]
  map_smul' c α := by
    have := preservesFiniteLimits_tensorLeft_of_isStalkwiseFlat (ZModULift.{u} n)
      (isStalkwiseFlat_tateTwistEtaleSheaf S n hn a)
    have := preservesFiniteColimits_tensorLeft_of_isStalkwiseFlat (ZModULift.{u} n)
      (isStalkwiseFlat_tateTwistEtaleSheaf S n hn a)
    ext β
    simp [map_smul]

/-- Explicit formula for `etaleTateCup` (`\label{def:sct-eyc-ring}`). -/
lemma etaleTateCup_apply (hn : IsUnit (n : Γ(S, ⊤)))
    {p q r a b c : ℕ} (hdeg : p + q = r) (htw : a + b = c)
    [PreservesFiniteLimits (tensorLeft (tateTwistEtaleSheaf S n a))]
    [PreservesFiniteColimits (tensorLeft (tateTwistEtaleSheaf S n a))]
    (α : EtaleTateCohom S n p a) (β : EtaleTateCohom S n q b) :
    etaleTateCup S n hn hdeg htw α β =
      (yonedaExtCup (ZModULift.{u} n)
        (tateTwistEtaleSheaf S n a) (tateTwistEtaleSheaf S n b) hdeg α β).comp
        (Ext.mk₀ (tateTwistMulIsoOfEq S n htw).hom) (add_zero r) :=
  rfl

/-- **Left Unit Law** for `etaleTateCup` (`\label{thm:sct-eyc-ring}`). -/
theorem etaleTateCup_one_left (hn : IsUnit (n : Γ(S, ⊤))) {q b : ℕ}
    (β : EtaleTateCohom S n q b) :
    etaleTateCup S n hn (zero_add q) (zero_add b) (etaleTateOne S n) β = β := by
  rw [etaleTateCup_apply, etaleTateOne, tateTwistMulIso_zero_left]
  rw [yonedaExtCup_one_left, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Iso.inv_hom_id, Ext.comp_mk₀_id]

/-- **Right Unit Law** for `etaleTateCup` (`\label{thm:sct-eyc-ring}`). -/
theorem etaleTateCup_one_right (hn : IsUnit (n : Γ(S, ⊤))) {p a : ℕ}
    (α : EtaleTateCohom S n p a) :
    etaleTateCup S n hn (add_zero p) (add_zero a) α (etaleTateOne S n) = α := by
  have := preservesFiniteLimits_tensorLeft_of_isStalkwiseFlat (ZModULift.{u} n)
    (isStalkwiseFlat_tateTwistEtaleSheaf S n hn a)
  have := preservesFiniteColimits_tensorLeft_of_isStalkwiseFlat (ZModULift.{u} n)
    (isStalkwiseFlat_tateTwistEtaleSheaf S n hn a)
  rw [etaleTateCup_apply, etaleTateOne, tateTwistMulIso_zero_right]
  rw [yonedaExtCup_one_right, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Iso.inv_hom_id, Ext.comp_mk₀_id]

/-- **Associativity Law** for `etaleTateCup` (`\label{thm:sct-eyc-ring}`). -/
theorem etaleTateCup_assoc (hn : IsUnit (n : Γ(S, ⊤)))
    {p q r pq qr s a b c ab bc d : ℕ}
    (hpq : p + q = pq) (hqr : q + r = qr) (hpqr : pq + r = s) (hpqr' : p + qr = s)
    (hab : a + b = ab) (hbc : b + c = bc) (habc : ab + c = d) (habc' : a + bc = d)
    (α : EtaleTateCohom S n p a) (β : EtaleTateCohom S n q b) (γ : EtaleTateCohom S n r c) :
    etaleTateCup S n hn hpqr habc (etaleTateCup S n hn hpq hab α β) γ =
      etaleTateCup S n hn hpqr' habc' α (etaleTateCup S n hn hqr hbc β γ) := by
  subst hab; subst hbc; subst habc'
  have := preservesFiniteLimits_tensorLeft_of_isStalkwiseFlat (ZModULift.{u} n)
    (isStalkwiseFlat_tateTwistEtaleSheaf S n hn a)
  have := preservesFiniteColimits_tensorLeft_of_isStalkwiseFlat (ZModULift.{u} n)
    (isStalkwiseFlat_tateTwistEtaleSheaf S n hn a)
  have := preservesFiniteLimits_tensorLeft_of_isStalkwiseFlat (ZModULift.{u} n)
    (isStalkwiseFlat_tateTwistEtaleSheaf S n hn b)
  have := preservesFiniteColimits_tensorLeft_of_isStalkwiseFlat (ZModULift.{u} n)
    (isStalkwiseFlat_tateTwistEtaleSheaf S n hn b)
  have := preservesFiniteLimits_tensorLeft_of_isStalkwiseFlat (ZModULift.{u} n)
    (isStalkwiseFlat_tateTwistEtaleSheaf S n hn (a + b))
  have := preservesFiniteColimits_tensorLeft_of_isStalkwiseFlat (ZModULift.{u} n)
    (isStalkwiseFlat_tateTwistEtaleSheaf S n hn (a + b))
  have := preservesFiniteLimits_tensorLeft_of_isStalkwiseFlat (ZModULift.{u} n)
    (isStalkwiseFlat_tensor (ZModULift.{u} n)
      (isStalkwiseFlat_tateTwistEtaleSheaf S n hn a)
      (isStalkwiseFlat_tateTwistEtaleSheaf S n hn b))
  have := preservesFiniteColimits_tensorLeft_of_isStalkwiseFlat (ZModULift.{u} n)
    (isStalkwiseFlat_tensor (ZModULift.{u} n)
      (isStalkwiseFlat_tateTwistEtaleSheaf S n hn a)
      (isStalkwiseFlat_tateTwistEtaleSheaf S n hn b))
  rw [etaleTateCup_apply, etaleTateCup_apply, etaleTateCup_apply, etaleTateCup_apply]
  have hL :
      yonedaExtCup (ZModULift.{u} n) (tateTwistEtaleSheaf S n (a + b))
          (tateTwistEtaleSheaf S n c) hpqr
        ((yonedaExtCup (ZModULift.{u} n) (tateTwistEtaleSheaf S n a)
            (tateTwistEtaleSheaf S n b) hpq α β).comp
          (Ext.mk₀ (tateTwistMulIsoOfEq S n rfl).hom) (add_zero pq)) γ =
      (yonedaExtCup (ZModULift.{u} n)
          (tateTwistEtaleSheaf S n a ⊗ tateTwistEtaleSheaf S n b)
          (tateTwistEtaleSheaf S n c) hpqr
          (yonedaExtCup (ZModULift.{u} n) (tateTwistEtaleSheaf S n a)
            (tateTwistEtaleSheaf S n b) hpq α β) γ).comp
        (Ext.mk₀ ((tateTwistMulIso S n a b).hom ▷ tateTwistEtaleSheaf S n c)) (add_zero s) := by
    have hnat := yonedaExtCup_naturality (ZModULift.{u} n) (tateTwistMulIso S n a b).hom
      (𝟙 (tateTwistEtaleSheaf S n c)) hpqr
      (yonedaExtCup (ZModULift.{u} n) (tateTwistEtaleSheaf S n a)
        (tateTwistEtaleSheaf S n b) hpq α β) γ
    rw [tensorHom_id, Ext.comp_mk₀_id] at hnat
    simpa only [tateTwistMulIsoOfEq, eqToIso_refl, Iso.trans_refl] using hnat.symm
  have hR :
      yonedaExtCup (ZModULift.{u} n) (tateTwistEtaleSheaf S n a)
          (tateTwistEtaleSheaf S n (b + c)) hpqr' α
        ((yonedaExtCup (ZModULift.{u} n) (tateTwistEtaleSheaf S n b)
            (tateTwistEtaleSheaf S n c) hqr β γ).comp
          (Ext.mk₀ (tateTwistMulIsoOfEq S n rfl).hom) (add_zero qr)) =
      (yonedaExtCup (ZModULift.{u} n) (tateTwistEtaleSheaf S n a)
          (tateTwistEtaleSheaf S n b ⊗ tateTwistEtaleSheaf S n c) hpqr' α
          (yonedaExtCup (ZModULift.{u} n) (tateTwistEtaleSheaf S n b)
            (tateTwistEtaleSheaf S n c) hqr β γ)).comp
        (Ext.mk₀ (tateTwistEtaleSheaf S n a ◁ (tateTwistMulIso S n b c).hom)) (add_zero s) := by
    have hnat := yonedaExtCup_naturality (ZModULift.{u} n) (𝟙 (tateTwistEtaleSheaf S n a))
      (tateTwistMulIso S n b c).hom hpqr' α
      (yonedaExtCup (ZModULift.{u} n) (tateTwistEtaleSheaf S n b)
        (tateTwistEtaleSheaf S n c) hqr β γ)
    rw [id_tensorHom, Ext.comp_mk₀_id] at hnat
    simpa only [tateTwistMulIsoOfEq, eqToIso_refl, Iso.trans_refl] using hnat.symm
  rw [hL, hR, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  have hLiso : (tateTwistMulIso S n a b).hom ▷ tateTwistEtaleSheaf S n c ≫
      (tateTwistMulIsoOfEq S n habc).hom =
      (α_ (tateTwistEtaleSheaf S n a) (tateTwistEtaleSheaf S n b)
        (tateTwistEtaleSheaf S n c)).hom ≫
      (tateTwistEtaleSheaf S n a ◁ (tateTwistMulIso S n b c).hom) ≫
      (tateTwistMulIso S n a (b + c)).hom :=
    tateTwistMulIso_assoc S n a b c
  rw [hLiso, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ (α_ _ _ _).hom)]
  rw [yonedaExtCup_assoc (ZModULift.{u} n) _ _ _ hpq hqr hpqr hpqr' α β γ]
  simp only [tateTwistMulIsoOfEq, eqToIso_refl, Iso.trans_refl]

/-- Ground witness at `R = ℤ[1/5]`, `S = ℙ^{27}_{ℤ[1/5]}`, `n = 25`: certifies invertibility of
`25` on `ℙ^{27}_{ℤ[1/5]}`, stalkwise flatness of every Tate-twist étale sheaf `μ_{25}^{⊗ k}`, and
the unital associative Yoneda `Ext` cup product on `EtaleTateCohom (projSpaceScheme R 28) 25`
(`\label{thm:sct-eyc-ground}`). -/
theorem ground_etaleYonedaCup :
    let R := Localization.Away (5 : ℤ)
    let S := projSpaceScheme R 28
    ∃ (hn : IsUnit ((25 : ℕ) : Γ(S, ⊤))),
      (∀ k : ℕ, IsStalkwiseFlat (ZModULift.{0} 25) (tateTwistEtaleSheaf S 25 k)) ∧
      (∀ {q b : ℕ} (β : EtaleTateCohom S 25 q b),
        etaleTateCup S 25 hn (zero_add q) (zero_add b) (etaleTateOne S 25) β = β) ∧
      (∀ {p a : ℕ} (α : EtaleTateCohom S 25 p a),
        etaleTateCup S 25 hn (add_zero p) (add_zero a) α (etaleTateOne S 25) = α) := by
  let R := Localization.Away (5 : ℤ)
  let S := projSpaceScheme R 28
  have h5R : IsUnit ((5 : ℕ) : R) := by
    have hu := IsLocalization.Away.algebraMap_isUnit (S := R) (5 : ℤ)
    simpa only [map_ofNat, Nat.cast_ofNat] using hu
  have h25R : IsUnit ((25 : ℕ) : R) := by
    have hsq : ((25 : ℕ) : R) = ((5 : ℕ) : R) * ((5 : ℕ) : R) := by norm_num
    rw [hsq]
    exact h5R.mul h5R
  have hn : IsUnit ((25 : ℕ) : Γ(S, ⊤)) := by
    have hSpec : IsUnit ((25 : ℕ) : Γ(Spec (.of R), ⊤)) := by
      simpa only [map_natCast] using h25R.map (Scheme.ΓSpecIso (.of R)).inv.hom
    simpa only [map_natCast] using hSpec.map (projSpaceToSpec R 28).appTop.hom
  exact ⟨hn, isStalkwiseFlat_tateTwistEtaleSheaf S 25 hn,
    fun β ↦ etaleTateCup_one_left S 25 hn β,
    fun α ↦ etaleTateCup_one_right S 25 hn α⟩

end BigradedEtaleTate

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup
