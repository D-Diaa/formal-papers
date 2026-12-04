/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.RegularCategory.ConcreteCategory.FinitelyWellComplete
public import PaperLib.Topology.Bornology.Equibounded
public import PaperLib.Topology.Bornology.Equiv
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.Topology.Category.Born
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# The Category of Bornological Spaces

This module develops the categorical theory of bornological spaces unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing Mathlib's bundled category
`_root_.Born` (`Mathlib.Topology.Category.Born`) and forgetful functor `forget _root_.Born`:

1. **Exponential bornological equivalences (`PaperLib.LocallyBoundedMap`)**: currying, evaluation at
   a unique point (`Unique`, `PUnit`, `ULift PUnit`), and binary product codomain splitting as
   canonical `BornologyEquiv`s on `LocallyBoundedMap`.
2. **Symmetric cartesian closedness and well-pointedness (`PaperLib.Born`)**: binary products
   `Born.of (X × Y)`, terminal unit `Born.of (ULift.{u} PUnit)`, internal hom functor
   `PaperLib.Born.ihomFunctor` with equibounded function-space bornology, tensor-hom adjunction
   `PaperLib.Born.tensorProductAdjunction`, `MonoidalClosed _root_.Born.{u}`, and the
   global-elements natural isomorphism
   `coyoneda.obj (op (𝟙_ _root_.Born.{u})) ≅ forget _root_.Born.{u}`.
3. **Topological concrete structure, completeness, and finite well-completeness**: every fiber of
   `forget _root_.Born.{u}` is `u`-small (`PaperLib.Born.fiberToSet_injective`), every structured
   source admits an initial lift `⨅ i, Bornology.induced (f i)`
   (`PaperLib.Born.isInitialLift_iInf_induced`, `TopologicalOver (forget _root_.Born.{u})`), every
   structured sink admits a final lift `⨆ i, Bornology.coinduced (g i)`
   (`PaperLib.Born.isFinalSinkLift_iSup_coinduced`), `_root_.Born.{u}` is small-complete,
   small-cocomplete, and finitely well-complete, and `forget _root_.Born.{u}` preserves all small
   limits and colimits.
4. **Morphism classes and strong subobjects**: characterizations of monomorphisms (injective),
   epimorphisms (surjective), initial morphisms (`Bornology.IsInducing`), strong monomorphisms
   (bornological embeddings, equivalently injective cobounded maps), isomorphisms (`BornologyEquiv`,
   equivalently bijective cobounded maps), and the order isomorphism `StrongSubobject X ≃o Set X`
   (`PaperLib.Born.strongSubobjectOrderIso`).
5. **Compact-bornology functors from `TopCat` and non-balancedness**: concrete functors
   `PaperLib.Born.fromTopCatInCompact` and `PaperLib.Born.fromTopCatR1RelativelyCompact` (with
   natural isomorphism on `PaperLib.TopCat.r1ObjProp.FullSubcategory`), together with the
   discrete-to-Euclidean bimorphism `PaperLib.Born.botToEuclideanRealHom` proving
   `¬ Balanced _root_.Born.{u}` (`PaperLib.Born.not_balanced`).

## Main definitions

* `PaperLib.LocallyBoundedMap.curryEquiv`, `PaperLib.LocallyBoundedMap.uniqueDomEquiv`,
  `PaperLib.LocallyBoundedMap.punitDomEquiv`, `PaperLib.LocallyBoundedMap.uliftPUnitDomEquiv`,
  `PaperLib.LocallyBoundedMap.prodCodEquiv`: exponential `BornologyEquiv`s on `LocallyBoundedMap`.
* `PaperLib.Born.instMonoidalCategory`, `PaperLib.Born.tensorObj_carrier`,
  `PaperLib.Born.tensorUnit_carrier`, `PaperLib.Born.tensorHom_apply`,
  `PaperLib.Born.whiskerLeft_apply`, `PaperLib.Born.whiskerRight_apply`,
  `PaperLib.Born.instCartesianMonoidalCategory`, `PaperLib.Born.fst_apply`,
  `PaperLib.Born.snd_apply`, `PaperLib.Born.lift_apply`, `PaperLib.Born.instBraidedCategory`,
  `PaperLib.Born.instSymmetricCategory`, `PaperLib.Born.ihomFunctor`, `PaperLib.Born.ihomUnit`,
  `PaperLib.Born.ihomCounit`, `PaperLib.Born.tensorProductAdjunction`,
  `PaperLib.Born.instMonoidalClosed`: symmetric cartesian closed structure on `_root_.Born.{u}`
  with scoped `simp` unfolding API.
* `PaperLib.Born.globalElementEquiv`, `PaperLib.Born.coyonedaTensorUnitIsoForget`: global-elements
  bijection and natural isomorphism representing `forget _root_.Born.{u}`.
* `PaperLib.Born.fiberToSet`, `PaperLib.Born.instTopologicalOverForget`,
  `PaperLib.Born.instFinitelyWellComplete`: fiber embedding, topological concrete structure, and
  finite well-completeness.
* `PaperLib.Born.isoOfBornologyEquiv`, `PaperLib.Born.strongSubobjectOrderIso`: identification of
  categorical isomorphisms with `≃ᵇ` and strong subobjects with subsets.
* `PaperLib.TopCat.r1ObjProp`, `PaperLib.Born.fromTopCatInCompact`,
  `PaperLib.Born.relativelyCompactToInCompactHom`, `PaperLib.Born.fromTopCatR1RelativelyCompact`,
  `PaperLib.Born.fromTopCatR1RelativelyCompactIsoInCompact`: compact and relatively compact
  bornology functors from `TopCat` and its $R_1$ full subcategory.
* `PaperLib.Born.botToEuclideanRealHom`: discrete-to-Euclidean identity bimorphism on `ℝ`.

## Main results

* `PaperLib.Born.instFaithfulCoyonedaTensorUnit`: well-pointedness of `_root_.Born.{u}`.
* `PaperLib.Born.isInitialLift_iInf_induced`, `PaperLib.Born.isFinalSinkLift_iSup_coinduced`,
  `PaperLib.Born.instHasLimitsOfSizeUniv`, `PaperLib.Born.instHasColimits`: initial/final lifts,
  completeness, cocompleteness, and limit/colimit preservation by `forget _root_.Born.{u}`.
* `PaperLib.Born.mono_iff_injective`, `PaperLib.Born.epi_iff_surjective`,
  `PaperLib.Born.isInitialMorphism_forget_iff_isInducing`,
  `PaperLib.Born.isInitialInjection_forget_iff_isEmbedding`,
  `PaperLib.Born.strongMono_iff_isEmbedding`,
  `PaperLib.Born.strongMono_iff_injective_and_isCoboundedMap`,
  `PaperLib.Born.isIso_iff_exists_bornologyEquiv`,
  `PaperLib.Born.isIso_iff_bijective_and_isCoboundedMap`: morphism-class characterizations.
* `PaperLib.Born.mono_botToEuclideanRealHom`, `PaperLib.Born.epi_botToEuclideanRealHom`,
  `PaperLib.Born.not_strongMono_botToEuclideanRealHom`,
  `PaperLib.Born.not_isIso_botToEuclideanRealHom`, `PaperLib.Born.not_balanced`: separation of
  bimorphisms from strong monomorphisms/isomorphisms and failure of balancedness in every universe.

## Notation

* `open scoped BornologyEquiv` enables `α ≃ᵇ β` for `BornologyEquiv α β`.
* `open scoped PaperLib.Born` enables the scoped monoidal, cartesian closed, `coyoneda.Faithful`,
  `Small` fiber, limit/colimit, and `simp` API instances on `_root_.Born`.

## Implementation notes

* Every declaration in this module lives inside `namespace PaperLib` (`PaperLib.LocallyBoundedMap`,
  `PaperLib.Born`, `PaperLib.TopCat`).
* Instances whose head class and target type both originate in Mathlib (the monoidal, cartesian,
  braided, symmetric, closed, `coyoneda.Faithful`, `TopologicalOver`, `FinitelyWellComplete`,
  `Small` fiber/`StrongSubobject`, and limit/colimit instances on `_root_.Born`) and `simp`/`grind`
  lemmas on upstream symbols are scoped under `scoped[PaperLib.Born]` to prevent orphan global
  typeclass or `simp` pollution.

## References

* [N. Bourbaki, *Topological vector spaces. Chapters 1–5*][bourbaki1987] (1987), Springer-Verlag,
  Berlin, Chapters III–IV, doi:10.1007/978-3-642-61715-7, ISBN 3-540-13627-4, MR910295.
* S. Mac Lane, *Categories for the Working Mathematician* (1998), 2nd ed.,
  Graduate Texts in Mathematics 5, Springer-Verlag, New York, Chapters IV and VII,
  doi:10.1007/978-1-4757-4721-8, ISBN 978-0-387-98403-2, MR1712872.
* [E. Riehl, *Category theory in context*][riehl2017] (2017), Dover Publications,
  Chapters 1, 3, and 4, ISBN 048680903X.
* [R. Engelking, *General topology*][engelking1989] (1989), 2nd ed., Sigma Series in Pure
  Mathematics 6, Heldermann Verlag, Berlin, Chapters 1 and 3, ISBN 3-88538-006-4, MR1039321.
* H. Hogbe-Nlend, *Bornologies and Functional Analysis* (1977), North-Holland Mathematics Studies
  26, North-Holland Publishing Co., Amsterdam.
* J. Adámek, H. Herrlich, and G. E. Strecker, *Abstract and Concrete Categories: The Joy of Cats*
  (1990), John Wiley & Sons, New York.

## Tags

bornology, bornological space, cartesian closed category, topological category, strong subobject,
compact bornology, balanced category
-/

public section

open scoped BornologyEquiv

namespace PaperLib

/-! ### Exponential bornological equivalences -/

namespace LocallyBoundedMap

section ExponentialEquivs

variable {α β γ : Type*} [Bornology α] [Bornology β] [Bornology γ]

/-- Canonical exponential bornological equivalence
`LocallyBoundedMap (α × γ) β ≃ᵇ LocallyBoundedMap γ (LocallyBoundedMap α β)` built from
`LocallyBoundedMap.curry` and `LocallyBoundedMap.uncurry`. -/
@[expose]
def curryEquiv :
    _root_.LocallyBoundedMap (α × γ) β ≃ᵇ _root_.LocallyBoundedMap γ (_root_.LocallyBoundedMap α β)
    where
  toFun := _root_.LocallyBoundedMap.curry
  invFun := _root_.LocallyBoundedMap.uncurry
  left_inv := _root_.LocallyBoundedMap.uncurry_apply_curry_apply
  right_inv := _root_.LocallyBoundedMap.curry_apply_uncurry_apply
  comap_cobounded_toFun_le' := comap_cobounded_le _root_.LocallyBoundedMap.curry
  comap_cobounded_invFun_le' := comap_cobounded_le _root_.LocallyBoundedMap.uncurry

/-- Definitional unfolding of `PaperLib.LocallyBoundedMap.curryEquiv`. -/
theorem curryEquiv_def :
    (curryEquiv :
      _root_.LocallyBoundedMap (α × γ) β ≃ᵇ
        _root_.LocallyBoundedMap γ (_root_.LocallyBoundedMap α β)) =
      ⟨⟨_root_.LocallyBoundedMap.curry, _root_.LocallyBoundedMap.uncurry,
          _root_.LocallyBoundedMap.uncurry_apply_curry_apply,
          _root_.LocallyBoundedMap.curry_apply_uncurry_apply⟩,
        comap_cobounded_le _root_.LocallyBoundedMap.curry,
        comap_cobounded_le _root_.LocallyBoundedMap.uncurry⟩ := rfl

/-- Applying `PaperLib.LocallyBoundedMap.curryEquiv` yields `LocallyBoundedMap.curryObj`. -/
@[simp, grind =]
theorem curryEquiv_apply (h : _root_.LocallyBoundedMap (α × γ) β) :
    curryEquiv h = _root_.LocallyBoundedMap.curryObj h := rfl

/-- Applying `(PaperLib.LocallyBoundedMap.curryEquiv).symm` yields
`LocallyBoundedMap.uncurryObj`. -/
@[simp, grind =]
theorem curryEquiv_symm_apply
    (k : _root_.LocallyBoundedMap γ (_root_.LocallyBoundedMap α β)) :
    curryEquiv.symm k = _root_.LocallyBoundedMap.uncurryObj k := rfl

/-- Canonical bornological equivalence `LocallyBoundedMap α β ≃ᵇ β` over a `Unique` domain `α`,
built from `LocallyBoundedMap.evalAt default` and `LocallyBoundedMap.constMap α β`. -/
@[expose]
def uniqueDomEquiv [Unique α] : _root_.LocallyBoundedMap α β ≃ᵇ β where
  toFun := _root_.LocallyBoundedMap.evalAt default
  invFun := _root_.LocallyBoundedMap.constMap α β
  left_inv f := _root_.LocallyBoundedMap.ext fun a ↦ congrArg f (Unique.eq_default a).symm
  right_inv _ := rfl
  comap_cobounded_toFun_le' := comap_cobounded_le (_root_.LocallyBoundedMap.evalAt (default : α))
  comap_cobounded_invFun_le' := comap_cobounded_le (_root_.LocallyBoundedMap.constMap α β)

/-- Definitional unfolding of `PaperLib.LocallyBoundedMap.uniqueDomEquiv`. -/
theorem uniqueDomEquiv_def [Unique α] :
    (uniqueDomEquiv : _root_.LocallyBoundedMap α β ≃ᵇ β) =
      ⟨⟨_root_.LocallyBoundedMap.evalAt default, _root_.LocallyBoundedMap.constMap α β,
          fun f ↦ _root_.LocallyBoundedMap.ext fun a ↦ congrArg f (Unique.eq_default a).symm,
          fun _ ↦ rfl⟩,
        comap_cobounded_le (_root_.LocallyBoundedMap.evalAt (default : α)),
        comap_cobounded_le (_root_.LocallyBoundedMap.constMap α β)⟩ := rfl

/-- Applying `PaperLib.LocallyBoundedMap.uniqueDomEquiv` evaluates at `default`. -/
@[simp, grind =]
theorem uniqueDomEquiv_apply [Unique α] (f : _root_.LocallyBoundedMap α β) :
    uniqueDomEquiv f = f default := rfl

/-- Applying `(PaperLib.LocallyBoundedMap.uniqueDomEquiv).symm` returns the constant map
`LocallyBoundedMap.const α b`. -/
@[simp, grind =]
theorem uniqueDomEquiv_symm_apply [Unique α] (b : β) :
    (uniqueDomEquiv : _root_.LocallyBoundedMap α β ≃ᵇ β).symm b =
      _root_.LocallyBoundedMap.const α b := rfl

/-- Canonical bornological equivalence `LocallyBoundedMap PUnit β ≃ᵇ β`. -/
@[expose]
def punitDomEquiv : _root_.LocallyBoundedMap PUnit β ≃ᵇ β := uniqueDomEquiv

/-- Definitional unfolding of `PaperLib.LocallyBoundedMap.punitDomEquiv`. -/
theorem punitDomEquiv_def :
    (punitDomEquiv : _root_.LocallyBoundedMap PUnit β ≃ᵇ β) = uniqueDomEquiv := rfl

/-- Applying `PaperLib.LocallyBoundedMap.punitDomEquiv` evaluates at `PUnit.unit`. -/
@[simp, grind =]
theorem punitDomEquiv_apply (f : _root_.LocallyBoundedMap PUnit β) :
    punitDomEquiv f = f PUnit.unit := rfl

/-- Applying `(PaperLib.LocallyBoundedMap.punitDomEquiv).symm` returns the constant map
`LocallyBoundedMap.const PUnit b`. -/
@[simp, grind =]
theorem punitDomEquiv_symm_apply (b : β) :
    (punitDomEquiv : _root_.LocallyBoundedMap PUnit β ≃ᵇ β).symm b =
      _root_.LocallyBoundedMap.const PUnit b := rfl

/-- Canonical bornological equivalence `LocallyBoundedMap (ULift PUnit) β ≃ᵇ β`. -/
@[expose]
def uliftPUnitDomEquiv : _root_.LocallyBoundedMap (ULift PUnit) β ≃ᵇ β := uniqueDomEquiv

/-- Definitional unfolding of `PaperLib.LocallyBoundedMap.uliftPUnitDomEquiv`. -/
theorem uliftPUnitDomEquiv_def :
    (uliftPUnitDomEquiv : _root_.LocallyBoundedMap (ULift PUnit) β ≃ᵇ β) = uniqueDomEquiv := rfl

/-- Applying `PaperLib.LocallyBoundedMap.uliftPUnitDomEquiv` evaluates at `ULift.up PUnit.unit`. -/
@[simp, grind =]
theorem uliftPUnitDomEquiv_apply (f : _root_.LocallyBoundedMap (ULift PUnit) β) :
    uliftPUnitDomEquiv f = f (ULift.up PUnit.unit) := rfl

/-- Applying `(PaperLib.LocallyBoundedMap.uliftPUnitDomEquiv).symm` returns the constant map
`LocallyBoundedMap.const (ULift PUnit) b`. -/
@[simp, grind =]
theorem uliftPUnitDomEquiv_symm_apply (b : β) :
    (uliftPUnitDomEquiv : _root_.LocallyBoundedMap (ULift PUnit) β ≃ᵇ β).symm b =
      _root_.LocallyBoundedMap.const (ULift PUnit) b := rfl

/-- Canonical bornological equivalence
`LocallyBoundedMap α (β × γ) ≃ᵇ LocallyBoundedMap α β × LocallyBoundedMap α γ` built from
`LocallyBoundedMap.prodSplit` and `LocallyBoundedMap.prodUnsplit`. -/
@[expose]
def prodCodEquiv :
    _root_.LocallyBoundedMap α (β × γ) ≃ᵇ
      _root_.LocallyBoundedMap α β × _root_.LocallyBoundedMap α γ where
  toFun := _root_.LocallyBoundedMap.prodSplit
  invFun := _root_.LocallyBoundedMap.prodUnsplit
  left_inv h := by ext x <;> rfl
  right_inv := fun ⟨_, _⟩ ↦ by ext x <;> rfl
  comap_cobounded_toFun_le' := comap_cobounded_le _root_.LocallyBoundedMap.prodSplit
  comap_cobounded_invFun_le' := comap_cobounded_le _root_.LocallyBoundedMap.prodUnsplit

/-- Definitional unfolding of `PaperLib.LocallyBoundedMap.prodCodEquiv`. -/
theorem prodCodEquiv_def :
    (prodCodEquiv :
      _root_.LocallyBoundedMap α (β × γ) ≃ᵇ
        _root_.LocallyBoundedMap α β × _root_.LocallyBoundedMap α γ) =
      ⟨⟨_root_.LocallyBoundedMap.prodSplit, _root_.LocallyBoundedMap.prodUnsplit,
          fun h ↦ by ext x <;> rfl, fun ⟨_, _⟩ ↦ by ext x <;> rfl⟩,
        comap_cobounded_le _root_.LocallyBoundedMap.prodSplit,
        comap_cobounded_le _root_.LocallyBoundedMap.prodUnsplit⟩ := rfl

/-- Applying `PaperLib.LocallyBoundedMap.prodCodEquiv` splits a map into its two coordinate
projections. -/
@[simp, grind =]
theorem prodCodEquiv_apply (h : _root_.LocallyBoundedMap α (β × γ)) :
    prodCodEquiv h = (_root_.LocallyBoundedMap.fst.comp h, _root_.LocallyBoundedMap.snd.comp h) :=
  rfl

/-- Applying `(PaperLib.LocallyBoundedMap.prodCodEquiv).symm` pairs two locally bounded maps via
`LocallyBoundedMap.prodMk`. -/
@[simp, grind =]
theorem prodCodEquiv_symm_apply
    (fg : _root_.LocallyBoundedMap α β × _root_.LocallyBoundedMap α γ) :
    prodCodEquiv.symm fg = fg.1.prodMk fg.2 := rfl

end ExponentialEquivs

end LocallyBoundedMap

/-! ### Symmetric cartesian closedness and well-pointedness of `_root_.Born` -/

section BornCartesianClosed

open _root_.CategoryTheory MonoidalCategory Limits Opposite

namespace Born

universe u

/-- Monoidal structure on `_root_.Born` given by binary products `X × Y` and terminal unit
`ULift.{u} PUnit`. -/
@[expose, instance_reducible]
def instMonoidalCategory : MonoidalCategory _root_.Born.{u} where
  tensorObj X Y := _root_.Born.of (X × Y)
  whiskerLeft X {_ _} f := (_root_.LocallyBoundedMap.id X).prodMap f
  whiskerRight {_ _} f Y := f.prodMap (_root_.LocallyBoundedMap.id Y)
  tensorHom f g := f.prodMap g
  tensorUnit := _root_.Born.of (ULift.{u} PUnit)
  associator _ _ _ :=
    { hom := BornologyEquiv.prodAssoc.toLocallyBoundedMap
      inv := BornologyEquiv.prodAssoc.symm.toLocallyBoundedMap }
  leftUnitor X :=
    { hom := _root_.LocallyBoundedMap.snd
      inv :=
        (_root_.LocallyBoundedMap.const X (ULift.up PUnit.unit)).prodMk
          (_root_.LocallyBoundedMap.id X) }
  rightUnitor X :=
    { hom := _root_.LocallyBoundedMap.fst
      inv :=
        (_root_.LocallyBoundedMap.id X).prodMk
          (_root_.LocallyBoundedMap.const X (ULift.up PUnit.unit)) }

scoped[PaperLib.Born] attribute [instance] PaperLib.Born.instMonoidalCategory

section MonoidalAPI

open scoped PaperLib.Born

/-- The carrier of `X ⊗ Y` in `_root_.Born` is `X × Y`. -/
lemma tensorObj_carrier (X Y : _root_.Born.{u}) :
    (X ⊗ Y : _root_.Born.{u}).carrier = (X × Y) := rfl

scoped[PaperLib.Born] attribute [simp, grind =] PaperLib.Born.tensorObj_carrier

/-- The carrier of the monoidal unit `𝟙_ _root_.Born.{u}` is `ULift.{u} PUnit`. -/
lemma tensorUnit_carrier : (𝟙_ _root_.Born.{u} : _root_.Born.{u}).carrier = ULift.{u} PUnit := rfl

scoped[PaperLib.Born] attribute [grind =] PaperLib.Born.tensorUnit_carrier

/-- Pointwise evaluation of `f ⊗ₘ g` in `_root_.Born`. -/
lemma tensorHom_apply {X₁ X₂ Y₁ Y₂ : _root_.Born.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (p : X₁ × X₂) : dsimp% (f ⊗ₘ g) p = (f p.1, g p.2) := rfl

scoped[PaperLib.Born] attribute [simp, grind =] PaperLib.Born.tensorHom_apply

/-- Pointwise evaluation of `X ◁ f` in `_root_.Born`. -/
lemma whiskerLeft_apply (X : _root_.Born.{u}) {Y₁ Y₂ : _root_.Born.{u}} (f : Y₁ ⟶ Y₂)
    (p : X × Y₁) : dsimp% (X ◁ f) p = (p.1, f p.2) := rfl

scoped[PaperLib.Born] attribute [simp, grind =] PaperLib.Born.whiskerLeft_apply

/-- Pointwise evaluation of `f ▷ Y` in `_root_.Born`. -/
lemma whiskerRight_apply {X₁ X₂ : _root_.Born.{u}} (f : X₁ ⟶ X₂) (Y : _root_.Born.{u})
    (p : X₁ × Y) : dsimp% (f ▷ Y) p = (f p.1, p.2) := rfl

scoped[PaperLib.Born] attribute [simp, grind =] PaperLib.Born.whiskerRight_apply

/-- Cartesian monoidal structure on `_root_.Born` witnessing that `ULift.{u} PUnit` is terminal
and `X × Y` is the categorical binary product. -/
@[expose, instance_reducible]
def instCartesianMonoidalCategory : CartesianMonoidalCategory _root_.Born.{u} where
  isTerminalTensorUnit :=
    IsTerminal.ofUniqueHom
      (fun X ↦ _root_.LocallyBoundedMap.const X (ULift.up PUnit.unit))
      (fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  fst _ _ := _root_.LocallyBoundedMap.fst
  snd _ _ := _root_.LocallyBoundedMap.snd
  tensorProductIsBinaryProduct _ _ :=
    BinaryFan.IsLimit.mk _
      (fun {_} f g ↦ _root_.LocallyBoundedMap.prodMk f g)
      (fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
      (fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
      (fun {_} _ _ _ hf hg ↦ ConcreteCategory.hom_ext _ _ fun t ↦
        Prod.ext (ConcreteCategory.congr_hom hf t) (ConcreteCategory.congr_hom hg t))

scoped[PaperLib.Born] attribute [instance] PaperLib.Born.instCartesianMonoidalCategory

/-- Pointwise evaluation of the first cartesian projection `fst X Y` in `_root_.Born`. -/
lemma fst_apply (X Y : _root_.Born.{u}) (p : X × Y) :
    dsimp% (CartesianMonoidalCategory.fst X Y) p = p.1 := rfl

scoped[PaperLib.Born] attribute [simp, grind =] PaperLib.Born.fst_apply

/-- Pointwise evaluation of the second cartesian projection `snd X Y` in `_root_.Born`. -/
lemma snd_apply (X Y : _root_.Born.{u}) (p : X × Y) :
    dsimp% (CartesianMonoidalCategory.snd X Y) p = p.2 := rfl

scoped[PaperLib.Born] attribute [simp, grind =] PaperLib.Born.snd_apply

/-- Pointwise evaluation of the cartesian pairing `lift f g` in `_root_.Born`. -/
lemma lift_apply {Z X Y : _root_.Born.{u}} (f : Z ⟶ X) (g : Z ⟶ Y) (z : Z) :
    (CartesianMonoidalCategory.lift f g) z = (f z, g z) :=
  Prod.ext (ConcreteCategory.congr_hom (CartesianMonoidalCategory.lift_fst f g) z)
    (ConcreteCategory.congr_hom (CartesianMonoidalCategory.lift_snd f g) z)

scoped[PaperLib.Born] attribute [simp, grind =] PaperLib.Born.lift_apply

/-- Braided monoidal structure on `_root_.Born` induced by its cartesian structure. -/
@[expose, instance_reducible]
def instBraidedCategory : BraidedCategory _root_.Born.{u} := .ofCartesianMonoidalCategory

scoped[PaperLib.Born] attribute [instance] PaperLib.Born.instBraidedCategory

/-- Symmetric monoidal structure on `_root_.Born` induced by its cartesian structure. -/
@[expose, instance_reducible]
def instSymmetricCategory : SymmetricCategory _root_.Born.{u} :=
  CartesianMonoidalCategory.toSymmetricCategory

scoped[PaperLib.Born] attribute [instance] PaperLib.Born.instSymmetricCategory

/-- Internal hom functor on `_root_.Born` sending `Y` to `LocallyBoundedMap X Y` equipped with its
equibounded function-space bornology. -/
@[expose]
def ihomFunctor (X : _root_.Born.{u}) : _root_.Born.{u} ⥤ _root_.Born.{u} where
  obj Y := _root_.Born.of (_root_.LocallyBoundedMap X Y)
  map g := _root_.LocallyBoundedMap.postcomp X g
  map_id Y := _root_.LocallyBoundedMap.postcomp_id X Y
  map_comp f g := _root_.LocallyBoundedMap.postcomp_comp g f

/-- Unfolding equation for `PaperLib.Born.ihomFunctor`. -/
lemma ihomFunctor_def (X : _root_.Born.{u}) :
    ihomFunctor X =
      { obj := fun Y ↦ _root_.Born.of (_root_.LocallyBoundedMap X Y)
        map := fun g ↦ _root_.LocallyBoundedMap.postcomp X g
        map_id := fun Y ↦ _root_.LocallyBoundedMap.postcomp_id X Y
        map_comp := fun f g ↦ _root_.LocallyBoundedMap.postcomp_comp g f } := rfl

/-- Object evaluation equation for `PaperLib.Born.ihomFunctor`. -/
lemma ihomFunctor_obj_def (X Y : _root_.Born.{u}) :
    (ihomFunctor X).obj Y = _root_.Born.of (_root_.LocallyBoundedMap X Y) := rfl

/-- The carrier of `(ihomFunctor X).obj Y` is `LocallyBoundedMap X Y`. -/
@[simp, grind =]
lemma ihomFunctor_obj_carrier (X Y : _root_.Born.{u}) :
    ((ihomFunctor X).obj Y).carrier = _root_.LocallyBoundedMap X Y := rfl

/-- Morphism evaluation equation for `PaperLib.Born.ihomFunctor`. -/
lemma ihomFunctor_map_def (X : _root_.Born.{u}) {Y₁ Y₂ : _root_.Born.{u}} (g : Y₁ ⟶ Y₂) :
    (ihomFunctor X).map g = _root_.LocallyBoundedMap.postcomp X g := rfl

/-- Elements of `(ihomFunctor X).obj Y` coerce to functions `X → Y`. -/
instance instFunLikeIhomFunctorObj (X Y : _root_.Born.{u}) : FunLike ((ihomFunctor X).obj Y) X Y :=
  inferInstanceAs (FunLike (_root_.LocallyBoundedMap X Y) X Y)

/-- Pointwise evaluation of `(ihomFunctor X).map g` is post-composition with `g`. -/
@[simp, grind =]
lemma ihomFunctor_map_apply_apply (X : _root_.Born.{u}) {Y₁ Y₂ : _root_.Born.{u}}
    (g : Y₁ ⟶ Y₂) (f : (ihomFunctor X).obj Y₁) (x : X) :
    dsimp% (((ihomFunctor X).map g) f) x = g (f x) := rfl

/-- Currying unit natural transformation `𝟭 _root_.Born.{u} ⟶ tensorLeft X ⋙ ihomFunctor X`. -/
@[expose]
def ihomUnit (X : _root_.Born.{u}) :
    𝟭 _root_.Born.{u} ⟶ tensorLeft X ⋙ ihomFunctor X where
  app Z := _root_.LocallyBoundedMap.curry (_root_.LocallyBoundedMap.id (X × Z))

/-- Unfolding equation for `PaperLib.Born.ihomUnit`. -/
lemma ihomUnit_def (X : _root_.Born.{u}) :
    ihomUnit X =
      { app := fun Z ↦ _root_.LocallyBoundedMap.curry (_root_.LocallyBoundedMap.id (X × Z)) } :=
  rfl

/-- Component equation for `PaperLib.Born.ihomUnit`. -/
lemma ihomUnit_app_def (X Z : _root_.Born.{u}) :
    (ihomUnit X).app Z =
      _root_.LocallyBoundedMap.curry (_root_.LocallyBoundedMap.id (X × Z)) := rfl

/-- Pointwise evaluation of `(ihomUnit X).app Z` returns the pair `(x, z)`. -/
@[simp, grind =]
lemma ihomUnit_app_apply_apply (X Z : _root_.Born.{u}) (z : Z) (x : X) :
    (dsimp% ((ihomUnit X).app Z) z) x = (x, z) := rfl

/-- Evaluation counit natural transformation `ihomFunctor X ⋙ tensorLeft X ⟶ 𝟭 _root_.Born.{u}`. -/
@[expose]
def ihomCounit (X : _root_.Born.{u}) :
    ihomFunctor X ⋙ tensorLeft X ⟶ 𝟭 _root_.Born.{u} where
  app Y := _root_.LocallyBoundedMap.evalMap X Y

/-- Unfolding equation for `PaperLib.Born.ihomCounit`. -/
lemma ihomCounit_def (X : _root_.Born.{u}) :
    ihomCounit X = { app := fun Y ↦ _root_.LocallyBoundedMap.evalMap X Y } := rfl

/-- Component equation for `PaperLib.Born.ihomCounit`. -/
lemma ihomCounit_app_def (X Y : _root_.Born.{u}) :
    (ihomCounit X).app Y = _root_.LocallyBoundedMap.evalMap X Y := rfl

/-- Pointwise evaluation of `(ihomCounit X).app Y` evaluates `p.2` at `p.1`. -/
@[simp, grind =]
lemma ihomCounit_app_apply (X Y : _root_.Born.{u})
    (p : (X ⊗ (ihomFunctor X).obj Y : _root_.Born.{u})) :
    dsimp% ((ihomCounit X).app Y) p = p.2 p.1 := rfl

/-- Tensor-hom adjunction `tensorLeft X ⊣ ihomFunctor X` on `_root_.Born`. -/
@[expose]
def tensorProductAdjunction (X : _root_.Born.{u}) : tensorLeft X ⊣ ihomFunctor X where
  unit := ihomUnit X
  counit := ihomCounit X

/-- Unfolding equation for `PaperLib.Born.tensorProductAdjunction`. -/
lemma tensorProductAdjunction_def (X : _root_.Born.{u}) :
    tensorProductAdjunction X = { unit := ihomUnit X, counit := ihomCounit X } := rfl

/-- The unit of `tensorProductAdjunction X` is `ihomUnit X`. -/
@[simp, grind =]
lemma tensorProductAdjunction_unit (X : _root_.Born.{u}) :
    (tensorProductAdjunction X).unit = ihomUnit X := rfl

/-- The counit of `tensorProductAdjunction X` is `ihomCounit X`. -/
@[simp, grind =]
lemma tensorProductAdjunction_counit (X : _root_.Born.{u}) :
    (tensorProductAdjunction X).counit = ihomCounit X := rfl

/-- Curried pointwise evaluation of `(tensorProductAdjunction X).homEquiv`. -/
@[simp, grind =]
lemma tensorProductAdjunction_homEquiv_apply_apply (X Z Y : _root_.Born.{u})
    (h : X ⊗ Z ⟶ Y) (z : Z) (x : X) :
    dsimp% ((((tensorProductAdjunction X).homEquiv Z Y h) z) x) = h (x, z) := rfl

/-- Pointwise evaluation of `((tensorProductAdjunction X).homEquiv Z Y).symm`. -/
@[simp, grind =]
lemma tensorProductAdjunction_homEquiv_symm_apply (X Z Y : _root_.Born.{u})
    (k : Z ⟶ (ihomFunctor X).obj Y) (p : X × Z) :
    dsimp% (((tensorProductAdjunction X).homEquiv Z Y).symm k) p = (k p.2) p.1 := by
  change (_root_.LocallyBoundedMap.uncurryObj k) p = (k p.2) p.1
  rfl

/-- Cartesian closed (`MonoidalClosed`) structure on `_root_.Born`. -/
@[expose, instance_reducible]
def instMonoidalClosed : MonoidalClosed _root_.Born.{u} where
  closed X := { rightAdj := ihomFunctor X, adj := tensorProductAdjunction X }

scoped[PaperLib.Born] attribute [instance] PaperLib.Born.instMonoidalClosed

/-- Canonical bijection `(𝟙_ _root_.Born.{u} ⟶ X) ≃ X` evaluating a global element at
`ULift.up PUnit.unit` and sending `x : X` to `LocallyBoundedMap.const _ x`. -/
@[expose]
def globalElementEquiv (X : _root_.Born.{u}) : (𝟙_ _root_.Born.{u} ⟶ X) ≃ X where
  toFun f := f (ULift.up PUnit.unit)
  invFun x := _root_.LocallyBoundedMap.const (𝟙_ _root_.Born.{u}) x
  left_inv f := ConcreteCategory.hom_ext _ f fun x ↦ by obtain ⟨⟨⟩⟩ := x; rfl
  right_inv _ := rfl

/-- Unfolding equation for `PaperLib.Born.globalElementEquiv`. -/
lemma globalElementEquiv_def (X : _root_.Born.{u}) :
    globalElementEquiv X =
      ⟨fun f ↦ f (ULift.up PUnit.unit),
        fun x ↦ _root_.LocallyBoundedMap.const (𝟙_ _root_.Born.{u}) x,
        fun f ↦ ConcreteCategory.hom_ext _ f fun x ↦ by obtain ⟨⟨⟩⟩ := x; rfl,
        fun _ ↦ rfl⟩ := rfl

/-- Applying `globalElementEquiv X` evaluates a global element at `ULift.up PUnit.unit`. -/
@[simp, grind =]
lemma globalElementEquiv_apply (X : _root_.Born.{u}) (f : 𝟙_ _root_.Born.{u} ⟶ X) :
    globalElementEquiv X f = f (ULift.up PUnit.unit) := rfl

/-- Applying `(globalElementEquiv X).symm x` gives the constant global element with value `x`. -/
@[simp, grind =]
lemma globalElementEquiv_symm_apply (X : _root_.Born.{u}) (x : X) (u : 𝟙_ _root_.Born.{u}) :
    (globalElementEquiv X).symm x u = x := rfl

/-- Natural isomorphism `coyoneda.obj (op (𝟙_ _root_.Born.{u})) ≅ forget _root_.Born.{u}`
representing `forget _root_.Born.{u}` by the monoidal unit. -/
@[expose]
def coyonedaTensorUnitIsoForget :
    coyoneda.obj (op (𝟙_ _root_.Born.{u})) ≅ forget _root_.Born.{u} :=
  NatIso.ofComponents (fun X ↦ (globalElementEquiv X).toIso) (fun {_ _} _ ↦ rfl)

/-- Unfolding equation for `PaperLib.Born.coyonedaTensorUnitIsoForget`. -/
lemma coyonedaTensorUnitIsoForget_def :
    coyonedaTensorUnitIsoForget.{u} =
      NatIso.ofComponents (fun X ↦ (globalElementEquiv X).toIso) (fun {_ _} _ ↦ rfl) := rfl

/-- Forward component of `coyonedaTensorUnitIsoForget` at `X`. -/
@[simp, grind =]
lemma coyonedaTensorUnitIsoForget_hom_app (X : _root_.Born.{u}) :
    coyonedaTensorUnitIsoForget.{u}.hom.app X = (globalElementEquiv X).toIso.hom := rfl

/-- Inverse component of `coyonedaTensorUnitIsoForget` at `X`. -/
@[simp, grind =]
lemma coyonedaTensorUnitIsoForget_inv_app (X : _root_.Born.{u}) :
    coyonedaTensorUnitIsoForget.{u}.inv.app X = (globalElementEquiv X).toIso.inv := rfl

/-- Evaluating the forward component of `coyonedaTensorUnitIsoForget` at a global element `f`. -/
@[grind =]
lemma coyonedaTensorUnitIsoForget_hom_app_apply (X : _root_.Born.{u})
    (f : 𝟙_ _root_.Born.{u} ⟶ X) :
    (coyonedaTensorUnitIsoForget.{u}.hom.app X) f = f (ULift.up PUnit.unit) := rfl

/-- Evaluating the inverse component of `coyonedaTensorUnitIsoForget` at `x : X` gives the
constant global element with value `x`. -/
@[grind =]
lemma coyonedaTensorUnitIsoForget_inv_app_apply (X : _root_.Born.{u}) (x : X)
    (u : 𝟙_ _root_.Born.{u}) :
    ConcreteCategory.hom ((coyonedaTensorUnitIsoForget.{u}.inv.app X) x) u = x := rfl

/-- Well-pointedness of `_root_.Born`: `coyoneda.obj (op (𝟙_ _root_.Born.{u}))` is faithful. -/
theorem instFaithfulCoyonedaTensorUnit :
    (coyoneda.obj (op (𝟙_ _root_.Born.{u}))).Faithful :=
  Functor.Faithful.of_iso coyonedaTensorUnitIsoForget.{u}.symm

scoped[PaperLib.Born] attribute [instance] PaperLib.Born.instFaithfulCoyonedaTensorUnit

end MonoidalAPI

end Born

end BornCartesianClosed

/-! ### Topological concrete structure, limits/colimits, morphism classes, and strong subobjects -/

section BornTopologicalOver

universe w w' u

open _root_.CategoryTheory Limits PaperLib.CategoryTheory

namespace Born

open scoped PaperLib.Born

/-- Map sending an element of the fiber of `forget _root_.Born` over `X` to its collection of
bounded subsets in `Set (Set X)`. -/
@[expose]
def fiberToSet (X : Type u) (a : { A : _root_.Born.{u} // (forget _root_.Born.{u}).obj A = X }) :
    Set (Set X) :=
  { s : Set X | @Bornology.IsBounded X (a.2 ▸ a.1.str) s }

/-- Unfolding equation for `PaperLib.Born.fiberToSet`. -/
lemma fiberToSet_def (X : Type u)
    (a : { A : _root_.Born.{u} // (forget _root_.Born.{u}).obj A = X }) :
    fiberToSet X a = { s : Set X | @Bornology.IsBounded X (a.2 ▸ a.1.str) s } := rfl

/-- Membership characterization for `PaperLib.Born.fiberToSet`. -/
@[simp, grind =]
lemma mem_fiberToSet (X : Type u)
    (a : { A : _root_.Born.{u} // (forget _root_.Born.{u}).obj A = X }) (s : Set X) :
    s ∈ fiberToSet X a ↔ @Bornology.IsBounded X (a.2 ▸ a.1.str) s := Iff.rfl

/-- `PaperLib.Born.fiberToSet` is injective on every carrier `X : Type u`. -/
lemma fiberToSet_injective (X : Type u) : Function.Injective (fiberToSet X) := by
  rintro ⟨⟨A₁, str₁⟩, h₁⟩ ⟨⟨A₂, str₂⟩, h₂⟩ heq
  have hA₁ : A₁ = X := h₁
  have hA₂ : A₂ = X := h₂
  subst hA₁ hA₂
  exact Subtype.ext (congrArg (@_root_.Born.of A₂)
    (Bornology.ext_iff_isBounded.mpr fun s ↦ Set.ext_iff.mp heq s))

/-- Every fiber of `forget _root_.Born.{u}` over `X : Type u` is `u`-small. -/
theorem instSmallFiberForget (X : Type u) :
    Small.{u} { A : _root_.Born.{u} // (forget _root_.Born.{u}).obj A = X } :=
  small_of_injective (fiberToSet_injective X)

scoped[PaperLib.Born] attribute [instance] PaperLib.Born.instSmallFiberForget

/-- For any structured source `f : ∀ i : ι, X → Y i` over `forget _root_.Born.{u}`, equipping `X`
with `⨅ i : ι, Bornology.induced (f i)` yields an initial lift. -/
lemma isInitialLift_iInf_induced {ι : Sort w} {X : Type u} {Y : ι → _root_.Born.{u}}
    (f : ∀ i : ι, X → Y i) :
    IsInitialLift (forget _root_.Born.{u}) f
      (@_root_.Born.of X (⨅ i : ι, @Bornology.induced X (Y i) (Y i).str (f i))) rfl
      (fun i : ι ↦ (@LocallyBoundedMap.mk X (Y i)
        (⨅ j : ι, @Bornology.induced X (Y j) (Y j).str (f j)) (Y i).str (f i)
        (Bornology.le_induced_iff.mp
          (iInf_le (fun j : ι ↦ @Bornology.induced X (Y j) (Y j).str (f j)) i)) :
          @_root_.Born.of X (⨅ j : ι, @Bornology.induced X (Y j) (Y j).str (f j)) ⟶ Y i)) := by
  let bX : Bornology X := ⨅ j : ι, @Bornology.induced X (Y j) (Y j).str (f j)
  let f₀ : ∀ i : ι, @_root_.Born.of X bX ⟶ Y i := fun i ↦
    @LocallyBoundedMap.mk X (Y i) bX (Y i).str (f i)
      (Bornology.le_induced_iff.mp
        (iInf_le (fun j : ι ↦ @Bornology.induced X (Y j) (Y j).str (f j)) i))
  refine (isInitialLift_iff (forget _root_.Born.{u}) f (@_root_.Born.of X bX) rfl f₀).mpr
    ⟨fun _ _ ↦ rfl, fun Z g ↦ ⟨fun ⟨g₀, hg₀⟩ i ↦ ⟨g₀ ≫ f₀ i, fun z ↦ by
      rw [Functor.map_comp, types_comp_apply, hg₀ z]⟩, fun hh ↦ ?_⟩⟩
  let g' : Z → X := g
  have hle : Z.str ≤ @Bornology.induced Z X bX g' := by
    rw [show bX = ⨅ j : ι, @Bornology.induced X (Y j) (Y j).str (f j) from rfl,
      Bornology.induced_iInf, le_iInf_iff]
    intro i
    obtain ⟨h, hhz⟩ := hh i
    have heq : f i ∘ g' = ⇑(ConcreteCategory.hom h) := funext fun z ↦ (hhz z).symm
    rw [Bornology.induced_comp, heq]
    exact Bornology.le_induced_iff.mpr (comap_cobounded_le (ConcreteCategory.hom h))
  exact ⟨(@LocallyBoundedMap.mk Z X Z.str bX g' (Bornology.le_induced_iff.mp hle) :
    Z ⟶ @_root_.Born.of X bX), fun _ ↦ rfl⟩

/-- `_root_.Born` is topological over `Type u` via `forget _root_.Born`. -/
theorem instTopologicalOverForget : TopologicalOver (forget _root_.Born.{u}) where
  toFaithful := inferInstance
  exists_initialLift _ _ _ f := ⟨_, rfl, _, isInitialLift_iInf_induced f⟩
  small_fiber := instSmallFiberForget

scoped[PaperLib.Born] attribute [instance] PaperLib.Born.instTopologicalOverForget

/-- For any structured sink `g : ∀ i : ι, X i → Y` over `forget _root_.Born.{u}`, equipping `Y`
with `⨆ i : ι, Bornology.coinduced (g i)` yields a final sink lift. -/
lemma isFinalSinkLift_iSup_coinduced {ι : Sort w} {X : ι → _root_.Born.{u}} {Y : Type u}
    (g : ∀ i : ι, X i → Y) :
    IsFinalSinkLift (forget _root_.Born.{u}) g
      (@_root_.Born.of Y (⨆ i : ι, @Bornology.coinduced (X i) Y (X i).str (g i))) rfl
      (fun i : ι ↦ (@LocallyBoundedMap.mk (X i) Y (X i).str
        (⨆ j : ι, @Bornology.coinduced (X j) Y (X j).str (g j)) (g i)
        (Bornology.le_induced_iff.mp (Bornology.coinduced_le_iff.mp
          (le_iSup (fun j : ι ↦ @Bornology.coinduced (X j) Y (X j).str (g j)) i))) :
          X i ⟶ @_root_.Born.of Y (⨆ j : ι, @Bornology.coinduced (X j) Y (X j).str (g j)))) := by
  let bY : Bornology Y := ⨆ j : ι, @Bornology.coinduced (X j) Y (X j).str (g j)
  let g₀ : ∀ i : ι, X i ⟶ @_root_.Born.of Y bY := fun i ↦
    @LocallyBoundedMap.mk (X i) Y (X i).str bY (g i)
      (Bornology.le_induced_iff.mp (Bornology.coinduced_le_iff.mp
        (le_iSup (fun j : ι ↦ @Bornology.coinduced (X j) Y (X j).str (g j)) i)))
  refine (isFinalSinkLift_iff (forget _root_.Born.{u}) g (@_root_.Born.of Y bY) rfl g₀).mpr
    ⟨fun _ _ ↦ rfl, fun Z h ↦ ⟨fun ⟨h₀, hh₀⟩ i ↦ ⟨g₀ i ≫ h₀, fun x ↦ by
      rw [Functor.map_comp, types_comp_apply, hh₀]⟩, fun hk ↦ ?_⟩⟩
  let h' : Y → Z := h
  have hle : bY ≤ @Bornology.induced Y Z Z.str h' := by
    refine iSup_le fun i ↦ Bornology.coinduced_le_iff.mpr ?_
    obtain ⟨k, hkx⟩ := hk i
    have heq : h' ∘ g i = ⇑(ConcreteCategory.hom k) := funext fun x ↦ (hkx x).symm
    rw [Bornology.induced_comp, heq]
    exact Bornology.le_induced_iff.mpr (comap_cobounded_le (ConcreteCategory.hom k))
  exact ⟨(@LocallyBoundedMap.mk Y Z bY Z.str h' (Bornology.le_induced_iff.mp hle) :
    @_root_.Born.of Y bY ⟶ Z), fun _ ↦ rfl⟩

/-- `_root_.Born` has all limits of size `(w, w')` present in `Type u`. -/
lemma hasLimitsOfSize_of_hasLimitsOfSize_type [HasLimitsOfSize.{w, w'} (Type u)] :
    HasLimitsOfSize.{w, w'} _root_.Born.{u} :=
  TopologicalOver.hasLimitsOfSize (forget _root_.Born.{u})

/-- `forget _root_.Born.{u}` preserves all limits of size `(w, w')` present in `Type u`. -/
theorem instPreservesLimitsOfSizeForget [HasLimitsOfSize.{w, w'} (Type u)] :
    PreservesLimitsOfSize.{w, w'} (forget _root_.Born.{u}) :=
  TopologicalOver.preservesLimitsOfSize (forget _root_.Born.{u})

scoped[PaperLib.Born] attribute [instance] PaperLib.Born.instPreservesLimitsOfSizeForget

/-- `_root_.Born.{u}` is small-complete (`HasLimits`). -/
theorem instHasLimitsOfSizeUniv : HasLimits _root_.Born.{u} :=
  TopologicalOver.hasLimits (forget _root_.Born.{u})

scoped[PaperLib.Born] attribute [instance] PaperLib.Born.instHasLimitsOfSizeUniv

/-- `forget _root_.Born.{u}` preserves all small limits (`PreservesLimits`). -/
theorem instPreservesLimitsForget : PreservesLimits (forget _root_.Born.{u}) :=
  TopologicalOver.preservesLimits (forget _root_.Born.{u})

scoped[PaperLib.Born] attribute [instance] PaperLib.Born.instPreservesLimitsForget

/-- `_root_.Born.{u}` has all finite limits (`HasFiniteLimits`). -/
theorem instHasFiniteLimits : HasFiniteLimits _root_.Born.{u} :=
  TopologicalOver.hasFiniteLimits (forget _root_.Born.{u})

scoped[PaperLib.Born] attribute [instance] PaperLib.Born.instHasFiniteLimits

/-- `forget _root_.Born.{u}` preserves all finite limits (`PreservesFiniteLimits`). -/
theorem instPreservesFiniteLimitsForget : PreservesFiniteLimits (forget _root_.Born.{u}) :=
  TopologicalOver.preservesFiniteLimits (forget _root_.Born.{u})

scoped[PaperLib.Born] attribute [instance] PaperLib.Born.instPreservesFiniteLimitsForget

/-- `_root_.Born` has all colimits of size `(w, w')` present in `Type u`. -/
lemma hasColimitsOfSize_of_hasColimitsOfSize_type [HasColimitsOfSize.{w, w'} (Type u)] :
    HasColimitsOfSize.{w, w'} _root_.Born.{u} :=
  TopologicalOver.hasColimitsOfSize (forget _root_.Born.{u})

/-- `forget _root_.Born.{u}` preserves all colimits of size `(w, w')` present in `Type u`. -/
theorem instPreservesColimitsOfSizeForget [HasColimitsOfSize.{w, w'} (Type u)] :
    PreservesColimitsOfSize.{w, w'} (forget _root_.Born.{u}) :=
  TopologicalOver.preservesColimitsOfSize (forget _root_.Born.{u})

scoped[PaperLib.Born] attribute [instance] PaperLib.Born.instPreservesColimitsOfSizeForget

/-- `_root_.Born.{u}` is small-cocomplete (`HasColimits`). -/
theorem instHasColimits : HasColimits _root_.Born.{u} :=
  TopologicalOver.hasColimits (forget _root_.Born.{u})

scoped[PaperLib.Born] attribute [instance] PaperLib.Born.instHasColimits

/-- `forget _root_.Born.{u}` preserves all small colimits (`PreservesColimits`). -/
theorem instPreservesColimitsForget : PreservesColimits (forget _root_.Born.{u}) :=
  TopologicalOver.preservesColimits (forget _root_.Born.{u})

scoped[PaperLib.Born] attribute [instance] PaperLib.Born.instPreservesColimitsForget

/-- `_root_.Born.{u}` has all finite colimits (`HasFiniteColimits`). -/
theorem instHasFiniteColimits : HasFiniteColimits _root_.Born.{u} :=
  TopologicalOver.hasFiniteColimits (forget _root_.Born.{u})

scoped[PaperLib.Born] attribute [instance] PaperLib.Born.instHasFiniteColimits

/-- `forget _root_.Born.{u}` preserves all finite colimits (`PreservesFiniteColimits`). -/
theorem instPreservesFiniteColimitsForget : PreservesFiniteColimits (forget _root_.Born.{u}) :=
  TopologicalOver.preservesFiniteColimits (forget _root_.Born.{u})

scoped[PaperLib.Born] attribute [instance] PaperLib.Born.instPreservesFiniteColimitsForget

/-- `_root_.Born.{u}` has wide pullbacks of arbitrary families of strong monomorphisms. -/
lemma hasWidePullbacksOfStrongMono : HasWidePullbacksOfStrongMono _root_.Born.{u} :=
  TopologicalOver.hasWidePullbacksOfStrongMono (forget _root_.Born.{u})

/-- `_root_.Born.{u}` is finitely well-complete (`FinitelyWellComplete`). -/
theorem instFinitelyWellComplete : FinitelyWellComplete _root_.Born.{u} :=
  TopologicalOver.finitelyWellComplete (forget _root_.Born.{u})

scoped[PaperLib.Born] attribute [instance] PaperLib.Born.instFinitelyWellComplete

/-- A morphism `m : X ⟶ Y` in `_root_.Born` is a monomorphism if and only if its underlying
function is injective. -/
theorem mono_iff_injective {X Y : _root_.Born.{u}} (m : X ⟶ Y) : Mono m ↔ Function.Injective m :=
  TopologicalOver.mono_iff_injective_map (forget _root_.Born.{u}) m

/-- A morphism `m : X ⟶ Y` in `_root_.Born` is an epimorphism if and only if its underlying
function is surjective. -/
theorem epi_iff_surjective {X Y : _root_.Born.{u}} (m : X ⟶ Y) : Epi m ↔ Function.Surjective m :=
  TopologicalOver.epi_iff_surjective_map (forget _root_.Born.{u}) m

/-- A morphism `m : X ⟶ Y` in `_root_.Born` is initial with respect to `forget _root_.Born.{u}`
if and only if `m` is bornologically inducing (`Bornology.IsInducing`). -/
theorem isInitialMorphism_forget_iff_isInducing {X Y : _root_.Born.{u}} (m : X ⟶ Y) :
    IsInitialMorphism (forget _root_.Born.{u}) m ↔ Bornology.IsInducing m := by
  rw [Bornology.isInducing_iff]
  constructor
  · intro hm
    refine le_antisymm
      (Bornology.le_induced_iff.mpr (comap_cobounded_le (ConcreteCategory.hom m))) ?_
    let Z : _root_.Born.{u} := @_root_.Born.of X (Bornology.induced m)
    let hZ : Z ⟶ Y := @LocallyBoundedMap.inducedDom X Y Y.str m
    obtain ⟨g₀, hg₀⟩ := hm.exists_lift (Z := Z) id hZ (fun _ ↦ rfl)
    have hg₀_eq : (g₀ : X → X) = id := funext hg₀
    have hle : Bornology.induced m ≤ @Bornology.induced X X X.str g₀ :=
      Bornology.le_induced_iff.mpr (comap_cobounded_le (ConcreteCategory.hom g₀))
    rwa [hg₀_eq, Bornology.induced_id] at hle
  · intro hstr
    rw [isInitialMorphism_iff]
    intro Z g
    refine ⟨fun ⟨g₀, hg₀⟩ ↦ ⟨g₀ ≫ m, fun z ↦ by
      rw [Functor.map_comp, types_comp_apply, hg₀ z]⟩, fun ⟨h, hh⟩ ↦ ?_⟩
    let g' : Z → X := g
    have hcomp : (m : X → Y) ∘ g' = ⇑(ConcreteCategory.hom h) :=
      funext fun z ↦ (hh z).symm
    have hle : Z.str ≤ @Bornology.induced Z X X.str g' := by
      rw [hstr, Bornology.induced_comp, hcomp]
      exact Bornology.le_induced_iff.mpr (comap_cobounded_le (ConcreteCategory.hom h))
    exact ⟨(@LocallyBoundedMap.mk Z X Z.str X.str g' (Bornology.le_induced_iff.mp hle) : Z ⟶ X),
      fun _ ↦ rfl⟩

/-- A morphism `m : X ⟶ Y` in `_root_.Born` is an initial injection with respect to
`forget _root_.Born.{u}` if and only if `m` is a bornological embedding
(`Bornology.IsEmbedding`). -/
theorem isInitialInjection_forget_iff_isEmbedding {X Y : _root_.Born.{u}} (m : X ⟶ Y) :
    IsInitialInjection (forget _root_.Born.{u}) m ↔ Bornology.IsEmbedding m := by
  rw [isInitialInjection_iff, isInitialMorphism_forget_iff_isInducing, Bornology.isEmbedding_iff]
  rfl

/-- A morphism `m : X ⟶ Y` in `_root_.Born` is a strong monomorphism if and only if `m` is an
initial injection with respect to `forget _root_.Born.{u}`. -/
theorem strongMono_iff_isInitialInjection {X Y : _root_.Born.{u}} (m : X ⟶ Y) :
    StrongMono m ↔ IsInitialInjection (forget _root_.Born.{u}) m :=
  TopologicalOver.strongMono_iff_isInitialInjection (forget _root_.Born.{u}) m

/-- A morphism `m : X ⟶ Y` in `_root_.Born` is a strong monomorphism if and only if `m` is a
bornological embedding (`Bornology.IsEmbedding`). -/
theorem strongMono_iff_isEmbedding {X Y : _root_.Born.{u}} (m : X ⟶ Y) :
    StrongMono m ↔ Bornology.IsEmbedding m := by
  rw [strongMono_iff_isInitialInjection, isInitialInjection_forget_iff_isEmbedding]

/-- A morphism `m : X ⟶ Y` in `_root_.Born` is a strong monomorphism if and only if `m` is
injective and cobounded (`Bornology.IsCoboundedMap`). -/
theorem strongMono_iff_injective_and_isCoboundedMap {X Y : _root_.Born.{u}} (m : X ⟶ Y) :
    StrongMono m ↔ Function.Injective m ∧ Bornology.IsCoboundedMap m :=
  (strongMono_iff_isEmbedding m).trans
    (_root_.LocallyBoundedMap.isEmbedding_iff_injective_and_isCoboundedMap m)

/-- Canonical equivalence `(X ≃ᵇ Y) ≃ (X ≅ Y)` identifying bornological equivalences with
categorical isomorphisms in `_root_.Born`. -/
@[expose]
def isoOfBornologyEquiv {X Y : _root_.Born.{u}} : (X ≃ᵇ Y) ≃ (X ≅ Y) where
  toFun e :=
    { hom := e.toLocallyBoundedMap
      inv := e.symm.toLocallyBoundedMap
      hom_inv_id := ConcreteCategory.hom_ext _ _ e.symm_apply_apply
      inv_hom_id := ConcreteCategory.hom_ext _ _ e.apply_symm_apply }
  invFun i :=
    { toFun := i.hom
      invFun := i.inv
      left_inv := fun x ↦ ConcreteCategory.congr_hom i.hom_inv_id x
      right_inv := fun y ↦ ConcreteCategory.congr_hom i.inv_hom_id y
      comap_cobounded_toFun_le' := comap_cobounded_le (ConcreteCategory.hom i.hom)
      comap_cobounded_invFun_le' := comap_cobounded_le (ConcreteCategory.hom i.inv) }
  left_inv _ := by ext; rfl
  right_inv _ := Iso.ext (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- Unfolding equation for `PaperLib.Born.isoOfBornologyEquiv`. -/
lemma isoOfBornologyEquiv_def {X Y : _root_.Born.{u}} :
    (isoOfBornologyEquiv : (X ≃ᵇ Y) ≃ (X ≅ Y)) =
      ⟨fun e ↦ ⟨e.toLocallyBoundedMap, e.symm.toLocallyBoundedMap,
          ConcreteCategory.hom_ext _ _ e.symm_apply_apply,
          ConcreteCategory.hom_ext _ _ e.apply_symm_apply⟩,
        fun i ↦ ⟨⟨i.hom, i.inv, fun x ↦ ConcreteCategory.congr_hom i.hom_inv_id x,
          fun y ↦ ConcreteCategory.congr_hom i.inv_hom_id y⟩,
          comap_cobounded_le (ConcreteCategory.hom i.hom),
          comap_cobounded_le (ConcreteCategory.hom i.inv)⟩,
        fun _ ↦ by ext; rfl, fun _ ↦ Iso.ext (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)⟩ := rfl

/-- The forward morphism of `isoOfBornologyEquiv e` is `e.toLocallyBoundedMap`. -/
@[simp, grind =]
lemma isoOfBornologyEquiv_apply_hom {X Y : _root_.Born.{u}} (e : X ≃ᵇ Y) :
    (isoOfBornologyEquiv e).hom = e.toLocallyBoundedMap := rfl

/-- The inverse morphism of `isoOfBornologyEquiv e` is `e.symm.toLocallyBoundedMap`. -/
@[simp, grind =]
lemma isoOfBornologyEquiv_apply_inv {X Y : _root_.Born.{u}} (e : X ≃ᵇ Y) :
    (isoOfBornologyEquiv e).inv = e.symm.toLocallyBoundedMap := rfl

/-- Applying `isoOfBornologyEquiv.symm i` evaluates the forward morphism `i.hom`. -/
@[simp, grind =]
lemma isoOfBornologyEquiv_symm_apply {X Y : _root_.Born.{u}} (i : X ≅ Y) (x : X) :
    (isoOfBornologyEquiv.symm i) x = i.hom x := rfl

/-- A morphism `m : X ⟶ Y` in `_root_.Born` is an isomorphism if and only if `m` extends to a
`BornologyEquiv` `X ≃ᵇ Y`. -/
theorem isIso_iff_exists_bornologyEquiv {X Y : _root_.Born.{u}} (m : X ⟶ Y) :
    IsIso m ↔ ∃ e : X ≃ᵇ Y, ⇑e = ⇑m := by
  refine ⟨fun _ ↦ ⟨isoOfBornologyEquiv.symm (asIso m), rfl⟩, fun ⟨e, he⟩ ↦ ?_⟩
  have hm : m = (isoOfBornologyEquiv e).hom :=
    ConcreteCategory.hom_ext _ _ fun x ↦ (congrFun he x).symm
  rw [hm]; infer_instance

/-- A morphism `m : X ⟶ Y` in `_root_.Born` is an isomorphism if and only if `m` is bijective and
cobounded (`Bornology.IsCoboundedMap`). -/
theorem isIso_iff_bijective_and_isCoboundedMap {X Y : _root_.Born.{u}} (m : X ⟶ Y) :
    IsIso m ↔ Function.Bijective m ∧ Bornology.IsCoboundedMap m :=
  (isIso_iff_exists_bornologyEquiv m).trans
    (_root_.LocallyBoundedMap.exists_bornologyEquiv_iff_bijective_and_isCoboundedMap m)

/-- Order isomorphism `StrongSubobject X ≃o Set X` between strong subobjects of `X` in
`_root_.Born` and subsets of `X` ordered by inclusion. -/
@[expose]
noncomputable def strongSubobjectOrderIso (X : _root_.Born.{u}) : StrongSubobject X ≃o Set X :=
  TopologicalOver.strongSubobjectOrderIso (forget _root_.Born.{u}) X

/-- Unfolding equation for `PaperLib.Born.strongSubobjectOrderIso`. -/
lemma strongSubobjectOrderIso_def (X : _root_.Born.{u}) :
    strongSubobjectOrderIso X =
      TopologicalOver.strongSubobjectOrderIso (forget _root_.Born.{u}) X := rfl

/-- Applying `strongSubobjectOrderIso X` takes the range of the representing arrow. -/
@[simp, grind =]
lemma strongSubobjectOrderIso_apply (X : _root_.Born.{u}) (S : StrongSubobject X) :
    strongSubobjectOrderIso X S = Set.range ⇑S.1.arrow :=
  (TopologicalOver.strongSubobjectOrderIso_apply (forget _root_.Born.{u}) X S).trans
    (TopologicalOver.strongSubobjectToSet_apply (forget _root_.Born.{u}) X S)

/-- The range of the arrow representing `(strongSubobjectOrderIso X).symm s` is `s`. -/
@[simp, grind =]
lemma range_strongSubobjectOrderIso_symm_apply (X : _root_.Born.{u}) (s : Set X) :
    Set.range ⇑((strongSubobjectOrderIso X).symm s).1.arrow = s :=
  TopologicalOver.range_map_strongSubobjectOrderIso_symm_apply (forget _root_.Born.{u}) X s

/-- Recovering a strong subobject `S` from the range of its representing arrow. -/
@[simp, grind =]
lemma strongSubobjectOrderIso_symm_range_arrow (X : _root_.Born.{u}) (S : StrongSubobject X) :
    (strongSubobjectOrderIso X).symm (Set.range ⇑S.1.arrow) = S :=
  TopologicalOver.strongSubobjectOrderIso_symm_range_map_arrow (forget _root_.Born.{u}) X S

/-- `StrongSubobject X` in `_root_.Born` is `u`-small. -/
theorem instSmallStrongSubobject (X : _root_.Born.{u}) : Small.{u} (StrongSubobject X) :=
  TopologicalOver.small_strongSubobject (forget _root_.Born.{u}) X

scoped[PaperLib.Born] attribute [instance] PaperLib.Born.instSmallStrongSubobject

end Born

end BornTopologicalOver

/-! ### Compact-bornology functors from `TopCat` and bimorphism separation -/

section TopCatFunctorsAndBimorphism

open _root_.CategoryTheory

universe u

namespace TopCat

/-- Object property on `_root_.TopCat.{u}` cutting out the full subcategory of $R_1$ topological
spaces. -/
@[expose]
def r1ObjProp : ObjectProperty _root_.TopCat.{u} := fun T : _root_.TopCat.{u} ↦ R1Space T

/-- Unfolding equation for `PaperLib.TopCat.r1ObjProp`. -/
lemma r1ObjProp_def : r1ObjProp.{u} = fun T : _root_.TopCat.{u} ↦ R1Space T := rfl

/-- Membership characterization for `PaperLib.TopCat.r1ObjProp`. -/
@[simp, grind =]
lemma r1ObjProp_iff (T : _root_.TopCat.{u}) : r1ObjProp.{u} T ↔ R1Space T := Iff.rfl

/-- Objects in `PaperLib.TopCat.r1ObjProp.FullSubcategory` carry an `R1Space` instance on
`T.obj`. -/
instance instR1SpaceFullSubcategoryObj (T : r1ObjProp.{u}.FullSubcategory) : R1Space T.obj :=
  T.property

end TopCat

namespace Born

/-- Concrete functor `TopCat.{u} ⥤ Born.{u}` equipping each topological space `T` with its
compact-set bornology `Bornology.inCompact T`. -/
@[expose, simps]
def fromTopCatInCompact : _root_.TopCat.{u} ⥤ _root_.Born.{u} where
  obj T := @_root_.Born.of T (Bornology.inCompact T)
  map {T₁ T₂} f :=
    @LocallyBoundedMap.ofMapBounded T₁ T₂ (Bornology.inCompact T₁) (Bornology.inCompact T₂) f
      fun _ hs ↦
        let ⟨K, hK, hsK⟩ := Bornology.inCompact.isBounded_iff.mp hs
        Bornology.inCompact.isBounded_iff.mpr
          ⟨f '' K, hK.image f.hom.continuous, Set.image_mono hsK⟩

/-- Unfolding equation for `PaperLib.Born.fromTopCatInCompact`. -/
lemma fromTopCatInCompact_def :
    fromTopCatInCompact.{u} =
      { obj := fun T ↦ @_root_.Born.of T (Bornology.inCompact T)
        map := fun {T₁ T₂} f ↦
          @LocallyBoundedMap.ofMapBounded T₁ T₂ (Bornology.inCompact T₁) (Bornology.inCompact T₂)
            f fun _ hs ↦
              let ⟨K, hK, hsK⟩ := Bornology.inCompact.isBounded_iff.mp hs
              Bornology.inCompact.isBounded_iff.mpr
                ⟨f '' K, hK.image f.hom.continuous, Set.image_mono hsK⟩ } := rfl

/-- `PaperLib.Born.fromTopCatInCompact` commutes definitionally with the forgetful functors to
`Type u`. -/
@[simp, defeq, grind =]
lemma fromTopCatInCompact_comp_forget :
    fromTopCatInCompact.{u} ⋙ forget _root_.Born.{u} = forget _root_.TopCat.{u} := rfl

/-- Pointwise evaluation of `fromTopCatInCompact.map f` agrees with `f`. -/
@[grind =]
lemma fromTopCatInCompact_map_apply {T₁ T₂ : _root_.TopCat.{u}} (f : T₁ ⟶ T₂) (x : T₁) :
    (fromTopCatInCompact.{u}.map f) x = f x := rfl

/-- On any $R_0$ topological space `T`, the identity map is a morphism in `_root_.Born` from
`(T, Bornology.relativelyCompact T)` to `fromTopCatInCompact.obj T`, witnessing refinement of the
compact bornology by the relatively compact bornology. -/
@[expose]
def relativelyCompactToInCompactHom (T : _root_.TopCat.{u}) [R0Space T] :
    @_root_.Born.of T (Bornology.relativelyCompact T) ⟶ fromTopCatInCompact.{u}.obj T :=
  @LocallyBoundedMap.mk T T (Bornology.relativelyCompact T) (Bornology.inCompact T) id
    (Filter.comap_id.le.trans Filter.cocompact_le_coclosedCompact)

/-- Unfolding equation for `PaperLib.Born.relativelyCompactToInCompactHom`. -/
lemma relativelyCompactToInCompactHom_def (T : _root_.TopCat.{u}) [R0Space T] :
    relativelyCompactToInCompactHom T =
      @LocallyBoundedMap.mk T T (Bornology.relativelyCompact T) (Bornology.inCompact T) id
        (Filter.comap_id.le.trans Filter.cocompact_le_coclosedCompact) := rfl

/-- Pointwise evaluation of `relativelyCompactToInCompactHom T` is the identity. -/
@[simp, grind =]
lemma relativelyCompactToInCompactHom_apply (T : _root_.TopCat.{u}) [R0Space T] (x : T) :
    dsimp% (relativelyCompactToInCompactHom T x) = x := rfl

/-- Concrete functor `TopCat.r1ObjProp.FullSubcategory ⥤ Born.{u}` equipping each $R_1$ topological
space with its relatively compact bornology `Bornology.relativelyCompact`. -/
@[expose, simps obj_carrier map]
def fromTopCatR1RelativelyCompact :
    TopCat.r1ObjProp.{u}.FullSubcategory ⥤ _root_.Born.{u} where
  obj T := @_root_.Born.of T.obj (Bornology.relativelyCompact T.obj)
  map {T₁ T₂} f :=
    @LocallyBoundedMap.ofMapBounded T₁.obj T₂.obj
      (Bornology.relativelyCompact T₁.obj) (Bornology.relativelyCompact T₂.obj) f.hom
      fun _ hs ↦ by
        rw [Bornology.relativelyCompact_eq_inCompact] at hs ⊢
        obtain ⟨K, hK, hsK⟩ := Bornology.inCompact.isBounded_iff.mp hs
        exact Bornology.inCompact.isBounded_iff.mpr
          ⟨f.hom '' K, hK.image f.hom.hom.continuous, Set.image_mono hsK⟩

/-- Unfolding equation for `PaperLib.Born.fromTopCatR1RelativelyCompact`. -/
lemma fromTopCatR1RelativelyCompact_def :
    fromTopCatR1RelativelyCompact.{u} =
      { obj := fun T ↦ @_root_.Born.of T.obj (Bornology.relativelyCompact T.obj)
        map := fun {T₁ T₂} f ↦
          @LocallyBoundedMap.ofMapBounded T₁.obj T₂.obj
            (Bornology.relativelyCompact T₁.obj) (Bornology.relativelyCompact T₂.obj) f.hom
            fun _ hs ↦ by
              rw [Bornology.relativelyCompact_eq_inCompact] at hs ⊢
              obtain ⟨K, hK, hsK⟩ := Bornology.inCompact.isBounded_iff.mp hs
              exact Bornology.inCompact.isBounded_iff.mpr
                ⟨f.hom '' K, hK.image f.hom.hom.continuous, Set.image_mono hsK⟩ } := rfl

/-- The bornology on `fromTopCatR1RelativelyCompact.obj T` is
`Bornology.relativelyCompact T.obj`. -/
lemma fromTopCatR1RelativelyCompact_obj_str (T : TopCat.r1ObjProp.{u}.FullSubcategory) :
    (fromTopCatR1RelativelyCompact.{u}.obj T).str = Bornology.relativelyCompact T.obj := rfl

/-- On `PaperLib.TopCat.r1ObjProp.FullSubcategory`, the bornology of
`fromTopCatR1RelativelyCompact.obj T` simplifies to `Bornology.inCompact T.obj`. -/
@[simp, grind =]
lemma fromTopCatR1RelativelyCompact_obj_str_eq_inCompact
    (T : TopCat.r1ObjProp.{u}.FullSubcategory) :
    (fromTopCatR1RelativelyCompact.{u}.obj T).str = Bornology.inCompact T.obj :=
  Bornology.relativelyCompact_eq_inCompact

/-- `PaperLib.Born.fromTopCatR1RelativelyCompact` commutes definitionally with the forgetful
functors to `Type u`. -/
@[simp, defeq, grind =]
lemma fromTopCatR1RelativelyCompact_comp_forget :
    fromTopCatR1RelativelyCompact.{u} ⋙ forget _root_.Born.{u} =
      TopCat.r1ObjProp.{u}.ι ⋙ forget _root_.TopCat.{u} := rfl

/-- Pointwise evaluation of `fromTopCatR1RelativelyCompact.map f` agrees with `f.hom`. -/
@[grind =]
lemma fromTopCatR1RelativelyCompact_map_apply
    {T₁ T₂ : TopCat.r1ObjProp.{u}.FullSubcategory} (f : T₁ ⟶ T₂) (x : T₁.obj) :
    (fromTopCatR1RelativelyCompact.{u}.map f) x = f.hom x := rfl

/-- Canonical natural isomorphism between `PaperLib.Born.fromTopCatR1RelativelyCompact` and
`TopCat.r1ObjProp.ι ⋙ fromTopCatInCompact` on $R_1$ topological spaces, acting as the identity on
underlying carriers. -/
@[expose]
def fromTopCatR1RelativelyCompactIsoInCompact :
    fromTopCatR1RelativelyCompact.{u} ≅
      TopCat.r1ObjProp.{u}.ι ⋙ fromTopCatInCompact.{u} :=
  NatIso.ofComponents
    (fun T ↦
      { hom := relativelyCompactToInCompactHom T.obj
        inv := @LocallyBoundedMap.mk T.obj T.obj (Bornology.inCompact T.obj)
          (Bornology.relativelyCompact T.obj) id
          (by rw [Bornology.relativelyCompact_eq_inCompact]; exact Filter.comap_id.le) })
    (fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- Unfolding equation for `PaperLib.Born.fromTopCatR1RelativelyCompactIsoInCompact`. -/
lemma fromTopCatR1RelativelyCompactIsoInCompact_def :
    fromTopCatR1RelativelyCompactIsoInCompact.{u} =
      NatIso.ofComponents
        (fun T ↦
          { hom := relativelyCompactToInCompactHom T.obj
            inv := @LocallyBoundedMap.mk T.obj T.obj (Bornology.inCompact T.obj)
              (Bornology.relativelyCompact T.obj) id
              (by rw [Bornology.relativelyCompact_eq_inCompact]; exact Filter.comap_id.le) })
        (fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl) := rfl

/-- Pointwise evaluation of the forward component of
`fromTopCatR1RelativelyCompactIsoInCompact` is the identity. -/
@[simp, grind =]
lemma fromTopCatR1RelativelyCompactIsoInCompact_hom_app_apply
    (T : TopCat.r1ObjProp.{u}.FullSubcategory) (x : T.obj) :
    dsimp% (fromTopCatR1RelativelyCompactIsoInCompact.{u}.hom.app T) x = x := rfl

/-- Pointwise evaluation of the inverse component of
`fromTopCatR1RelativelyCompactIsoInCompact` is the identity. -/
@[simp, grind =]
lemma fromTopCatR1RelativelyCompactIsoInCompact_inv_app_apply
    (T : TopCat.r1ObjProp.{u}.FullSubcategory) (x : T.obj) :
    dsimp% (fromTopCatR1RelativelyCompactIsoInCompact.{u}.inv.app T) x = x := rfl

/-- The identity-carrier morphism in `_root_.Born` from discrete `(ℝ, ⊥)` to Euclidean `ℝ`. -/
@[expose]
def botToEuclideanRealHom : @_root_.Born.of ℝ ⊥ ⟶ _root_.Born.of ℝ :=
  @LocallyBoundedMap.ofDiscreteBornology ℝ ℝ ⊥ Bornology.instDiscreteBornologyBot inferInstance id

/-- Unfolding equation for `PaperLib.Born.botToEuclideanRealHom`. -/
lemma botToEuclideanRealHom_def :
    botToEuclideanRealHom =
      @LocallyBoundedMap.ofDiscreteBornology ℝ ℝ ⊥ Bornology.instDiscreteBornologyBot
        inferInstance id := rfl

/-- Pointwise evaluation of `botToEuclideanRealHom` is the identity on `ℝ`. -/
@[simp, grind =]
lemma botToEuclideanRealHom_apply (x : ℝ) :
    dsimp% (botToEuclideanRealHom x) = x := rfl

/-- `PaperLib.Born.botToEuclideanRealHom` is a monomorphism in `_root_.Born`. -/
theorem mono_botToEuclideanRealHom : Mono botToEuclideanRealHom :=
  (mono_iff_injective botToEuclideanRealHom).mpr Function.injective_id

/-- `PaperLib.Born.botToEuclideanRealHom` is an epimorphism in `_root_.Born`. -/
theorem epi_botToEuclideanRealHom : Epi botToEuclideanRealHom :=
  (epi_iff_surjective botToEuclideanRealHom).mpr Function.surjective_id

/-- `PaperLib.Born.botToEuclideanRealHom` is not a strong monomorphism in `_root_.Born`. -/
theorem not_strongMono_botToEuclideanRealHom : ¬ StrongMono botToEuclideanRealHom := by
  rw [strongMono_iff_injective_and_isCoboundedMap]
  rintro ⟨-, hcob⟩
  exact Bornology.not_isCoboundedMap_id_bot_real hcob

/-- `PaperLib.Born.botToEuclideanRealHom` is not an isomorphism in `_root_.Born`. -/
theorem not_isIso_botToEuclideanRealHom : ¬ IsIso botToEuclideanRealHom := by
  rw [isIso_iff_bijective_and_isCoboundedMap]
  rintro ⟨-, hcob⟩
  exact Bornology.not_isCoboundedMap_id_bot_real hcob

/-- For every universe `u`, `_root_.Born.{u}` is not a balanced category (`¬ Balanced`),
witnessed by the identity-carrier bimorphism from `(ULift.{u} ℝ, ⊥)` to `ULift.{u} ℝ`. -/
theorem not_balanced : ¬ Balanced _root_.Born.{u} := by
  intro _
  let m : @_root_.Born.of (ULift.{u} ℝ) ⊥ ⟶ _root_.Born.of (ULift.{u} ℝ) :=
    @LocallyBoundedMap.ofDiscreteBornology (ULift.{u} ℝ) (ULift.{u} ℝ) ⊥
      Bornology.instDiscreteBornologyBot inferInstance id
  have : Mono m := (mono_iff_injective m).mpr Function.injective_id
  have : Epi m := (epi_iff_surjective m).mpr Function.surjective_id
  have hiso : IsIso m := isIso_of_mono_of_epi m
  obtain ⟨e, -⟩ := (isIso_iff_exists_bornologyEquiv m).mp hiso
  have : DiscreteBornology (ULift.{u} ℝ) :=
    @BornologyEquiv.discreteBornology (ULift.{u} ℝ) (ULift.{u} ℝ) ⊥ _
      Bornology.instDiscreteBornologyBot e
  exact Bornology.not_discreteBornology_real
    (BornologyEquiv.ulift : ULift.{u} ℝ ≃ᵇ ℝ).discreteBornology

end Born

end TopCatFunctorsAndBimorphism

end PaperLib
