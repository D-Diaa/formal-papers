module

public import PaperLib.AlgebraicTopology.SegalGammaSet.Defs
public import PaperLib.RingTheory.CyclicCohomology.HochschildHomology
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.LinearAlgebra.TensorProduct.Map

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.OfMap

/-!
# Pirashvili's Loday Functor, Kan Extension, and Simplicial Spheres

This module develops Pirashvili's Loday functor $\mathcal{L}(A) : \mathsf{Fin}_* \to
\mathsf{Mod}_k$ for a commutative $k$-algebra $A$, its pointwise left Kan extension characterization
from Segal's skeletal category $\Gamma^{\mathrm{op}}$, the higher-order Hochschild chain complex and
homology $\mathrm{HOH}_*(A; Y)$ of a pointed simplicial finite set $Y$, the canonical simplicial
circle $S^1 = \Delta^1 / \partial\Delta^1$ and simplicial spheres $S^p$, and the explicit
isomorphism identifying $\mathrm{HOH}_*(A; S^1)$ with classical Hochschild homology
`TauCeti.hochschildHomology`.

## Main definitions

* `PaperLib.HigherOrderHochschild.FinPointed`, `FinPointed.of`, `FinPointed.homMk`,
  `FinPointed.isoMk`, `FinPointed.finite`, `FinPointed.uliftFunctor`, `FinPointed.smash`: the
  category $\mathsf{Fin}_*$ of finite pointed sets as a full subcategory of `Pointed`, universe
  lifting, and the pointed smash product.
* `PaperLib.HigherOrderHochschild.SegalGammaOp.toFinPointed`,
  `PaperLib.HigherOrderHochschild.SegalGammaOp.finPointedEquiv`,
  `PaperLib.HigherOrderHochschild.SegalGammaOp.toFinPointedSmashIso`: equivalence
  $\Gamma^{\mathrm{op}} \simeq \mathsf{Fin}_*$ and compatibility of smash products.
* `PaperLib.HigherOrderHochschild.lodayFiberProd`, `lodayMap`, `lodayFinSplitEquiv`,
  `lodayFunctor`, `lodayGammaFunctor`: multiplication along fibers, the Loday functor on
  $\mathsf{Fin}_*$ and $\Gamma^{\mathrm{op}}$, and the splitting
  $\mathrm{Fin}(n + 1) \mapsto A \otimes_k A^{\otimes n}$.
* `PaperLib.HigherOrderHochschild.lodayPointwiseKan`, `lodayPointwiseKanIso`,
  `lodayNatTransExtend`: pointwise left Kan extension of `lodayGammaFunctor` along
  `SegalGammaOp.toFinPointed` and extension of natural transformations.
* `PaperLib.HigherOrderHochschild.lodaySimplicial`, `higherOrderHochschildComplex`,
  `higherOrderHochschildHomology`: higher-order Loday simplicial $k$-module, alternating face-map
  chain complex, and homology.
* `PaperLib.HigherOrderHochschild.simplicialCircle`, `simplicialCircleObjIso`, `simplicialSmash`,
  `simplicialSphere`, `higherOrderHochschildComplexCircleIso`,
  `higherOrderHochschildHomologyCircleIso`, `higherOrderHochschildHomologyCircleZeroEquiv`: the
  simplicial circle $S^1$ and spheres $S^p$, and the explicit isomorphism with
  `TauCeti.hochschildHomology`.

## Main results

* `PaperLib.HigherOrderHochschild.FinPointed.smashMap_comp`,
  `PaperLib.HigherOrderHochschild.lodayFunctor_map_tprod`: functoriality of the smash product and
  Pirashvili's Loday functor via fiberwise multiplication.
* `PaperLib.HigherOrderHochschild.whiskerLeft_lodayNatTransExtend`,
  `PaperLib.HigherOrderHochschild.natTrans_ext_of_toFinPointed`: universal Kan-extension
  characterization and unique extension of natural transformations from $\Gamma^{\mathrm{op}}$ to
  $\mathsf{Fin}_*$.
* `PaperLib.HigherOrderHochschild.lodaySimplicialCircle_δ_eq_hochschildChainFace`,
  `PaperLib.HigherOrderHochschild.lodaySimplicialCircle_alternatingDiff_eq_hochschildBoundary`,
  `PaperLib.HigherOrderHochschild.higherOrderHochschildHomology_circle_zero_nontrivial`:
  identification of $\mathrm{HOH}_*(A; S^1)$ with classical Hochschild homology
  `TauCeti.hochschildHomology`.

## References

* T. Pirashvili, *Hodge decomposition for higher order Hochschild homology*,
  Ann. Sci. École Norm. Sup. (4) 33 (2000), 151–179, `doi:10.1016/s0012-9593(00)00107-5`.
* G. Ginot, *Higher order Hochschild cohomology*,
  C. R. Math. Acad. Sci. Paris 346 (2008), 5–10, `doi:10.1016/j.crma.2007.11.010`.
* J.-L. Loday, *Cyclic Homology*, Grundlehren der mathematischen Wissenschaften 301,
  Springer, Berlin, 1998, `doi:10.1007/978-3-662-11389-9`.
* S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics 5,
  Springer, New York, 1971, `doi:10.1007/978-1-4612-9839-7`.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, `doi:10.1017/cbo9781139644136`.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators TensorProduct Simplicial

namespace PaperLib.HigherOrderHochschild

section FinPointedCategory

universe v w

/-- The category $\mathsf{Fin}_*$ of finite pointed sets, realized as the full subcategory of
`Pointed.{v}` on objects whose underlying type is finite. -/
abbrev FinPointed : Type (v + 1) :=
  ObjectProperty.FullSubcategory (fun T : Pointed.{v} ↦ Finite T.X)

namespace FinPointed

/-- The underlying type of an object of `FinPointed` is finite. -/
scoped instance finite (T : FinPointed.{v}) : Finite T.obj.X := T.property

/-- Construct an object of `FinPointed` from a finite type `X` and a distinguished basepoint. -/
abbrev of {X : Type v} [Finite X] (pt : X) : FinPointed.{v} := ⟨Pointed.of pt, inferInstance⟩

/-- Construct a morphism in `FinPointed` from a basepoint-preserving function. -/
@[expose] def homMk {X Y : FinPointed.{v}} (f : X.obj.X → Y.obj.X)
    (hf : f X.obj.point = Y.obj.point) : X ⟶ Y :=
  ObjectProperty.homMk ⟨f, hf⟩

/-- Extensionality for morphisms in `FinPointed` by pointwise evaluation. -/
@[ext] lemma hom_ext {X Y : FinPointed.{v}} {f g : X ⟶ Y}
    (h : ∀ x : X.obj.X, f.hom.toFun x = g.hom.toFun x) : f = g :=
  ObjectProperty.hom_ext _ (Pointed.Hom.ext (funext h))

@[simp, grind =] lemma homMk_hom_toFun {X Y : FinPointed.{v}} (f : X.obj.X → Y.obj.X)
    (hf : f X.obj.point = Y.obj.point) (x : X.obj.X) : (homMk f hf).hom.toFun x = f x := rfl

@[simp, grind =] lemma id_hom_toFun (X : FinPointed.{v}) (x : X.obj.X) :
    (𝟙 X : X ⟶ X).hom.toFun x = x := rfl

@[simp, grind =] lemma comp_hom_toFun {X Y Z : FinPointed.{v}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X.obj.X) : (f ≫ g).hom.toFun x = g.hom.toFun (f.hom.toFun x) := rfl

@[simp, grind =] lemma map_point {X Y : FinPointed.{v}} (f : X ⟶ Y) :
    f.hom.toFun X.obj.point = Y.obj.point := f.hom.map_point

/-- Construct an isomorphism in `FinPointed` from a basepoint-preserving bijection. -/
@[expose] def isoMk {X Y : FinPointed.{v}} (e : X.obj.X ≃ Y.obj.X)
    (he : e X.obj.point = Y.obj.point) : X ≅ Y :=
  ObjectProperty.isoMk _ (Pointed.Iso.mk e he)

@[simp] lemma isoMk_hom_hom_toFun {X Y : FinPointed.{v}} (e : X.obj.X ≃ Y.obj.X)
    (he : e X.obj.point = Y.obj.point) (x : X.obj.X) : (isoMk e he).hom.hom.toFun x = e x := rfl

@[simp] lemma isoMk_inv_hom_toFun {X Y : FinPointed.{v}} (e : X.obj.X ≃ Y.obj.X)
    (he : e X.obj.point = Y.obj.point) (y : Y.obj.X) :
    (isoMk e he).inv.hom.toFun y = e.symm y := rfl

/-- Underlying bijection of an isomorphism in `FinPointed`. -/
def isoToEquiv {X Y : FinPointed.{v}} (e : X ≅ Y) : X.obj.X ≃ Y.obj.X where
  toFun := e.hom.hom.toFun
  invFun := e.inv.hom.toFun
  left_inv x := congrArg (fun f : X ⟶ X ↦ f.hom.toFun x) e.hom_inv_id
  right_inv y := congrArg (fun f : Y ⟶ Y ↦ f.hom.toFun y) e.inv_hom_id

/-- Universe-lifting functor `FinPointed.{v} ⥤ FinPointed.{max v w}`. -/
@[expose] def uliftFunctor : FinPointed.{v} ⥤ FinPointed.{max v w} where
  obj X := of (X := ULift.{w, v} X.obj.X) (ULift.up.{w, v} X.obj.point)
  map f := homMk (fun x ↦ ULift.up (f.hom.toFun x.down)) (congrArg ULift.up f.hom.map_point)

@[simp] lemma uliftFunctor_map_hom_toFun {X Y : FinPointed.{v}} (f : X ⟶ Y)
    (x : ULift.{w, v} X.obj.X) :
    (uliftFunctor.{v, w}.map f).hom.toFun x = ULift.up (f.hom.toFun x.down) := rfl

/-- `FinPointed.uliftFunctor` is full and faithful. -/
def fullyFaithfulUliftFunctor : (uliftFunctor.{v, w}).FullyFaithful where
  preimage f := homMk (fun x ↦ (f.hom.toFun (ULift.up x)).down)
    (congrArg ULift.down f.hom.map_point)

instance : (uliftFunctor.{v, w}).Full := fullyFaithfulUliftFunctor.full

instance : (uliftFunctor.{v, w}).Faithful := fullyFaithfulUliftFunctor.faithful

instance : (uliftFunctor.{0, w}).EssSurj where
  mem_essImage T := by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin T.obj.X
    exact ⟨of (e T.obj.point), ⟨isoMk (Equiv.ulift.trans e.symm) (e.symm_apply_apply _)⟩⟩

instance : (uliftFunctor.{0, w}).IsEquivalence where

/-- The smash product $X \wedge Y$ on objects of `FinPointed`, realized on
$\mathrm{Option}((X \setminus \{*\}) \times (Y \setminus \{*\}))$ pointed at `none`. -/
abbrev smashObj (X Y : FinPointed.{v}) : FinPointed.{v} :=
  of (none : Option ({x : X.obj.X // x ≠ X.obj.point} × {y : Y.obj.X // y ≠ Y.obj.point}))

/-- Auxiliary pointwise map underlying `FinPointed.smashMap`. -/
noncomputable def smashMapFun {X₁ X₂ Y₁ Y₂ : FinPointed.{v}} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    (smashObj X₁ Y₁).obj.X → (smashObj X₂ Y₂).obj.X
  | none => none
  | some p =>
    @dite _ (f.hom.toFun p.1.1 = X₂.obj.point) (Classical.propDecidable _) (fun _ ↦ none) fun hx ↦
    @dite _ (g.hom.toFun p.2.1 = Y₂.obj.point) (Classical.propDecidable _) (fun _ ↦ none) fun hy ↦
    some (⟨f.hom.toFun p.1.1, hx⟩, ⟨g.hom.toFun p.2.1, hy⟩)

/-- Functorial smash product $f \wedge g : X_1 \wedge Y_1 \longrightarrow X_2 \wedge Y_2$ of
morphisms in `FinPointed`. -/
noncomputable def smashMap {X₁ X₂ Y₁ Y₂ : FinPointed.{v}} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    smashObj X₁ Y₁ ⟶ smashObj X₂ Y₂ := homMk (smashMapFun f g) rfl

@[simp] lemma smashMap_none {X₁ X₂ Y₁ Y₂ : FinPointed.{v}} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    (smashMap f g).hom.toFun none = none := by rfl

lemma smashMap_some_of_ne {X₁ X₂ Y₁ Y₂ : FinPointed.{v}} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂)
    {x : X₁.obj.X} (hx : x ≠ X₁.obj.point) {y : Y₁.obj.X} (hy : y ≠ Y₁.obj.point)
    {hx' : f.hom.toFun x ≠ X₂.obj.point} {hy' : g.hom.toFun y ≠ Y₂.obj.point} :
    (smashMap f g).hom.toFun (some (⟨x, hx⟩, ⟨y, hy⟩)) =
      some (⟨f.hom.toFun x, hx'⟩, ⟨g.hom.toFun y, hy'⟩) := by
  change smashMapFun f g (some (⟨x, hx⟩, ⟨y, hy⟩)) = _
  dsimp only [smashMapFun]; split_ifs <;> simp_all

@[simp] lemma smashMap_id (X Y : FinPointed.{v}) : smashMap (𝟙 X) (𝟙 Y) = 𝟙 (smashObj X Y) := by
  refine hom_ext fun z ↦ ?_
  rcases z with _ | ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · rfl
  · exact smashMap_some_of_ne (𝟙 X) (𝟙 Y) hx hy (hx' := hx) (hy' := hy)

@[simp] lemma smashMap_comp {X₁ X₂ X₃ Y₁ Y₂ Y₃ : FinPointed.{v}}
    (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) (g₁ : Y₁ ⟶ Y₂) (g₂ : Y₂ ⟶ Y₃) :
    smashMap (f₁ ≫ f₂) (g₁ ≫ g₂) = smashMap f₁ g₁ ≫ smashMap f₂ g₂ := by
  refine hom_ext fun z ↦ ?_
  rcases z with _ | ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · rfl
  · change smashMapFun (f₁ ≫ f₂) (g₁ ≫ g₂) (some (⟨x, hx⟩, ⟨y, hy⟩)) =
      smashMapFun f₂ g₂ (smashMapFun f₁ g₁ (some (⟨x, hx⟩, ⟨y, hy⟩)))
    dsimp only [smashMapFun]
    by_cases hf₁ : f₁.hom.toFun x = X₂.obj.point
    · have hf₁₂ : (f₁ ≫ f₂).hom.toFun x = X₃.obj.point := by simp [hf₁]
      rw [dite_eq_left hf₁, dite_eq_left hf₁₂]
    · by_cases hg₁ : g₁.hom.toFun y = Y₂.obj.point
      · have hg₁₂ : (g₁ ≫ g₂).hom.toFun y = Y₃.obj.point := by simp [hg₁]
        rw [dite_eq_right hf₁, dite_eq_left hg₁]
        by_cases hf₁₂ : (f₁ ≫ f₂).hom.toFun x = X₃.obj.point
        · rw [dite_eq_left hf₁₂]
        · rw [dite_eq_right hf₁₂, dite_eq_left hg₁₂]
      · rw [dite_eq_right hf₁, dite_eq_right hg₁]; rfl

/-- Functorial smash product $(X, Y) \mapsto X \wedge Y$ on `FinPointed`. -/
noncomputable def smash : FinPointed.{v} ⥤ FinPointed.{v} ⥤ FinPointed.{v} where
  obj X :=
    { obj := smashObj X, map g := smashMap (𝟙 X) g, map_id _ := smashMap_id X _,
      map_comp _ _ := by rw [← smashMap_comp, Category.id_comp] }
  map f :=
    { app Y := smashMap f (𝟙 Y)
      naturality _ _ g := by
        dsimp; rw [← smashMap_comp, ← smashMap_comp, Category.id_comp, Category.comp_id,
          Category.id_comp, Category.comp_id] }
  map_id X := by ext Y : 2; exact smashMap_id X Y
  map_comp f g := by ext Y : 2; dsimp; rw [← smashMap_comp, Category.id_comp]

end FinPointed

open scoped FinPointed

namespace SegalGammaOp

open _root_.SegalGammaOp

/-- Canonical full and faithful embedding $\Gamma^{\mathrm{op}} \hookrightarrow \mathsf{Fin}_*$. -/
@[expose] def toFinPointed : SegalGammaOp ⥤ FinPointed.{0} where
  obj X := FinPointed.of (0 : Fin (X.arity + 1))
  map f := FinPointed.homMk f (map_zero f)

@[simp] lemma toFinPointed_map_hom_toFun {X Y : SegalGammaOp} (f : X ⟶ Y)
    (i : Fin (X.arity + 1)) : (toFinPointed.map f).hom.toFun i = f i := rfl

/-- `SegalGammaOp.toFinPointed` is full and faithful. -/
def fullyFaithfulToFinPointed : toFinPointed.FullyFaithful where
  preimage g := homMk g.hom.toFun g.hom.map_point

instance : toFinPointed.Full := fullyFaithfulToFinPointed.full

instance : toFinPointed.Faithful := fullyFaithfulToFinPointed.faithful

/-- Arity of the canonical representative in $\Gamma^{\mathrm{op}}$ of `T : FinPointed.{0}`. -/
noncomputable def repArity (T : FinPointed.{0}) : ℕ :=
  (Finite.exists_equiv_fin {x : T.obj.X // x ≠ T.obj.point}).choose

/-- Pointed isomorphism from the canonical representative `mk (repArity T)` to `T`. -/
noncomputable def repIso (T : FinPointed.{0}) : toFinPointed.obj (mk (repArity T)) ≅ T :=
  let e₀ : {x : T.obj.X // x ≠ T.obj.point} ≃ Fin (repArity T) :=
    (Finite.exists_equiv_fin {x : T.obj.X // x ≠ T.obj.point}).choose_spec.some
  FinPointed.isoMk (pointedEquivFinSucc T.obj.point e₀).symm
    (pointedEquivFinSucc_symm_zero T.obj.point e₀)

instance : toFinPointed.EssSurj where mem_essImage T := ⟨mk (repArity T), ⟨repIso T⟩⟩

instance : toFinPointed.IsEquivalence where

/-- Equivalence of categories $\Gamma^{\mathrm{op}} \simeq \mathsf{Fin}_*$. -/
noncomputable def finPointedEquiv : SegalGammaOp ≌ FinPointed.{0} := toFinPointed.asEquivalence

/-- Universe-lifted embedding $\Gamma^{\mathrm{op}} \hookrightarrow \mathsf{Fin}_*^{\{w\}}$. -/
@[expose] def toFinPointedUlift : SegalGammaOp ⥤ FinPointed.{w} :=
  toFinPointed ⋙ FinPointed.uliftFunctor.{0, w}

instance : (toFinPointedUlift.{w}).Full :=
  inferInstanceAs ((toFinPointed ⋙ FinPointed.uliftFunctor.{0, w}).Full)

instance : (toFinPointedUlift.{w}).Faithful :=
  inferInstanceAs ((toFinPointed ⋙ FinPointed.uliftFunctor.{0, w}).Faithful)

instance : (toFinPointedUlift.{w}).IsEquivalence :=
  inferInstanceAs ((toFinPointed ⋙ FinPointed.uliftFunctor.{0, w}).IsEquivalence)

/-- Equivalence of categories $\Gamma^{\mathrm{op}} \simeq \mathsf{Fin}_*^{\{w\}}$ for any
universe `w`. -/
noncomputable def finPointedUliftEquiv : SegalGammaOp ≌ FinPointed.{w} :=
  (toFinPointedUlift.{w}).asEquivalence

/-- Equivalence between `Option (Fin k × Fin ℓ)` and `Fin (k * ℓ + 1)` identifying `none` with
`0` and `some (i, j)` with `smashPair i j`. -/
def optionProdEquivFinSucc (k ℓ : ℕ) : Option (Fin k × Fin ℓ) ≃ Fin (k * ℓ + 1) where
  toFun | none => 0 | some p => smashPair p.1 p.2
  invFun := Fin.cases none fun p ↦ some (finProdFinEquiv.symm p)
  left_inv
    | none => rfl
    | some p => by dsimp; rw [smashPair_def, Fin.cases_succ, finProdFinEquiv.symm_apply_apply]
  right_inv := Fin.cases rfl fun p ↦ by dsimp; rw [smashPair_def, finProdFinEquiv.apply_symm_apply]

/-- Canonical isomorphism identifying `FinPointed.smash` on objects from `SegalGammaOp` with
`SegalGammaOp.smash`. -/
noncomputable def toFinPointedSmashIso (X Y : SegalGammaOp) :
    (FinPointed.smash.obj (toFinPointed.obj X)).obj (toFinPointed.obj Y) ≅
      toFinPointed.obj (smash X Y) :=
  let e : (FinPointed.smashObj (toFinPointed.obj X) (toFinPointed.obj Y)).obj.X ≃
      Fin (X.arity * Y.arity + 1) :=
    (Equiv.optionCongr ((finSuccAboveEquiv (0 : Fin (X.arity + 1))).symm.prodCongr
      (finSuccAboveEquiv (0 : Fin (Y.arity + 1))).symm)).trans
      (optionProdEquivFinSucc X.arity Y.arity)
  FinPointed.isoMk e <| by change e none = (0 : Fin (X.arity * Y.arity + 1)); rfl

end SegalGammaOp

end FinPointedCategory

open scoped FinPointed

section LodayConstruction

universe u v w

/-- Fiber product `(lodayFiberProd φ a) j = ∏_{φ i = j} a i` multiplying the entries of `a` along
the fibers of `φ : T₁ → T₂` (returning `1` on empty fibers). -/
def lodayFiberProd {T₁ T₂ : Type*} [Fintype T₁] [DecidableEq T₂]
    {A : Type*} [CommMonoid A] (φ : T₁ → T₂) (a : T₁ → A) (j : T₂) : A :=
  ∏ i ∈ Finset.univ.filter (fun i ↦ φ i = j), a i

lemma lodayFiberProd_def {T₁ T₂ : Type*} [Fintype T₁] [DecidableEq T₂]
    {A : Type*} [CommMonoid A] (φ : T₁ → T₂) (a : T₁ → A) (j : T₂) :
    lodayFiberProd φ a j = ∏ i ∈ Finset.univ.filter (fun i ↦ φ i = j), a i := by rfl

@[simp] lemma lodayFiberProd_id {T : Type*} [Fintype T] [DecidableEq T]
    {A : Type*} [CommMonoid A] (a : T → A) (j : T) : lodayFiberProd id a j = a j := by
  rw [lodayFiberProd_def, Finset.prod_filter]; simp

lemma lodayFiberProd_comp {T₁ T₂ T₃ : Type*} [Fintype T₁] [Fintype T₂]
    [DecidableEq T₂] [DecidableEq T₃] {A : Type*} [CommMonoid A]
    (φ : T₁ → T₂) (ψ : T₂ → T₃) (a : T₁ → A) (m : T₃) :
    lodayFiberProd (ψ ∘ φ) a m = lodayFiberProd ψ (lodayFiberProd φ a) m := by
  simp only [lodayFiberProd_def]
  rw [Finset.prod_fiberwise_eq_prod_filter (s := Finset.univ)
    (t := Finset.univ.filter (fun j ↦ ψ j = m)) (g := φ) (f := a)]
  refine Finset.prod_congr (by ext i; simp) (fun _ _ ↦ rfl)

private lemma lodayFiberProd_update {T₁ T₂ : Type*} [Fintype T₁] [DecidableEq T₁]
    [DecidableEq T₂] {A : Type*} [CommMonoid A] (φ : T₁ → T₂) (a : T₁ → A) (i₀ : T₁) (z : A) :
    lodayFiberProd φ (Function.update a i₀ z) =
      Function.update (lodayFiberProd φ a) (φ i₀)
        (z * ∏ i ∈ (Finset.univ.filter (fun i ↦ φ i = φ i₀)).erase i₀, a i) := by
  funext j; by_cases hj : j = φ i₀
  · subst hj; rw [Function.update_self, lodayFiberProd_def]
    rw [← Finset.mul_prod_erase _ _ (by simp : i₀ ∈ Finset.univ.filter (fun i ↦ φ i = φ i₀)),
      Function.update_self]
    exact congrArg (z * ·) <| Finset.prod_congr rfl fun i hi ↦
      Function.update_of_ne (Finset.mem_erase.1 hi).1 z a
  · rw [Function.update_of_ne hj, lodayFiberProd_def, lodayFiberProd_def]
    exact Finset.prod_congr rfl fun i hi ↦ Function.update_of_ne
      (fun h ↦ hj (by subst h; exact (Finset.mem_filter.1 hi).2.symm)) z a

/-- The multilinear map sending `a : T₁ → A` to the pure tensor `⨂ₜ[k] j, ∏_{φ i = j} a i`. -/
def lodayMultilinearMap (k : Type u) (A : Type v) [CommSemiring k] [CommSemiring A] [Algebra k A]
    {T₁ T₂ : Type*} [Fintype T₁] [DecidableEq T₂] (φ : T₁ → T₂) :
    (T₁ → A) →ₘₗ[k] (⨂[k] (_ : T₂), A) where
  toFun a := PiTensorProduct.tprod k (lodayFiberProd φ a)
  map_update_add' a i₀ x y := by
    simp only [lodayFiberProd_update, add_mul]
    exact (PiTensorProduct.tprod k).map_update_add (lodayFiberProd φ a) (φ i₀) _ _
  map_update_smul' a i₀ r x := by
    simp only [lodayFiberProd_update, smul_mul_assoc]
    exact (PiTensorProduct.tprod k).map_update_smul (lodayFiberProd φ a) (φ i₀) r _

/-- The Loday functorial map $\mathcal{L}(A)(\varphi) : A^{\otimes T_1} \to_k A^{\otimes T_2}$
induced by a map $\varphi : T_1 \to T_2$ of finite sets via fiberwise multiplication. -/
noncomputable def lodayMap (k : Type u) (A : Type v) [CommSemiring k] [CommSemiring A]
    [Algebra k A] {T₁ T₂ : Type*} [Fintype T₁] [DecidableEq T₂] (φ : T₁ → T₂) :
    (⨂[k] (_ : T₁), A) →ₗ[k] (⨂[k] (_ : T₂), A) :=
  PiTensorProduct.lift (lodayMultilinearMap k A φ)

@[simp] lemma lodayMap_tprod (k : Type u) (A : Type v) [CommSemiring k] [CommSemiring A]
    [Algebra k A] {T₁ T₂ : Type*} [Fintype T₁] [DecidableEq T₂] (φ : T₁ → T₂) (a : T₁ → A) :
    lodayMap k A φ (PiTensorProduct.tprod k a) = PiTensorProduct.tprod k (lodayFiberProd φ a) :=
  PiTensorProduct.lift.tprod _

@[simp] lemma lodayMap_id (k : Type u) (A : Type v) [CommSemiring k] [CommSemiring A] [Algebra k A]
    (T : Type*) [Fintype T] [DecidableEq T] : lodayMap k A (id : T → T) = LinearMap.id := by
  apply PiTensorProduct.ext; ext a; dsimp; rw [lodayMap_tprod]
  exact congrArg (PiTensorProduct.tprod k) (funext (lodayFiberProd_id a))

lemma lodayMap_comp (k : Type u) (A : Type v) [CommSemiring k] [CommSemiring A] [Algebra k A]
    {T₁ T₂ T₃ : Type*} [Fintype T₁] [Fintype T₂] [DecidableEq T₂] [DecidableEq T₃]
    (φ : T₁ → T₂) (ψ : T₂ → T₃) :
    lodayMap k A (ψ ∘ φ) = lodayMap k A ψ ∘ₗ lodayMap k A φ := by
  apply PiTensorProduct.ext; ext a; dsimp; rw [lodayMap_tprod, lodayMap_tprod, lodayMap_tprod]
  exact congrArg (PiTensorProduct.tprod k) (funext (lodayFiberProd_comp φ ψ a))

lemma lodayMap_congr_inst (k : Type u) (A : Type v) [CommSemiring k] [CommSemiring A] [Algebra k A]
    {T₁ T₂ : Type*} (hT₁ : Fintype T₁) (hT₁' : Fintype T₁)
    (hT₂ : DecidableEq T₂) (hT₂' : DecidableEq T₂) (φ : T₁ → T₂) :
    @lodayMap k A _ _ _ T₁ T₂ hT₁ hT₂ φ = @lodayMap k A _ _ _ T₁ T₂ hT₁' hT₂' φ := by
  obtain rfl : hT₁ = hT₁' := Subsingleton.elim _ _
  obtain rfl : hT₂ = hT₂' := Subsingleton.elim _ _
  rfl

/-- Canonical splitting isomorphism
$\mathcal{L}(A)([n]) = A^{\otimes (n + 1)} \simeq_k A \otimes_k A^{\otimes n}$. -/
noncomputable def lodayFinSplitEquiv (k : Type u) (A : Type v) [CommSemiring k] [CommSemiring A]
    [Algebra k A] (n : ℕ) :
    (⨂[k] (_ : Fin (n + 1)), A) ≃ₗ[k] (A ⊗[k] (⨂[k] (_ : Fin n), A)) :=
  let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
    { toFun := Sum.elim (fun _ ↦ 0) Fin.succ, invFun := Fin.cases (Sum.inl 0) Sum.inr,
      left_inv
        | Sum.inl i => by rw [Subsingleton.elim i 0]; rfl
        | Sum.inr _ => rfl,
      right_inv := Fin.cases rfl fun _ ↦ rfl }
  ((PiTensorProduct.reindex k (fun _ ↦ A) e.symm).trans
    (PiTensorProduct.tmulEquiv k A).symm).trans
      (TensorProduct.congr (PiTensorProduct.subsingletonEquiv (0 : Fin 1)) (LinearEquiv.refl k _))

@[simp] lemma lodayFinSplitEquiv_tprod (k : Type u) (A : Type v) [CommSemiring k] [CommSemiring A]
    [Algebra k A] (n : ℕ) (a : Fin (n + 1) → A) :
    lodayFinSplitEquiv k A n (PiTensorProduct.tprod k a) =
      a 0 ⊗ₜ[k] PiTensorProduct.tprod k (fun i ↦ a i.succ) := by
  dsimp [lodayFinSplitEquiv]
  rw [PiTensorProduct.reindex_tprod, PiTensorProduct.tmulEquiv_symm_apply,
    TensorProduct.congr_tmul, PiTensorProduct.subsingletonEquiv_apply_tprod]; rfl

@[simp] lemma lodayFinSplitEquiv_symm_tmul_tprod (k : Type u) (A : Type v) [CommSemiring k]
    [CommSemiring A] [Algebra k A] (n : ℕ) (x : A) (a : Fin n → A) :
    (lodayFinSplitEquiv k A n).symm (x ⊗ₜ[k] PiTensorProduct.tprod k a) =
      PiTensorProduct.tprod k (Fin.cons x a) := by
  apply (lodayFinSplitEquiv k A n).injective
  simp only [LinearEquiv.apply_symm_apply, lodayFinSplitEquiv_tprod, Fin.cons_zero]; congr 1

end LodayConstruction

section LodayFunctors

universe u v w

/-- Pirashvili's Loday functor $\mathcal{L}(A) : \mathsf{Fin}_* \to \mathsf{Mod}_k$, sending a
finite pointed set $T$ to $A^{\otimes T}$ and a pointed map $\varphi : T_1 \to T_2$ to fiberwise
multiplication `lodayMap k A φ`. -/
@[expose]
noncomputable def lodayFunctor (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A] :
    FinPointed.{w} ⥤ ModuleCat.{max u v w} k where
  obj T := ModuleCat.of k (⨂[k] (_ : T.obj.X), A)
  map {T₁ T₂} f := ModuleCat.ofHom
    (@lodayMap k A _ _ _ T₁.obj.X T₂.obj.X (Fintype.ofFinite _) (Classical.decEq _) f.hom.toFun)
  map_id T := ModuleCat.hom_ext <| by
    rw [ModuleCat.hom_ofHom, ModuleCat.hom_id]
    exact @lodayMap_id k A _ _ _ T.obj.X (Fintype.ofFinite _) (Classical.decEq _)
  map_comp {T₁ T₂ T₃} f g := ModuleCat.hom_ext <| by
    rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
    exact @lodayMap_comp k A _ _ _ T₁.obj.X T₂.obj.X T₃.obj.X (Fintype.ofFinite _)
      (Fintype.ofFinite _) (Classical.decEq _) (Classical.decEq _) f.hom.toFun g.hom.toFun

lemma lodayFunctor_map_eq_lodayMap (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [Algebra k A] {T₁ T₂ : FinPointed.{w}} [Fintype T₁.obj.X] [DecidableEq T₂.obj.X]
    (f : T₁ ⟶ T₂) : ((lodayFunctor.{u, v, w} k A).map f).hom = lodayMap k A f.hom.toFun :=
  lodayMap_congr_inst k A _ _ _ _ _

@[simp] lemma lodayFunctor_map_tprod (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [Algebra k A] {T₁ T₂ : FinPointed.{w}} [Fintype T₁.obj.X] [DecidableEq T₂.obj.X]
    (f : T₁ ⟶ T₂) (a : T₁.obj.X → A) :
    (lodayFunctor.{u, v, w} k A).map f (PiTensorProduct.tprod k a) =
      PiTensorProduct.tprod k (lodayFiberProd f.hom.toFun a) :=
  (congrArg (fun φ ↦ φ (PiTensorProduct.tprod k a))
    (lodayFunctor_map_eq_lodayMap k A f)).trans (lodayMap_tprod k A f.hom.toFun a)

/-- Restriction of Pirashvili's Loday functor to Segal's skeletal category $\Gamma^{\mathrm{op}}$,
sending $[n]$ to $A^{\otimes (n + 1)}$. -/
@[expose] noncomputable def lodayGammaFunctor (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [Algebra k A] : SegalGammaOp ⥤ ModuleCat.{max u v} k :=
  SegalGammaOp.toFinPointed ⋙ lodayFunctor.{u, v, 0} k A

/-- Natural isomorphism identifying `lodayGammaFunctor` with the restriction of `lodayFunctor`
along `SegalGammaOp.toFinPointed`. -/
noncomputable def lodayGammaFunctorIso (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [Algebra k A] :
    lodayGammaFunctor k A ≅ SegalGammaOp.toFinPointed ⋙ lodayFunctor.{u, v, 0} k A := Iso.refl _

/-- Splitting isomorphism `(lodayGammaFunctor k A).obj (SegalGammaOp.mk n) ≅ A ⊗ A^{\otimes n}` in
`ModuleCat k`. -/
noncomputable def lodayGammaObjSplitIso (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [Algebra k A] (n : ℕ) :
    (lodayGammaFunctor k A).obj (SegalGammaOp.mk n) ≅
      ModuleCat.of k (A ⊗[k] (⨂[k] (_ : Fin n), A)) :=
  (lodayFinSplitEquiv k A n).toModuleIso

end LodayFunctors

section KanExtension

universe u v w

/-- Canonical terminal object in `CostructuredArrow SegalGammaOp.toFinPointed T`, induced by
`SegalGammaOp.repIso T : toFinPointed.obj (mk (repArity T)) ≅ T`. -/
noncomputable abbrev costructuredArrowTerminal (T : FinPointed.{0}) :
    CostructuredArrow SegalGammaOp.toFinPointed T :=
  CostructuredArrow.mk (SegalGammaOp.repIso T).hom

/-- `costructuredArrowTerminal T` is terminal in `CostructuredArrow SegalGammaOp.toFinPointed T`. -/
noncomputable def isTerminalCostructuredArrow (T : FinPointed.{0}) :
    IsTerminal (costructuredArrowTerminal T) :=
  IsTerminal.ofUniqueHom
    (fun s ↦ CostructuredArrow.homMk
      (SegalGammaOp.toFinPointed.preimage (s.hom ≫ (SegalGammaOp.repIso T).inv)) (by simp))
    (fun s m ↦ by
      apply CostructuredArrow.hom_ext; apply SegalGammaOp.toFinPointed.map_injective
      have hw : SegalGammaOp.toFinPointed.map m.left ≫ (SegalGammaOp.repIso T).hom = s.hom :=
        CostructuredArrow.w m
      change SegalGammaOp.toFinPointed.map m.left = SegalGammaOp.toFinPointed.map
        (SegalGammaOp.toFinPointed.preimage (s.hom ≫ (SegalGammaOp.repIso T).inv))
      rw [Functor.map_preimage, ← hw, Category.assoc, Iso.hom_inv_id, Category.comp_id])

instance hasPointwiseLeftKanExtension_lodayGammaFunctor (k : Type u) (A : Type v) [CommRing k]
    [CommRing A] [Algebra k A] :
    Functor.HasPointwiseLeftKanExtension SegalGammaOp.toFinPointed (lodayGammaFunctor k A) :=
  fun T ↦ ⟨_, Limits.colimitOfDiagramTerminal (isTerminalCostructuredArrow T) _⟩

/-- Pointwise left Kan extension $\mathrm{Lan}_{\Gamma^{\mathrm{op}} \hookrightarrow
\mathsf{Fin}_*} \mathcal{L}(A)|_{\Gamma^{\mathrm{op}}}$ realizing
$\varinjlim_{\Gamma \ni T' \to T} \mathcal{L}(A)(T')$. -/
@[expose]
noncomputable def lodayPointwiseKan (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [Algebra k A] : FinPointed.{0} ⥤ ModuleCat.{max u v} k :=
  Functor.pointwiseLeftKanExtension SegalGammaOp.toFinPointed (lodayGammaFunctor k A)

instance isLeftKanExtension_lodayPointwiseKan (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [Algebra k A] :
    (lodayPointwiseKan k A).IsLeftKanExtension
      (Functor.pointwiseLeftKanExtensionUnit SegalGammaOp.toFinPointed (lodayGammaFunctor k A)) :=
  inferInstanceAs ((Functor.pointwiseLeftKanExtension _ _).IsLeftKanExtension _)

/-- `lodayFunctor` equipped with the identity unit is a pointwise left Kan extension of
`lodayGammaFunctor` along `SegalGammaOp.toFinPointed`. -/
noncomputable def lodayFunctorIsPointwiseLeftKanExtension (k : Type u) (A : Type v) [CommRing k]
    [CommRing A] [Algebra k A] :
    (Functor.LeftExtension.mk (lodayFunctor.{u, v, 0} k A)
      (𝟙 (lodayGammaFunctor k A))).IsPointwiseLeftKanExtension := fun T ↦ by
  let ht := isTerminalCostructuredArrow T
  let D := CostructuredArrow.proj SegalGammaOp.toFinPointed T ⋙ lodayGammaFunctor k A
  refine IsColimit.ofIsoColimit (Limits.colimitOfDiagramTerminal ht D)
    (Cocone.ext ((lodayFunctor.{u, v, 0} k A).mapIso (SegalGammaOp.repIso T)) fun g ↦ ?_)
  have hw := congrArg (lodayFunctor.{u, v, 0} k A).map (CostructuredArrow.w (ht.from g))
  rw [Functor.map_comp] at hw; simpa [D, lodayGammaFunctor] using hw

instance isLeftKanExtension_lodayFunctor (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [Algebra k A] :
    (lodayFunctor.{u, v, 0} k A).IsLeftKanExtension (𝟙 (lodayGammaFunctor k A)) :=
  (lodayFunctorIsPointwiseLeftKanExtension k A).isLeftKanExtension

/-- Canonical natural isomorphism between the pointwise left Kan extension
$\varinjlim_{\Gamma \ni T' \to T} \mathcal{L}(A)(T')$ and $\mathcal{L}(A)$ on $\mathsf{Fin}_*$. -/
noncomputable def lodayPointwiseKanIso (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [Algebra k A] : lodayPointwiseKan k A ≅ lodayFunctor.{u, v, 0} k A :=
  Functor.leftKanExtensionUnique (lodayPointwiseKan k A)
    (Functor.pointwiseLeftKanExtensionUnit SegalGammaOp.toFinPointed (lodayGammaFunctor k A))
    (lodayFunctor.{u, v, 0} k A) (𝟙 (lodayGammaFunctor k A))

/-- Unique extension of a natural transformation $\eta : \mathcal{L}(A)|_{\Gamma^{\mathrm{op}}}
\Longrightarrow \mathcal{L}(A)|_{\Gamma^{\mathrm{op}}}$ to $\mathsf{Fin}_*$ via the left Kan
extension universal property. -/
noncomputable def lodayNatTransExtend {k : Type u} {A : Type v} [CommRing k] [CommRing A]
    [Algebra k A] (η : lodayGammaFunctor k A ⟶ lodayGammaFunctor k A) :
    lodayFunctor.{u, v, 0} k A ⟶ lodayFunctor.{u, v, 0} k A :=
  Functor.descOfIsLeftKanExtension (lodayFunctor.{u, v, 0} k A)
    (𝟙 (lodayGammaFunctor k A)) (lodayFunctor.{u, v, 0} k A) η

@[simp] lemma whiskerLeft_lodayNatTransExtend {k : Type u} {A : Type v} [CommRing k] [CommRing A]
    [Algebra k A] (η : lodayGammaFunctor k A ⟶ lodayGammaFunctor k A) :
    Functor.whiskerLeft SegalGammaOp.toFinPointed (lodayNatTransExtend η) = η :=
  NatTrans.ext <| funext fun X ↦ by
    simpa [lodayNatTransExtend, lodayGammaFunctor] using congr_app
      (Functor.descOfIsLeftKanExtension_fac (lodayFunctor.{u, v, 0} k A)
        (𝟙 (lodayGammaFunctor k A)) (lodayFunctor.{u, v, 0} k A) η) X

/-- Uniqueness of extensions of natural transformations from $\Gamma^{\mathrm{op}}$ to
$\mathsf{Fin}_*$: any two natural transformations `lodayFunctor k A ⟶ F` agreeing after
restriction along `SegalGammaOp.toFinPointed` are equal. -/
theorem natTrans_ext_of_toFinPointed {k : Type u} {A : Type v} [CommRing k] [CommRing A]
    [Algebra k A] {F : FinPointed.{0} ⥤ ModuleCat.{max u v} k}
    {η₁ η₂ : lodayFunctor.{u, v, 0} k A ⟶ F}
    (h : Functor.whiskerLeft SegalGammaOp.toFinPointed η₁ =
      Functor.whiskerLeft SegalGammaOp.toFinPointed η₂) : η₁ = η₂ :=
  Functor.hom_ext_of_isLeftKanExtension (lodayFunctor.{u, v, 0} k A)
    (𝟙 (lodayGammaFunctor k A)) η₁ η₂ <|
    NatTrans.ext <| funext fun X ↦ by simpa [lodayGammaFunctor] using congr_app h X

/-- Compatibility of `lodayFunctor` with universe lifting on `FinPointed` and `ModuleCat`. -/
noncomputable def lodayFunctorUliftIso (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [Algebra k A] :
    FinPointed.uliftFunctor.{0, w} ⋙ lodayFunctor.{u, v, w} k A ≅
      lodayFunctor.{u, v, 0} k A ⋙ ModuleCat.uliftFunctor.{w, max u v} k :=
  NatIso.ofComponents
    (fun _ ↦ ((PiTensorProduct.reindex k (fun _ ↦ A) Equiv.ulift).trans
      ULift.moduleEquiv.{u, max u v, w}.symm).toModuleIso)
    fun {T₁ T₂} f ↦ ModuleCat.hom_ext <| by
      let _ := Fintype.ofFinite (ULift.{w, 0} T₁.obj.X); let _ := Fintype.ofFinite T₁.obj.X
      let _ := Classical.decEq (ULift.{w, 0} T₂.obj.X); let _ := Classical.decEq T₂.obj.X
      apply PiTensorProduct.ext; apply MultilinearMap.ext
      intro (a : ULift.{w, 0} T₁.obj.X → A)
      change ULift.up ((PiTensorProduct.reindex k (fun _ ↦ A) Equiv.ulift)
          (lodayMap k A (fun x : ULift.{w, 0} T₁.obj.X ↦ ULift.up (f.hom.toFun x.down))
            (PiTensorProduct.tprod k a))) =
        ULift.up (lodayMap k A f.hom.toFun
          ((PiTensorProduct.reindex k (fun _ ↦ A) Equiv.ulift) (PiTensorProduct.tprod k a)))
      rw [lodayMap_tprod, PiTensorProduct.reindex_tprod, PiTensorProduct.reindex_tprod,
        lodayMap_tprod]
      congr 2; funext j; rw [lodayFiberProd_def, lodayFiberProd_def]
      exact Finset.prod_bij (fun x _ ↦ x.down)
        (fun x hx ↦ by simpa using congrArg ULift.down (Finset.mem_filter.1 hx).2)
        (fun _ _ _ _ h ↦ ULift.ext h)
        (fun i hi ↦ ⟨ULift.up i,
          by simpa using congrArg ULift.up.{w, 0} (Finset.mem_filter.1 hi).2, rfl⟩)
        (fun _ _ ↦ rfl)

/-- General uniqueness of natural transformations on `FinPointed.{w}` determined by their
restriction along `SegalGammaOp.toFinPointedUlift`. -/
theorem natTrans_ext_of_toFinPointedUlift {C : Type*} [Category* C]
    {F G : FinPointed.{w} ⥤ C} {η₁ η₂ : F ⟶ G}
    (h : Functor.whiskerLeft SegalGammaOp.toFinPointedUlift η₁ =
      Functor.whiskerLeft SegalGammaOp.toFinPointedUlift η₂) : η₁ = η₂ := by
  ext T
  let E := SegalGammaOp.finPointedUliftEquiv.{w}
  have e : SegalGammaOp.toFinPointedUlift.{w}.obj (E.inverse.obj T) ≅ T := E.counitIso.app T
  have happ : η₁.app (SegalGammaOp.toFinPointedUlift.{w}.obj (E.inverse.obj T)) =
      η₂.app (SegalGammaOp.toFinPointedUlift.{w}.obj (E.inverse.obj T)) :=
    congr_app h (E.inverse.obj T)
  have hred : ∀ (η : F ⟶ G), η.app T = F.map e.inv ≫ η.app _ ≫ G.map e.hom := fun η ↦ by
    rw [← Category.assoc, η.naturality, Category.assoc, ← G.map_comp, e.inv_hom_id, G.map_id,
      Category.comp_id]
  rw [hred η₁, happ, ← hred η₂]

/-- Universe-lifted extension of an endomorphism `η : lodayGammaFunctor k A ⟶ lodayGammaFunctor k A`
to `lodayFunctor.{u, v, w} k A` for an arbitrary universe `w`. -/
noncomputable def lodayNatTransExtendUlift {k : Type u} {A : Type v} [CommRing k] [CommRing A]
    [Algebra k A] (η : lodayGammaFunctor k A ⟶ lodayGammaFunctor k A) :
    lodayFunctor.{u, v, w} k A ⟶ lodayFunctor.{u, v, w} k A :=
  let E := (FinPointed.uliftFunctor.{0, w}).asEquivalence
  let F := lodayFunctor.{u, v, w} k A
  let θ : E.functor ⋙ F ⟶ E.functor ⋙ F :=
    (lodayFunctorUliftIso k A).hom ≫
      Functor.whiskerRight (lodayNatTransExtend η) (ModuleCat.uliftFunctor.{w, max u v} k) ≫
      (lodayFunctorUliftIso k A).inv
  (Functor.leftUnitor F).inv ≫ Functor.whiskerRight E.counitIso.inv F ≫
    (Functor.associator E.inverse E.functor F).hom ≫ Functor.whiskerLeft E.inverse θ ≫
    (Functor.associator E.inverse E.functor F).inv ≫ Functor.whiskerRight E.counitIso.hom F ≫
    (Functor.leftUnitor F).hom

lemma whiskerLeft_lodayNatTransExtendUlift {k : Type u} {A : Type v} [CommRing k] [CommRing A]
    [Algebra k A] (η : lodayGammaFunctor k A ⟶ lodayGammaFunctor k A) (X : SegalGammaOp) :
    (lodayNatTransExtendUlift.{u, v, w} η).app (SegalGammaOp.toFinPointedUlift.obj X) =
      (lodayFunctorUliftIso k A).hom.app (SegalGammaOp.toFinPointed.obj X) ≫
        (ModuleCat.uliftFunctor.{w, max u v} k).map (η.app X) ≫
        (lodayFunctorUliftIso k A).inv.app (SegalGammaOp.toFinPointed.obj X) := by
  let E := (FinPointed.uliftFunctor.{0, w}).asEquivalence
  let F := lodayFunctor.{u, v, w} k A
  let θ : E.functor ⋙ F ⟶ E.functor ⋙ F :=
    (lodayFunctorUliftIso k A).hom ≫
      Functor.whiskerRight (lodayNatTransExtend η) (ModuleCat.uliftFunctor.{w, max u v} k) ≫
      (lodayFunctorUliftIso k A).inv
  let T₀ := SegalGammaOp.toFinPointed.obj X
  have hunit : E.counitIso.inv.app (E.functor.obj T₀) = E.functor.map (E.unitIso.hom.app T₀) := by
    have h1 := congrArg (· ≫ E.counitIso.inv.app (E.functor.obj T₀)) (E.functor_unitIso_comp T₀)
    rw [Category.assoc, E.counitIso.hom_inv_id_app] at h1
    exact (Category.id_comp _).symm.trans (h1.symm.trans (Category.comp_id _))
  have hnat : F.map (E.functor.map (E.unitIso.hom.app T₀)) ≫
        θ.app (E.inverse.obj (E.functor.obj T₀)) =
      θ.app T₀ ≫ F.map (E.functor.map (E.unitIso.hom.app T₀)) := θ.naturality (E.unitIso.hom.app T₀)
  have hsimp : (lodayNatTransExtendUlift.{u, v, w} η).app (E.functor.obj T₀) =
      F.map (E.counitIso.inv.app (E.functor.obj T₀)) ≫ θ.app (E.inverse.obj (E.functor.obj T₀)) ≫
        F.map (E.counitIso.hom.app (E.functor.obj T₀)) := by
    dsimp only [lodayNatTransExtendUlift, NatTrans.comp_app, Functor.leftUnitor_inv_app,
      Functor.leftUnitor_hom_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app]
    rw [Category.id_comp, Category.id_comp, Category.id_comp]; congr 2
  change (lodayNatTransExtendUlift.{u, v, w} η).app (E.functor.obj T₀) = _
  rw [hsimp, hunit, ← Category.assoc, hnat, Category.assoc, ← F.map_comp,
    E.functor_unitIso_comp, F.map_id]
  dsimp only [Functor.comp_obj]; rw [Category.comp_id]
  have happ := congr_app (whiskerLeft_lodayNatTransExtend η) X
  dsimp only [θ, NatTrans.comp_app, Functor.whiskerRight_app]
  congr 2; exact congrArg (ModuleCat.uliftFunctor.{w, max u v} k).map happ

end KanExtension

section HigherOrderHochschild

universe u v w

/-- Higher-order Loday simplicial $k$-module $\mathcal{L}^Y(A) = \mathcal{L}(A) \circ Y$
associated to a commutative $k$-algebra $A$ and a pointed simplicial finite set
`Y : SimplicialObject FinPointed.{w}`. -/
noncomputable abbrev lodaySimplicial (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [Algebra k A] (Y : SimplicialObject FinPointed.{w}) :
    SimplicialObject (ModuleCat.{max u v w} k) := Y ⋙ lodayFunctor.{u, v, w} k A

lemma lodaySimplicial_δ_tprod (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [Algebra k A] (Y : SimplicialObject FinPointed.{w}) {n : ℕ}
    [Fintype (Y _⦋n + 1⦌).obj.X] [DecidableEq (Y _⦋n⦌).obj.X]
    (i : Fin (n + 2)) (a : (Y _⦋n + 1⦌).obj.X → A) :
    (lodaySimplicial k A Y).δ i (PiTensorProduct.tprod k a) =
      PiTensorProduct.tprod k (lodayFiberProd (Y.δ i).hom.toFun a) :=
  lodayFunctor_map_tprod k A (Y.δ i) a

lemma lodaySimplicial_σ_tprod (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [Algebra k A] (Y : SimplicialObject FinPointed.{w}) {n : ℕ}
    [Fintype (Y _⦋n⦌).obj.X] [DecidableEq (Y _⦋n + 1⦌).obj.X]
    (i : Fin (n + 1)) (a : (Y _⦋n⦌).obj.X → A) :
    (lodaySimplicial k A Y).σ i (PiTensorProduct.tprod k a) =
      PiTensorProduct.tprod k (lodayFiberProd (Y.σ i).hom.toFun a) :=
  lodayFunctor_map_tprod k A (Y.σ i) a

/-- Higher-order Hochschild chain complex $\mathrm{CH}_*(A; Y)$, defined as the alternating
face-map chain complex of the simplicial $k$-module $\mathcal{L}^Y(A)$. -/
noncomputable abbrev higherOrderHochschildComplex (k : Type u) (A : Type v) [CommRing k]
    [CommRing A] [Algebra k A] (Y : SimplicialObject FinPointed.{w}) :
    ChainComplex (ModuleCat.{max u v w} k) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj (lodaySimplicial k A Y)

/-- Higher-order Hochschild homology $\mathrm{HOH}_n(A; Y) = H_n(\mathrm{CH}_*(A; Y))$. -/
noncomputable def higherOrderHochschildHomology (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [Algebra k A] (Y : SimplicialObject FinPointed.{w}) (n : ℕ) : ModuleCat.{max u v w} k :=
  (higherOrderHochschildComplex k A Y).homology n

/-- Functorial chain map $\mathrm{CH}_*(A; Y_1) \longrightarrow \mathrm{CH}_*(A; Y_2)$ induced by
a morphism of pointed simplicial finite sets $f : Y_1 \longrightarrow Y_2$. -/
noncomputable def higherOrderHochschildComplexMap (k : Type u) (A : Type v) [CommRing k]
    [CommRing A] [Algebra k A] {Y₁ Y₂ : SimplicialObject FinPointed.{w}} (f : Y₁ ⟶ Y₂) :
    higherOrderHochschildComplex k A Y₁ ⟶ higherOrderHochschildComplex k A Y₂ :=
  (AlgebraicTopology.alternatingFaceMapComplex _).map
    (Functor.whiskerRight f (lodayFunctor.{u, v, w} k A))

/-- Functorial homology map $\mathrm{HOH}_n(A; Y_1) \longrightarrow \mathrm{HOH}_n(A; Y_2)$
induced by $f : Y_1 \longrightarrow Y_2$. -/
noncomputable def higherOrderHochschildHomologyMap (k : Type u) (A : Type v) [CommRing k]
    [CommRing A] [Algebra k A] {Y₁ Y₂ : SimplicialObject FinPointed.{w}} (f : Y₁ ⟶ Y₂) (n : ℕ) :
    higherOrderHochschildHomology k A Y₁ n ⟶ higherOrderHochschildHomology k A Y₂ n :=
  HomologicalComplex.homologyMap (higherOrderHochschildComplexMap k A f) n

end HigherOrderHochschild

section SimplicialCircleAndSpheres

universe u v

/-- Equivalence relation on $\mathrm{Hom}_\Delta(X, [1])$ identifying the two constant maps,
whose quotient realizes the simplicial circle $S^1 = \Delta^1 / \partial\Delta^1$. -/
@[expose]
def circleSetoid (X : SimplexCategory) : Setoid (X ⟶ ⦋1⦌) where
  r f g := f = g ∨ (f.toOrderHom 0 = f.toOrderHom (Fin.last X.len) ∧
    g.toOrderHom 0 = g.toOrderHom (Fin.last X.len))
  iseqv := ⟨fun _ ↦ Or.inl rfl,
    fun | Or.inl h => Or.inl h.symm | Or.inr ⟨h₁, h₂⟩ => Or.inr ⟨h₂, h₁⟩,
    fun | Or.inl h₁, h₂ => h₁ ▸ h₂ | h₁, Or.inl h₂ => h₂ ▸ h₁
        | Or.inr ⟨h₁, _⟩, Or.inr ⟨_, h₂⟩ => Or.inr ⟨h₁, h₂⟩⟩

lemma circleSetoid_map {X Y : SimplexCategory} (g : X ⟶ Y) {f₁ f₂ : Y ⟶ ⦋1⦌}
    (h : (circleSetoid Y).r f₁ f₂) : (circleSetoid X).r (g ≫ f₁) (g ≫ f₂) := by
  rcases h with rfl | ⟨h₁, h₂⟩
  · exact Or.inl rfl
  · have pull : ∀ (f : Y ⟶ ⦋1⦌), f.toOrderHom 0 = f.toOrderHom (Fin.last Y.len) →
        (g ≫ f).toOrderHom 0 = (g ≫ f).toOrderHom (Fin.last X.len) := fun f hf ↦
      le_antisymm (f.toOrderHom.monotone (g.toOrderHom.monotone (Fin.zero_le _)))
        ((f.toOrderHom.monotone (Fin.le_last _)).trans
          (hf.symm.trans_le (f.toOrderHom.monotone (Fin.zero_le _))))
    exact Or.inr ⟨pull f₁ h₁, pull f₂ h₂⟩

/-- The canonical simplicial circle $S^1 = \Delta^1 / \partial\Delta^1$ as an object of
`SimplicialObject FinPointed.{0}`. In degree $n$, $S^1_n$ has $n + 1$ elements with the collapsed
boundary $\partial\Delta^1$ as basepoint. -/
@[expose]
def simplicialCircle : SimplicialObject FinPointed.{0} where
  obj X :=
    let _ : Finite (X.unop ⟶ ⦋1⦌) :=
      Finite.of_equiv (Fin (X.unop.len + 2)) SimplexCategory.toMk₁Equiv
    FinPointed.of (Quotient.mk (circleSetoid X.unop)
      (SimplexCategory.toMk₁ (0 : Fin (X.unop.len + 2))))
  map {X Y} g := FinPointed.homMk
    (Quotient.lift (fun f ↦ Quotient.mk (circleSetoid Y.unop) (g.unop ≫ f))
      fun _ _ h ↦ Quotient.sound (circleSetoid_map g.unop h))
    (Quotient.sound (Or.inr ⟨by simp [SimplexCategory.toMk₁], by simp [SimplexCategory.toMk₁]⟩))
  map_id X := FinPointed.hom_ext fun q ↦ Quotient.inductionOn q fun f ↦
    congrArg (Quotient.mk _) (Category.id_comp f)
  map_comp g₁ g₂ := FinPointed.hom_ext fun q ↦ Quotient.inductionOn q fun f ↦
    congrArg (Quotient.mk _) (Category.assoc g₂.unop g₁.unop f)

/-- Map from $\mathrm{Fin}(n + 1)$ to $S^1_n$ sending $0$ to the collapsed boundary and
$k + 1$ ($0 \le k < n$) to the cut `toMk₁ (k + 1)`. -/
def circleIndexToQuot (n : ℕ) : Fin (n + 1) → (simplicialCircle _⦋n⦌).obj.X :=
  Fin.cases (Quotient.mk (circleSetoid ⦋n⦌) (SimplexCategory.toMk₁ 0))
    fun k ↦ Quotient.mk (circleSetoid ⦋n⦌) (SimplexCategory.toMk₁ k.succ.castSucc)

/-- Collapse map `Fin (n + 2) → Fin (n + 1)` identifying `0` and `Fin.last (n + 1)` with `0`
and `k.succ.castSucc` with `k.succ`. -/
def circleCollapse (n : ℕ) (i : Fin (n + 2)) : Fin (n + 1) :=
  Fin.lastCases (0 : Fin (n + 1)) (Fin.cases (0 : Fin (n + 1)) Fin.succ) i

@[simp] lemma circleCollapse_zero (n : ℕ) : circleCollapse n 0 = 0 := by
  change Fin.lastCases (motive := fun _ ↦ Fin (n + 1)) 0
    (Fin.cases (motive := fun _ ↦ Fin (n + 1)) 0 Fin.succ) (0 : Fin (n + 1)).castSucc = 0
  rw [Fin.lastCases_castSucc, Fin.cases_zero]

@[simp] lemma circleCollapse_last (n : ℕ) : circleCollapse n (Fin.last (n + 1)) = 0 := by
  simp [circleCollapse]

@[simp] lemma circleCollapse_castSucc_succ (n : ℕ) (k : Fin n) :
    circleCollapse n k.castSucc.succ = k.succ := by
  rw [← Fin.castSucc_succ]
  change Fin.lastCases (motive := fun _ ↦ Fin (n + 1)) 0
    (Fin.cases (motive := fun _ ↦ Fin (n + 1)) 0 Fin.succ) k.succ.castSucc = k.succ
  rw [Fin.lastCases_castSucc, Fin.cases_succ]

lemma circleCollapse_succ_castSucc (n : ℕ) (k : Fin n) :
    circleCollapse n k.succ.castSucc = k.succ := by
  simpa only [Fin.castSucc_succ] using circleCollapse_castSucc_succ n k

/-- Inverse map $S^1_n \to \mathrm{Fin}(n + 1)$ sending the collapsed boundary to $0$. -/
noncomputable def circleQuotToIndex (n : ℕ) : (simplicialCircle _⦋n⦌).obj.X → Fin (n + 1) :=
  Quotient.lift (fun f ↦ circleCollapse n (SimplexCategory.toMk₁Equiv.symm f)) fun f₁ f₂ h ↦ by
    rcases h with rfl | ⟨h₁, h₂⟩
    · rfl
    · have hzero : ∀ f : ⦋n⦌ ⟶ ⦋1⦌, f.toOrderHom 0 = f.toOrderHom (Fin.last n) →
          circleCollapse n (SimplexCategory.toMk₁Equiv.symm f) = 0 := fun f hf ↦ by
        obtain ⟨i, rfl⟩ := SimplexCategory.toMk₁_surjective f
        rw [show SimplexCategory.toMk₁Equiv.symm (SimplexCategory.toMk₁ i) = i from
          SimplexCategory.toMk₁Equiv.symm_apply_apply i]
        induction i using Fin.lastCases with
        | last => simp
        | cast j =>
          induction j using Fin.cases with
          | zero => simp
          | succ k =>
            exfalso
            have h0 : (SimplexCategory.toMk₁ k.succ.castSucc).toOrderHom 0 = 0 := by
              simp [SimplexCategory.toMk₁]
            have hL : (SimplexCategory.toMk₁ k.succ.castSucc).toOrderHom (Fin.last n) = 1 := by
              change (if (Fin.last n).castSucc < k.succ.castSucc then (0 : Fin 2) else 1) = 1
              exact ite_eq_right_iff.2 fun hlt ↦ absurd hlt (not_lt.2 (by simp [Fin.le_def]))
            rw [h0, hL] at hf; exact Fin.zero_ne_one hf
      exact (hzero f₁ h₁).trans (hzero f₂ h₂).symm

lemma circleQuotToIndex_toMk₁ (n : ℕ) (i : Fin (n + 2)) :
    circleQuotToIndex n (Quotient.mk (circleSetoid ⦋n⦌) (SimplexCategory.toMk₁ i)) =
      circleCollapse n i := by
  dsimp [circleQuotToIndex]
  rw [show SimplexCategory.toMk₁Equiv.symm (SimplexCategory.toMk₁ i) = i from
    SimplexCategory.toMk₁Equiv.symm_apply_apply i]

/-- Explicit pointed bijection $S^1_n \cong \mathrm{Fin}(n + 1)$ identifying the collapsed
boundary with $0$ and the $k$-th nondegenerate cut ($1 \le k \le n$) with $k$. -/
noncomputable def simplicialCircleObjIso (n : ℕ) :
    simplicialCircle _⦋n⦌ ≅ FinPointed.of (0 : Fin (n + 1)) :=
  FinPointed.isoMk
    { toFun := circleQuotToIndex n
      invFun := circleIndexToQuot n
      left_inv := fun q ↦ Quotient.inductionOn q fun f ↦ by
        obtain ⟨i, rfl⟩ := SimplexCategory.toMk₁_surjective f
        change circleIndexToQuot n
          (circleQuotToIndex n (Quotient.mk (circleSetoid ⦋n⦌) (SimplexCategory.toMk₁ i))) = _
        rw [circleQuotToIndex_toMk₁]
        induction i using Fin.lastCases with
        | last =>
          rw [circleCollapse_last]
          exact Quotient.sound (Or.inr
            ⟨by simp [SimplexCategory.toMk₁], by simp [SimplexCategory.toMk₁]⟩)
        | cast j =>
          induction j using Fin.cases with
          | zero => rw [show (0 : Fin (n + 1)).castSucc = 0 from rfl, circleCollapse_zero]; rfl
          | succ k => rw [circleCollapse_succ_castSucc]; rfl
      right_inv := Fin.cases
        ((circleQuotToIndex_toMk₁ n 0).trans (circleCollapse_zero n))
        fun k ↦ (circleQuotToIndex_toMk₁ n k.succ.castSucc).trans
          (circleCollapse_succ_castSucc n k) }
    ((circleQuotToIndex_toMk₁ n 0).trans (circleCollapse_zero n))

/-- Explicit formula for the $i$-th face map of $S^1$ transported to $\mathrm{Fin}(n + 2) \to
\mathrm{Fin}(n + 1)$: for $i \le n$ it merges $i$ and $i + 1$, while for $i = n + 1$ it merges
$n + 1$ with $0$. -/
def circleFaceFun (n : ℕ) (i : Fin (n + 2)) (m : Fin (n + 2)) : Fin (n + 1) :=
  Fin.lastCases (Fin.lastCases (0 : Fin (n + 1)) id m)
    (fun q ↦ if h : m ≤ q.castSucc then Fin.castLT m (lt_of_le_of_lt h q.isLt)
      else m.pred (Fin.ne_zero_of_lt (not_le.1 h))) i

private lemma simplicialCircle_δ_conj (n : ℕ) (i : Fin (n + 2)) (m : Fin (n + 2)) :
    ((simplicialCircleObjIso (n + 1)).inv ≫ simplicialCircle.δ i ≫
      (simplicialCircleObjIso n).hom).hom.toFun m = circleFaceFun n i m := by
  have eval_δ : ∀ (idx : Fin (n + 3)),
      circleQuotToIndex n ((simplicialCircle.δ i).hom.toFun
        (Quotient.mk (circleSetoid ⦋n + 1⦌) (SimplexCategory.toMk₁ idx))) =
      if h : idx ≤ i.castSucc then
        circleCollapse n (idx.castPred (Fin.ne_last_of_lt (lt_of_le_of_lt h i.castSucc_lt_succ)))
      else circleCollapse n (idx.pred (Fin.ne_zero_of_lt (not_le.1 h))) := fun idx ↦ by
    change circleQuotToIndex n
      (Quotient.mk (circleSetoid ⦋n⦌) (SimplexCategory.δ i ≫ SimplexCategory.toMk₁ idx)) = _
    split_ifs with h
    · rw [SimplexCategory.δ_comp_toMk₁_of_le idx i h, circleQuotToIndex_toMk₁]
    · rw [SimplexCategory.δ_comp_toMk₁_of_lt idx i (not_le.1 h), circleQuotToIndex_toMk₁]
  have hval : ∀ (j : Fin (n + 2)), (circleCollapse n j).1 = if j.1 = n + 1 then 0 else j.1 := by
    intro j; induction j using Fin.lastCases with
    | last => simp
    | cast t =>
      induction t using Fin.cases with
      | zero => simp
      | succ k => rw [circleCollapse_succ_castSucc]; simp [show k.1 ≠ n by have := k.isLt; omega]
  induction m using Fin.cases with
  | zero =>
    change circleQuotToIndex n ((simplicialCircle.δ i).hom.toFun
      (Quotient.mk (circleSetoid ⦋n + 1⦌) (SimplexCategory.toMk₁ 0))) = _
    rw [eval_δ, dite_eq_left (Fin.zero_le _), show (0 : Fin (n + 3)).castPred _ = 0 from rfl,
      circleCollapse_zero]
    induction i using Fin.lastCases with
    | last =>
      rw [circleFaceFun, Fin.lastCases_last, show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc
        from rfl, Fin.lastCases_castSucc]; rfl
    | cast q => simp [circleFaceFun]
  | succ r =>
    change circleQuotToIndex n ((simplicialCircle.δ i).hom.toFun
      (Quotient.mk (circleSetoid ⦋n + 1⦌) (SimplexCategory.toMk₁ r.succ.castSucc))) = _
    rw [eval_δ]; apply Fin.ext
    induction i using Fin.lastCases with
    | last =>
      have hle : (r.succ.castSucc : Fin (n + 3)) ≤ (Fin.last (n + 1)).castSucc := by
        simp [Fin.le_def]; have := r.isLt; omega
      rw [dite_eq_left hle, hval]
      induction r using Fin.lastCases with
      | last => simp [circleFaceFun]
      | cast t =>
        have hrhs : circleFaceFun n (Fin.last (n + 1)) t.castSucc.succ = t.succ := by
          rw [circleFaceFun, Fin.lastCases_last, show t.castSucc.succ = t.succ.castSucc from
            (Fin.succ_castSucc t).symm, Fin.lastCases_castSucc]; rfl
        rw [hrhs]; simp [show t.1 ≠ n by have := t.isLt; omega]
    | cast q =>
      simp only [circleFaceFun, Fin.lastCases_castSucc]
      split_ifs with h1 h2 h2
      · rw [hval]; have := q.isLt; have : r.1 + 1 ≤ q.1 := h2; simp; omega
      · exact absurd (Fin.castSucc_le_castSucc_iff.1 h1) h2
      · exact absurd (Fin.castSucc_le_castSucc_iff.2 h2) h1
      · rw [hval]; have : q.1 < r.1 + 1 := not_le.1 h2; have := r.isLt; simp; omega

/-- Identification of the Loday fiber product of a simplicial-circle face map with
`TauCeti.hochschildFace` for any commutative monoid $A$. -/
lemma lodayFiberProd_simplicialCircle_δ {A : Type v} [CommMonoid A] (n : ℕ)
    (i : Fin (n + 2)) (a : Fin (n + 2) → A) :
    lodayFiberProd ((simplicialCircleObjIso (n + 1)).inv ≫ simplicialCircle.δ i ≫
      (simplicialCircleObjIso n).hom).hom.toFun a = TauCeti.hochschildFace i a := by
  rw [show ((simplicialCircleObjIso (n + 1)).inv ≫ simplicialCircle.δ i ≫
      (simplicialCircleObjIso n).hom).hom.toFun = circleFaceFun n i from
    funext (simplicialCircle_δ_conj n i)]
  funext k; rw [lodayFiberProd_def]
  induction i using Fin.lastCases with
  | last =>
    rw [TauCeti.hochschildFace_last]
    induction k using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      have hfilt : Finset.univ.filter
          (fun m : Fin (n + 2) ↦ circleFaceFun n (Fin.last (n + 1)) m = 0) =
          {0, Fin.last (n + 1)} := by
        ext m; simp only [circleFaceFun, Fin.lastCases_last, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton]
        induction m using Fin.lastCases with
        | last => simp
        | cast j =>
          simp only [Fin.lastCases_castSucc, id_eq, Fin.castSucc_ne_last, or_false]
          exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      rw [hfilt, Finset.prod_pair (fun h ↦ by have := congrArg Fin.val h; simp at this), mul_comm]
    | succ r =>
      rw [Fin.cons_succ]
      have hfilt : Finset.univ.filter
          (fun m : Fin (n + 2) ↦ circleFaceFun n (Fin.last (n + 1)) m = r.succ) =
          {r.succ.castSucc} := by
        ext m; simp only [circleFaceFun, Fin.lastCases_last, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_singleton]
        induction m using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last, Fin.ext_iff, Fin.val_zero, Fin.val_succ, Fin.val_last,
            Fin.val_castSucc]; have := r.isLt; omega
        | cast j =>
          simp only [Fin.lastCases_castSucc, id_eq]
          exact ⟨fun h ↦ congrArg Fin.castSucc h, fun h ↦ Fin.castSucc_inj.1 h⟩
      rw [hfilt, Finset.prod_singleton]; rfl
  | cast q =>
    rw [TauCeti.hochschildFace_castSucc, Fin.contractNth]
    have hval : ∀ m : Fin (n + 2), (circleFaceFun n q.castSucc m).1 =
        if m.1 ≤ q.1 then m.1 else m.1 - 1 := fun m ↦ by
      simp only [circleFaceFun, Fin.lastCases_castSucc]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1 h2
      · exact absurd h2 h1
      · simp
    split_ifs with hlt heq
    · have hfilt : Finset.univ.filter (fun m : Fin (n + 2) ↦ circleFaceFun n q.castSucc m = k) =
          {k.castSucc} := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, hval, Fin.val_castSucc]
        have : k.1 < q.1 := hlt; split_ifs <;> omega
      rw [hfilt, Finset.prod_singleton]
    · obtain rfl : k = q := Fin.ext heq
      have hfilt : Finset.univ.filter (fun m : Fin (n + 2) ↦ circleFaceFun n k.castSucc m = k) =
          {k.castSucc, k.succ} := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, hval, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> omega
      rw [hfilt, Finset.prod_pair (ne_of_lt (Fin.castSucc_lt_succ (i := k)))]
    · have hgt : q.1 < k.1 := by have : q.1 ≤ k.1 := not_lt.1 hlt; have : k.1 ≠ q.1 := heq; omega
      have hfilt : Finset.univ.filter (fun m : Fin (n + 2) ↦ circleFaceFun n q.castSucc m = k) =
          {k.succ} := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, hval, Fin.val_succ]
        split_ifs <;> omega
      rw [hfilt, Finset.prod_singleton]

/-- Module isomorphism identifying the degree-$n$ Loday module $\mathcal{L}^{S^1}(A)_n$ with the
classical degree-$n$ Hochschild chain module `TauCeti.hochschildChains k A n`. -/
noncomputable def lodaySimplicialCircleObjIso (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [Algebra k A] (n : ℕ) :
    (lodaySimplicial k A simplicialCircle) _⦋n⦌ ≅
      ModuleCat.of k (TauCeti.hochschildChains k A n) :=
  (lodayFunctor.{u, v, 0} k A).mapIso (simplicialCircleObjIso n)

/-- Under `lodaySimplicialCircleObjIso`, the $i$-th face map of $\mathcal{L}^{S^1}(A)$ equals
`TauCeti.hochschildChainFace`. -/
theorem lodaySimplicialCircle_δ_eq_hochschildChainFace (k : Type u) (A : Type v) [CommRing k]
    [CommRing A] [Algebra k A] (n : ℕ) (i : Fin (n + 2)) :
    ((lodaySimplicialCircleObjIso k A (n + 1)).inv ≫
      (lodaySimplicial k A simplicialCircle).δ i ≫
      (lodaySimplicialCircleObjIso k A n).hom).hom =
      TauCeti.hochschildChainFace k A n i := by
  let f : FinPointed.of (0 : Fin (n + 2)) ⟶ FinPointed.of (0 : Fin (n + 1)) :=
    (simplicialCircleObjIso (n + 1)).inv ≫ simplicialCircle.δ i ≫ (simplicialCircleObjIso n).hom
  have hcomp : (lodaySimplicialCircleObjIso k A (n + 1)).inv ≫
      (lodaySimplicial k A simplicialCircle).δ i ≫
      (lodaySimplicialCircleObjIso k A n).hom = (lodayFunctor.{u, v, 0} k A).map f := by
    dsimp only [f, lodaySimplicialCircleObjIso, lodaySimplicial, SimplicialObject.δ]
    rw [Functor.mapIso_inv, Functor.mapIso_hom, Functor.comp_map, Functor.map_comp,
      Functor.map_comp]; rfl
  apply PiTensorProduct.ext; ext a
  have h1 := congrArg (fun φ ↦ φ.hom (PiTensorProduct.tprod k a)) hcomp
  have h2 : ((lodayFunctor.{u, v, 0} k A).map f).hom (PiTensorProduct.tprod k a) =
      PiTensorProduct.tprod k (lodayFiberProd f.hom.toFun a) := lodayFunctor_map_tprod k A f a
  exact (h1.trans h2).trans
    ((congrArg (PiTensorProduct.tprod k) (lodayFiberProd_simplicialCircle_δ n i a)).trans
      (TauCeti.hochschildChainFace_tprod k A i a).symm)

/-- Under `lodaySimplicialCircleObjIso`, the alternating face-map differential of
$\mathrm{CH}_*(A; S^1)$ equals the classical Hochschild boundary `TauCeti.hochschildBoundary`. -/
theorem lodaySimplicialCircle_alternatingDiff_eq_hochschildBoundary (k : Type u) (A : Type v)
    [CommRing k] [CommRing A] [Algebra k A] (n : ℕ) :
    ((lodaySimplicialCircleObjIso k A (n + 1)).inv ≫
      (higherOrderHochschildComplex k A simplicialCircle).d (n + 1) n ≫
      (lodaySimplicialCircleObjIso k A n).hom).hom =
      TauCeti.hochschildBoundary k A n := by
  let C := lodaySimplicial k A simplicialCircle
  have hd : (higherOrderHochschildComplex k A simplicialCircle).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • C.δ i := by simp [C]
  have hsum : (lodaySimplicialCircleObjIso k A (n + 1)).inv ≫
        (higherOrderHochschildComplex k A simplicialCircle).d (n + 1) n ≫
        (lodaySimplicialCircleObjIso k A n).hom =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        ((lodaySimplicialCircleObjIso k A (n + 1)).inv ≫ C.δ i ≫
          (lodaySimplicialCircleObjIso k A n).hom) := by
    rw [hd, Preadditive.sum_comp, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  rw [hsum]; apply PiTensorProduct.ext; ext a
  simp only [LinearMap.compMultilinearMap_apply, ModuleCat.hom_sum, LinearMap.sum_apply,
    ModuleCat.hom_zsmul, TauCeti.hochschildBoundary_tprod]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lodaySimplicialCircle_δ_eq_hochschildChainFace]
  change ((-1 : ℤ) ^ (i : ℕ)) • (TauCeti.hochschildChainFace k A n i (PiTensorProduct.tprod k a)) =
    _
  rw [TauCeti.hochschildChainFace_tprod]

/-- Classical Hochschild chain complex built from `TauCeti.hochschildChains` and
`TauCeti.hochschildBoundary` as a `ChainComplex (ModuleCat k) ℕ`. -/
@[expose]
noncomputable def hochschildChainComplex (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [Algebra k A] : ChainComplex (ModuleCat.{max u v} k) ℕ :=
  ChainComplex.of
    (fun n ↦ ModuleCat.of k (TauCeti.hochschildChains k A n))
    (fun n ↦ ModuleCat.ofHom (TauCeti.hochschildBoundary k A n))
    fun n ↦ ModuleCat.hom_ext (TauCeti.hochschildBoundary_comp_hochschildBoundary k A n)

/-- Explicit isomorphism of chain complexes
$\mathrm{CH}_*(A; S^1) \cong C_*(A)$ identifying the higher-order Hochschild complex of the
simplicial circle with the classical Hochschild chain complex. -/
noncomputable def higherOrderHochschildComplexCircleIso (k : Type u) (A : Type v) [CommRing k]
    [CommRing A] [Algebra k A] :
    higherOrderHochschildComplex k A simplicialCircle ≅ hochschildChainComplex k A :=
  HomologicalComplex.Hom.isoOfComponents (lodaySimplicialCircleObjIso k A) fun i j hij ↦ by
    obtain rfl : i = j + 1 := (by simpa [ComplexShape.down_Rel] using hij : j + 1 = i).symm
    have hcat : (lodaySimplicialCircleObjIso k A (j + 1)).inv ≫
          (higherOrderHochschildComplex k A simplicialCircle).d (j + 1) j ≫
          (lodaySimplicialCircleObjIso k A j).hom =
        (hochschildChainComplex k A).d (j + 1) j := ModuleCat.hom_ext <| by
      rw [lodaySimplicialCircle_alternatingDiff_eq_hochschildBoundary k A j]
      dsimp [hochschildChainComplex]; rw [ChainComplex.of_d]; rfl
    have hmul := congrArg ((lodaySimplicialCircleObjIso k A (j + 1)).hom ≫ ·) hcat
    rw [Iso.hom_inv_id_assoc] at hmul; exact hmul.symm

/-- Auxiliary homology identification for a short-complex slice of `hochschildChainComplex`. -/
noncomputable def hochschildShortComplexIso (k : Type u) (A : Type v) [CommRing k]
    [CommRing A] [Algebra k A] (n m : ℕ)
    (hprev : (ComplexShape.down ℕ).prev n = n + 1) (hnext : (ComplexShape.down ℕ).next n = m)
    (hker : LinearMap.ker ((hochschildChainComplex k A).sc' (n + 1) n m).g.hom =
      TauCeti.hochschildCycles k A n) :
    (hochschildChainComplex k A).homology n ≅ ModuleCat.of k (TauCeti.hochschildHomology k A n) :=
  let K := hochschildChainComplex k A
  let S := K.sc' (n + 1) n m
  let eK : LinearMap.ker S.g.hom ≃ₗ[k] TauCeti.hochschildCycles k A n := LinearEquiv.ofEq _ _ hker
  have hf : ∀ y : TauCeti.hochschildChains k A (n + 1),
      S.f y = TauCeti.hochschildBoundary k A n y := fun y ↦ by
    have heq : S.f = ModuleCat.ofHom (TauCeti.hochschildBoundary k A n) := by
      change K.d (n + 1) n = _; dsimp [K, hochschildChainComplex]; exact ChainComplex.of_d _ _ n
    exact congrArg (fun φ ↦ φ y) heq
  have hmap : (LinearMap.range S.moduleCatToCycles).map eK.toLinearMap =
      TauCeti.hochschildBoundaries k A n := by
    ext ⟨z, hz⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, TauCeti.mem_hochschildBoundaries_iff]
    exact ⟨fun ⟨⟨_, _⟩, ⟨y, hy⟩, hxy⟩ ↦ ⟨y, (hf y).symm.trans
        ((congrArg Subtype.val hy).trans (congrArg Subtype.val hxy))⟩,
      fun ⟨y, hy⟩ ↦ ⟨⟨z, hker.symm ▸ hz⟩, ⟨y, Subtype.ext ((hf y).trans hy)⟩, Subtype.ext rfl⟩⟩
  K.homologyIsoSc' (n + 1) n m hprev hnext ≪≫
    S.moduleCatHomologyIso ≪≫ (Submodule.Quotient.equiv _ _ eK hmap).toModuleIso

/-- Identification of the categorical homology `(hochschildChainComplex k A).homology n` with
`TauCeti.hochschildHomology k A n`. -/
noncomputable def hochschildChainComplexHomologyIso (k : Type u) (A : Type v) [CommRing k]
    [CommRing A] [Algebra k A] : (n : ℕ) →
    (hochschildChainComplex k A).homology n ≅ ModuleCat.of k (TauCeti.hochschildHomology k A n)
  | 0 =>
    hochschildShortComplexIso k A 0 0
      ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl))
      ((ComplexShape.down ℕ).next_eq_self' 0 fun _ hm ↦ by simp [ComplexShape.down_Rel] at hm)
      (by
        have hg0 : ((hochschildChainComplex k A).sc' 1 0 0).g = 0 := by
          change (hochschildChainComplex k A).d 0 0 = 0
          dsimp [hochschildChainComplex]; exact ChainComplex.of_d_ne _ _ (by simp)
        rw [hg0, ModuleCat.hom_zero, LinearMap.ker_zero, TauCeti.hochschildCycles_zero]; rfl)
  | m + 1 =>
    hochschildShortComplexIso k A (m + 1) m
      ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (m + 2) (m + 1) from rfl))
      ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl))
      (by
        have hg : ((hochschildChainComplex k A).sc' (m + 2) (m + 1) m).g =
            ModuleCat.ofHom (TauCeti.hochschildBoundary k A m) := by
          change (hochschildChainComplex k A).d (m + 1) m = _
          dsimp [hochschildChainComplex]; exact ChainComplex.of_d _ _ m
        ext x
        change ((hochschildChainComplex k A).sc' (m + 2) (m + 1) m).g x = 0 ↔
          x ∈ TauCeti.hochschildCycles k A (m + 1)
        rw [congrArg (fun φ ↦ φ x) hg, TauCeti.hochschildCycles_succ]; rfl)

/-- Explicit isomorphism identifying the higher-order Hochschild homology of the simplicial circle
$S^1$ with classical Hochschild homology `TauCeti.hochschildHomology`:
$$\mathrm{HOH}_n(A; S^1) \cong \mathrm{HH}_n(A).$$ -/
noncomputable def higherOrderHochschildHomologyCircleIso (k : Type u) (A : Type v) [CommRing k]
    [CommRing A] [Algebra k A] (n : ℕ) :
    higherOrderHochschildHomology k A simplicialCircle n ≅
      ModuleCat.of k (TauCeti.hochschildHomology k A n) :=
  HomologicalComplex.homologyMapIso (higherOrderHochschildComplexCircleIso k A) n ≪≫
    hochschildChainComplexHomologyIso k A n

/-- Degreewise smash product $X \wedge Y$ of pointed simplicial finite sets. -/
noncomputable def simplicialSmash (X Y : SimplicialObject FinPointed.{v}) :
    SimplicialObject FinPointed.{v} where
  obj n := FinPointed.smashObj (X.obj n) (Y.obj n)
  map f := FinPointed.smashMap (X.map f) (Y.map f)
  map_id n := by rw [X.map_id, Y.map_id, FinPointed.smashMap_id]
  map_comp f g := by rw [X.map_comp, Y.map_comp, FinPointed.smashMap_comp]

/-- Canonical simplicial $p$-sphere $S^p$ in `SimplicialObject FinPointed.{0}`:
$S^0$ is the constant pointed $2$-element simplicial set $\{0, 1\}$, $S^1 = \Delta^1 /
\partial\Delta^1$ is `simplicialCircle`, and $S^{p+1} = S^p \wedge S^1$. -/
noncomputable def simplicialSphere : ℕ → SimplicialObject FinPointed.{0}
  | 0 => (SimplicialObject.const FinPointed.{0}).obj (FinPointed.of (0 : Fin 2))
  | 1 => simplicialCircle
  | p + 2 => simplicialSmash (simplicialSphere (p + 1)) simplicialCircle

@[simp] lemma simplicialSphere_zero :
    simplicialSphere 0 =
      (SimplicialObject.const FinPointed.{0}).obj (FinPointed.of (0 : Fin 2)) := by rfl

@[simp] lemma simplicialSphere_one : simplicialSphere 1 = simplicialCircle := by rfl

@[simp] lemma simplicialSphere_succ_succ (p : ℕ) :
    simplicialSphere (p + 2) = simplicialSmash (simplicialSphere (p + 1)) simplicialCircle := by rfl

end SimplicialCircleAndSpheres

section NonVacuityWitnesses

universe u v

/-- In degree $n \ge 1$, the simplicial circle $S^1_n$ has at least two distinct points. -/
theorem simplicialCircle_nontrivial (n : ℕ) (hn : 1 ≤ n) :
    Nontrivial (simplicialCircle _⦋n⦌).obj.X := by
  have : Nontrivial (Fin (n + 1)) := ⟨⟨0, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  exact (FinPointed.isoToEquiv (simplicialCircleObjIso n)).nontrivial

/-- In degree $0$, the simplicial circle $S^1_0$ is a single basepoint. -/
theorem simplicialCircle_zero_subsingleton : Subsingleton (simplicialCircle _⦋0⦌).obj.X :=
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  (FinPointed.isoToEquiv (simplicialCircleObjIso 0)).subsingleton

/-- For a commutative ring $A$, the degree-$0$ Hochschild boundary $b_0 : A \otimes_k A \to A$
vanishes identically since $a_0 a_1 - a_1 a_0 = 0$. -/
theorem hochschildBoundary_zero_eq_zero_of_commRing (k : Type u) (A : Type v) [CommRing k]
    [CommRing A] [Algebra k A] : TauCeti.hochschildBoundary k A 0 = 0 := by
  apply PiTensorProduct.ext; ext a; dsimp
  rw [TauCeti.hochschildBoundary_tprod, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, neg_smul, one_smul, ← sub_eq_add_neg,
    zero_apply]
  rw [sub_eq_zero]; congr 1; funext i
  rw [show i = 0 from Fin.ext (by have := i.isLt; omega),
    show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, TauCeti.hochschildFace_castSucc,
    show (1 : Fin 2) = Fin.last 1 from rfl, TauCeti.hochschildFace_last]
  simp only [Fin.contractNth, Fin.cons_zero, Fin.val_zero, lt_self_iff_false, ↓reduceIte,
    Fin.castSucc_zero, Fin.succ_zero_eq_one]
  exact mul_comm (a 0) (a 1)

/-- Canonical $k$-linear isomorphism $\mathrm{HOH}_0(A; S^1) \simeq_k A$ for any commutative
$k$-algebra $A$. -/
noncomputable def higherOrderHochschildHomologyCircleZeroEquiv (k : Type u) (A : Type v)
    [CommRing k] [CommRing A] [Algebra k A] :
    (higherOrderHochschildHomology k A simplicialCircle 0) ≃ₗ[k] A :=
  have hbot : TauCeti.hochschildBoundaries k A 0 = ⊥ := by
    ext ⟨z, hz⟩
    simp [TauCeti.mem_hochschildBoundaries_iff, hochschildBoundary_zero_eq_zero_of_commRing,
      Subtype.ext_iff, eq_comm]
  (higherOrderHochschildHomologyCircleIso k A 0).toLinearEquiv.trans
    ((Submodule.quotEquivOfEqBot _ hbot).trans
      ((LinearEquiv.ofEq _ _ (TauCeti.hochschildCycles_zero k A)).trans
        ((Submodule.topEquiv).trans (PiTensorProduct.subsingletonEquiv (0 : Fin 1)))))

/-- Non-vacuity witness: for any nontrivial commutative $k$-algebra $A$,
$\mathrm{HOH}_0(A; S^1)$ is nontrivial. -/
theorem higherOrderHochschildHomology_circle_zero_nontrivial (k : Type u) (A : Type v)
    [CommRing k] [CommRing A] [Algebra k A] [Nontrivial A] :
    Nontrivial (higherOrderHochschildHomology k A simplicialCircle 0) :=
  (higherOrderHochschildHomologyCircleZeroEquiv k A).toEquiv.nontrivial

/-- Non-tautology witness for $S^0$: the degree-$1$ to degree-$0$ differential of
$\mathrm{CH}_*(A; S^0)$ vanishes because both face maps of the constant simplicial set $S^0$ are
the identity. -/
theorem higherOrderHochschildComplex_sphere_zero_d_one_zero (k : Type u) (A : Type v) [CommRing k]
    [CommRing A] [Algebra k A] :
    (higherOrderHochschildComplex k A (simplicialSphere 0)).d 1 0 = 0 := by
  let C := lodaySimplicial k A (simplicialSphere 0)
  have hd : (higherOrderHochschildComplex k A (simplicialSphere 0)).d 1 0 =
      ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • C.δ i :=
    AlgebraicTopology.alternatingFaceMapComplex_obj_d C 0
  rw [hd, Fin.sum_univ_two, show C.δ (0 : Fin 2) = C.δ 1 from rfl, Fin.val_zero, pow_zero,
    Fin.val_one, pow_one, one_zsmul, neg_one_zsmul, add_neg_cancel]

end NonVacuityWitnesses

end PaperLib.HigherOrderHochschild
