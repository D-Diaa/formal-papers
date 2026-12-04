module

public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber

import PaperLib.CategoryTheory.Linear.ScalarEndomorphism
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.RepresentationTheory.Quiver.Kronecker.A2.Basic

/-!
# Exceptional Objects and Exceptional Pairs in Linear Abelian Categories

In a `k`-linear abelian category `C` admitting `Ext` groups (`HasExt.{w} C`), an object `E : C` is
*exceptional* over `k` (`PaperLib.CategoryTheory.Abelian.IsExceptionalObject`) if `c ↦ c • 𝟙 E`
from `k` to `E ⟶ E` is bijective and `Ext.{w} E E i` vanishes for `i ≥ 1`. An ordered pair
`(E, F)` is an *exceptional pair* (`PaperLib.CategoryTheory.Abelian.IsExceptionalPair`) if `E` and
`F` are exceptional and `Ext.{w} F E i` vanishes for `i ≥ 0`, and *strongly exceptional*
(`PaperLib.CategoryTheory.Abelian.IsStronglyExceptionalPair`) if moreover `Ext.{w} E F i` vanishes
for `i ≥ 1`. Building on `PaperLib.CategoryTheory.Linear.ScalarEndomorphism` and
`TauCeti.Algebra.Homology.Ext.Basic`, we establish scalar endomorphism equivalences, rank and
morphism obstructions, isomorphism invariance, division-ring criteria, and module-category
witnesses. All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.CategoryTheory.Abelian.IsExceptionalObject`: predicate asserting that `c ↦ c • 𝟙 E` is
  bijective and `Ext.{w} E E i = 0` for all `i ≥ 1`.
* `PaperLib.CategoryTheory.Abelian.IsExceptionalPair`: predicate asserting that `E` and `F` are
  exceptional and `Ext.{w} F E i = 0` for all `i : ℕ`.
* `PaperLib.CategoryTheory.Abelian.IsStronglyExceptionalPair`: predicate asserting that `(E, F)` is
  an exceptional pair and `Ext.{w} E F i = 0` for all `i ≥ 1`.
* `PaperLib.CategoryTheory.Abelian.IsExceptionalObject.scalarLinearEquiv`: canonical `k`-linear
  equivalence `k ≃ₗ[k] (E ⟶ E)` for an exceptional object `E`.
* `PaperLib.CategoryTheory.Abelian.IsExceptionalObject.scalarEndAlgEquiv`: canonical `k`-algebra
  equivalence `End E ≃ₐ[k] k` over a commutative ring `k`.
* `PaperLib.ModuleCat.prodFstIdeal`, `PaperLib.ModuleCat.prodSndIdeal`,
  `PaperLib.ModuleCat.prodFstIdealEndLinearEquiv`,
  `PaperLib.ModuleCat.prodSndIdealEndLinearEquiv`: factor ideals `k × {0}` and `{0} × k` in
  `ModuleCat.{u} (k × k)` together with their constructive endomorphism `k`-linear equivalences.

## Main results

* `PaperLib.CategoryTheory.Abelian.isExceptionalObject_of_projective`,
  `PaperLib.CategoryTheory.Abelian.isStronglyExceptionalPair_of_projective`: projective criteria
  for exceptional objects and strongly exceptional pairs.
* `PaperLib.CategoryTheory.Abelian.IsExceptionalObject.rank_end_eq_one`,
  `PaperLib.CategoryTheory.Abelian.IsExceptionalObject.finrank_end_eq_one`,
  `PaperLib.CategoryTheory.Abelian.IsExceptionalObject.scalarEndAlgEquiv_apply`,
  `PaperLib.CategoryTheory.Abelian.IsExceptionalObject.id_ne_zero`,
  `PaperLib.CategoryTheory.Abelian.not_isExceptionalPair_self`,
  `PaperLib.CategoryTheory.Abelian.IsExceptionalPair.hom_eq_zero`,
  `PaperLib.CategoryTheory.Abelian.IsExceptionalPair.isEmpty_iso`: scalar evaluation, rank,
  non-vanishing, and reverse-morphism obstructions.
* `PaperLib.CategoryTheory.Iso.isExceptionalObject_iff`,
  `PaperLib.CategoryTheory.Iso.isExceptionalPair_iff`,
  `PaperLib.CategoryTheory.Iso.isStronglyExceptionalPair_iff`: isomorphism invariance.
* `PaperLib.CategoryTheory.Abelian.isExceptionalObject_iff_finrank_eq_one`,
  `PaperLib.CategoryTheory.Abelian.isExceptionalObject_iff_id_ne_zero_and_finrank_eq_one`,
  `PaperLib.CategoryTheory.Abelian.isExceptionalObject_iff_id_ne_zero_and_rank_eq_one`:
  division-ring criteria.
* `PaperLib.ModuleCat.isExceptionalObject_self`,
  `PaperLib.ModuleCat.not_isExceptionalObject_prod_self`,
  `PaperLib.ModuleCat.isStronglyExceptionalPair_prodFstIdeal_prodSndIdeal`,
  `PaperLib.ModuleCat.exists_isExceptionalPair_and_not_isStronglyExceptionalPair`: concrete
  module-category examples and the `A₂` quiver path-algebra separation witness.

## References

* [A. I. Bondal and M. Van den Bergh, *Generators and representability of functors in commutative
  and noncommutative geometry*][bondal_vandenbergh_2003] (2003), Moscow Mathematical Journal 3(1),
  1--36, 258, doi:10.17323/1609-4514-2003-3-1-1-36.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Springer Berlin
  Heidelberg, doi:10.1007/3-540-27950-4.

## Tags

exceptional object, exceptional pair, strongly exceptional pair, linear abelian category, Ext
-/

public section

namespace PaperLib

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits

namespace CategoryTheory

universe w t v u

namespace Abelian

open _root_.CategoryTheory.Abelian

section RingDefs

variable (k : Type t) [Ring k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C]

/-- An object `E : C` is *exceptional* over `k` if `c ↦ c • 𝟙 E` from `k` to `E ⟶ E` is bijective
and `Ext.{w} E E i` vanishes for all `i ≥ 1`. -/
def IsExceptionalObject (E : C) : Prop :=
  Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) ∧
    ∀ i : ℕ, 1 ≤ i → ∀ x : Ext.{w} E E i, x = 0

/-- Characterization of `PaperLib.CategoryTheory.Abelian.IsExceptionalObject` by bijectivity of
scalar endomorphisms and vanishing of higher self-`Ext` groups. -/
@[grind =]
theorem isExceptionalObject_iff {E : C} :
    IsExceptionalObject.{w} k E ↔ Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) ∧
      ∀ i : ℕ, 1 ≤ i → ∀ x : Ext.{w} E E i, x = 0 := Iff.rfl

/-- An ordered pair `(E, F)` is an *exceptional pair* over `k` if `E` and `F` are exceptional over
`k` and `Ext.{w} F E i` vanishes for all `i : ℕ` (including degree `0`). -/
def IsExceptionalPair (E F : C) : Prop :=
  IsExceptionalObject.{w} k E ∧ IsExceptionalObject.{w} k F ∧
    ∀ (i : ℕ) (x : Ext.{w} F E i), x = 0

/-- Characterization of `PaperLib.CategoryTheory.Abelian.IsExceptionalPair`. -/
@[grind =]
theorem isExceptionalPair_iff {E F : C} :
    IsExceptionalPair.{w} k E F ↔ IsExceptionalObject.{w} k E ∧ IsExceptionalObject.{w} k F ∧
      ∀ (i : ℕ) (x : Ext.{w} F E i), x = 0 := Iff.rfl

/-- An ordered pair `(E, F)` is *strongly exceptional* over `k` if `(E, F)` is an exceptional pair
over `k` and `Ext.{w} E F i` vanishes for all `i ≥ 1`. -/
def IsStronglyExceptionalPair (E F : C) : Prop :=
  IsExceptionalPair.{w} k E F ∧ ∀ i : ℕ, 1 ≤ i → ∀ x : Ext.{w} E F i, x = 0

/-- Characterization of `PaperLib.CategoryTheory.Abelian.IsStronglyExceptionalPair`. -/
@[grind =]
theorem isStronglyExceptionalPair_iff {E F : C} :
    IsStronglyExceptionalPair.{w} k E F ↔
      IsExceptionalPair.{w} k E F ∧ ∀ i : ℕ, 1 ≤ i → ∀ x : Ext.{w} E F i, x = 0 := Iff.rfl

/-- Any projective object `E` with bijective `c ↦ c • 𝟙 E` is exceptional over `k`. -/
theorem isExceptionalObject_of_projective {E : C} [Projective E]
    (hbij : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E))) :
    IsExceptionalObject.{w} k E :=
  ⟨hbij, fun i hi x ↦ by cases i with | zero => lia | succ _ => exact Ext.eq_zero_of_projective x⟩

/-- Two projective objects `E` and `F` with bijective scalar endomorphism maps and no nonzero
reverse morphisms `F ⟶ E` form a strongly exceptional pair over `k`. -/
theorem isStronglyExceptionalPair_of_projective {E F : C} [Projective E] [Projective F]
    (hE : Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)))
    (hF : Function.Bijective (LinearMap.toSpanSingleton k (F ⟶ F) (𝟙 F)))
    (hFE : ∀ f : F ⟶ E, f = 0) : IsStronglyExceptionalPair.{w} k E F := by
  refine ⟨⟨isExceptionalObject_of_projective k hE, isExceptionalObject_of_projective k hF,
    fun i x ↦ ?_⟩, fun i hi x ↦ ?_⟩
  · cases i with
    | zero => apply Ext.addEquiv₀.injective; rw [map_zero]; exact hFE _
    | succ _ => exact Ext.eq_zero_of_projective x
  · cases i with | zero => lia | succ _ => exact Ext.eq_zero_of_projective x

end RingDefs

section Projections

variable {k : Type t} [Ring k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C] {E F : C}

/-- The scalar endomorphism map `c ↦ c • 𝟙 E` of an exceptional object `E` is bijective. -/
theorem IsExceptionalObject.bijective_toSpanSingleton_id (hE : IsExceptionalObject.{w} k E) :
    Function.Bijective (LinearMap.toSpanSingleton k (E ⟶ E) (𝟙 E)) := hE.1

/-- Every higher self-extension `x : Ext.{w} E E i` (`1 ≤ i`) of an exceptional `E` vanishes. -/
theorem IsExceptionalObject.ext_eq_zero (hE : IsExceptionalObject.{w} k E) {i : ℕ} (hi : 1 ≤ i)
    (x : Ext.{w} E E i) : x = 0 := hE.2 i hi x

/-- The canonical `k`-linear equivalence `k ≃ₗ[k] (E ⟶ E)` (`c ↦ c • 𝟙 E`) for exceptional `E`. -/
noncomputable def IsExceptionalObject.scalarLinearEquiv (hE : IsExceptionalObject.{w} k E) :
    k ≃ₗ[k] (E ⟶ E) := toSpanSingletonIdLinearEquiv hE.bijective_toSpanSingleton_id

/-- Evaluation of `hE.scalarLinearEquiv` sends `c : k` to `c • 𝟙 E`. -/
@[simp, grind =]
theorem IsExceptionalObject.scalarLinearEquiv_apply (hE : IsExceptionalObject.{w} k E) (c : k) :
    hE.scalarLinearEquiv c = c • 𝟙 E := by rfl

/-- Applying `hE.scalarLinearEquiv.symm` to `𝟙 E` recovers `1 : k`. -/
@[simp, grind =]
theorem IsExceptionalObject.scalarLinearEquiv_symm_id (hE : IsExceptionalObject.{w} k E) :
    hE.scalarLinearEquiv.symm (𝟙 E) = 1 :=
  toSpanSingletonIdLinearEquiv_symm_id hE.bijective_toSpanSingleton_id

/-- Every endomorphism `f : E ⟶ E` equals `hE.scalarLinearEquiv.symm f • 𝟙 E`. -/
@[simp, grind =]
theorem IsExceptionalObject.scalarLinearEquiv_symm_apply_smul_id (hE : IsExceptionalObject.{w} k E)
    (f : E ⟶ E) : hE.scalarLinearEquiv.symm f • 𝟙 E = f :=
  toSpanSingletonIdLinearEquiv_symm_apply_smul_id hE.bijective_toSpanSingleton_id f

/-- The endomorphism module `E ⟶ E` of an exceptional object `E` over `k` is free over `k`. -/
theorem IsExceptionalObject.moduleFree_end (hE : IsExceptionalObject.{w} k E) :
    Module.Free k (E ⟶ E) := Module.Free.of_equiv hE.scalarLinearEquiv

/-- The endomorphism module `E ⟶ E` of an exceptional object `E` over `k` is finitely generated. -/
theorem IsExceptionalObject.moduleFinite_end (hE : IsExceptionalObject.{w} k E) :
    Module.Finite k (E ⟶ E) := Module.Finite.equiv hE.scalarLinearEquiv

/-- The first component `E` of an exceptional pair `(E, F)` is exceptional. -/
theorem IsExceptionalPair.left (hEF : IsExceptionalPair.{w} k E F) : IsExceptionalObject.{w} k E :=
  hEF.1

/-- The second component `F` of an exceptional pair `(E, F)` is exceptional. -/
theorem IsExceptionalPair.right (hEF : IsExceptionalPair.{w} k E F) : IsExceptionalObject.{w} k F :=
  hEF.2.1

/-- Every reverse extension `x : Ext.{w} F E i` of an exceptional pair `(E, F)` vanishes. -/
theorem IsExceptionalPair.ext_eq_zero (hEF : IsExceptionalPair.{w} k E F) (i : ℕ)
    (x : Ext.{w} F E i) : x = 0 := hEF.2.2 i x

/-- Every strongly exceptional pair `(E, F)` is an exceptional pair. -/
theorem IsStronglyExceptionalPair.isExceptionalPair (hEF : IsStronglyExceptionalPair.{w} k E F) :
    IsExceptionalPair.{w} k E F := hEF.1

/-- Every higher forward extension `x : Ext.{w} E F i` (`1 ≤ i`) of `(E, F)` vanishes. -/
theorem IsStronglyExceptionalPair.ext_forward_eq_zero (hEF : IsStronglyExceptionalPair.{w} k E F)
    {i : ℕ} (hi : 1 ≤ i) (x : Ext.{w} E F i) : x = 0 := hEF.2 i hi x

/-- Reverse-morphism vanishing: for an exceptional pair `(E, F)`, every `f : F ⟶ E` is zero. -/
theorem IsExceptionalPair.hom_eq_zero (hEF : IsExceptionalPair.{w} k E F) (f : F ⟶ E) : f = 0 := by
  simpa using congrArg Ext.addEquiv₀ (hEF.ext_eq_zero 0 (Ext.mk₀ f))

/-- For any exceptional pair `(E, F)` over `k`, `F ⟶ E` is a subsingleton. -/
theorem IsExceptionalPair.subsingleton_hom (hEF : IsExceptionalPair.{w} k E F) :
    Subsingleton (F ⟶ E) := subsingleton_of_forall_eq 0 hEF.hom_eq_zero

end Projections

section CommRing

variable {k : Type t} [CommRing k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C] {E : C}

/-- Over a commutative ring `k`, `End E ≃ₐ[k] k` for an exceptional object `E`. -/
noncomputable def IsExceptionalObject.scalarEndAlgEquiv (hE : IsExceptionalObject.{w} k E) :
    End E ≃ₐ[k] k := _root_.CategoryTheory.scalarEndAlgEquiv hE.bijective_toSpanSingleton_id

/-- The inverse of `hE.scalarEndAlgEquiv` is `algebraMap k (End E)`. -/
@[simp, grind =]
theorem IsExceptionalObject.scalarEndAlgEquiv_symm_apply (hE : IsExceptionalObject.{w} k E)
    (c : k) : hE.scalarEndAlgEquiv.symm c = algebraMap k (End E) c :=
  _root_.CategoryTheory.scalarEndAlgEquiv_symm_apply hE.bijective_toSpanSingleton_id c

/-- Scaling `𝟙 E` by `hE.scalarEndAlgEquiv f` recovers `f.asHom`. -/
@[simp, grind =]
theorem IsExceptionalObject.scalarEndAlgEquiv_smul_id (hE : IsExceptionalObject.{w} k E)
    (f : End E) : hE.scalarEndAlgEquiv f • 𝟙 E = f.asHom :=
  _root_.CategoryTheory.scalarEndAlgEquiv_smul_id hE.bijective_toSpanSingleton_id f

/-- Evaluating `hE.scalarEndAlgEquiv` at `f : End E` agrees with `hE.scalarLinearEquiv.symm` on
`f.asHom`. -/
theorem IsExceptionalObject.scalarEndAlgEquiv_apply (hE : IsExceptionalObject.{w} k E)
    (f : End E) : hE.scalarEndAlgEquiv f = hE.scalarLinearEquiv.symm f.asHom := by
  have h : hE.scalarEndAlgEquiv f • 𝟙 E = hE.scalarLinearEquiv.symm f.asHom • 𝟙 E := by
    rw [hE.scalarEndAlgEquiv_smul_id, hE.scalarLinearEquiv_symm_apply_smul_id]
  exact hE.bijective_toSpanSingleton_id.injective h

end CommRing

section StrongRankCondition

variable {k : Type t} [Ring k] [StrongRankCondition k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [HasExt.{w} C] {E : C}

/-- Under `StrongRankCondition k`, `Module.rank k (E ⟶ E) = 1` for exceptional `E`. -/
theorem IsExceptionalObject.rank_end_eq_one (hE : IsExceptionalObject.{w} k E) :
    Module.rank k (E ⟶ E) = 1 :=
  Module.rank_of_bijective_toSpanSingleton hE.bijective_toSpanSingleton_id

/-- Under `StrongRankCondition k`, `Module.finrank k (E ⟶ E) = 1` for exceptional `E`. -/
theorem IsExceptionalObject.finrank_end_eq_one (hE : IsExceptionalObject.{w} k E) :
    Module.finrank k (E ⟶ E) = 1 :=
  Module.finrank_of_bijective_toSpanSingleton hE.bijective_toSpanSingleton_id

end StrongRankCondition

section NontrivialRing

variable {k : Type t} [Ring k] [Nontrivial k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [HasExt.{w} C] {E F : C}

/-- Over a nontrivial ring `k`, any exceptional object `E` satisfies `𝟙 E ≠ 0`. -/
theorem IsExceptionalObject.id_ne_zero (hE : IsExceptionalObject.{w} k E) : 𝟙 E ≠ 0 :=
  id_ne_zero_of_injective_toSpanSingleton_id hE.bijective_toSpanSingleton_id.injective

/-- Over a nontrivial ring `k`, no exceptional object `E` is a zero object. -/
theorem IsExceptionalObject.not_isZero (hE : IsExceptionalObject.{w} k E) : ¬ IsZero E :=
  not_isZero_of_injective_toSpanSingleton_id hE.bijective_toSpanSingleton_id.injective

variable (k) in
/-- Over a nontrivial ring `k`, `(E, E)` is never an exceptional pair for any object `E : C`. -/
theorem not_isExceptionalPair_self (E : C) : ¬ IsExceptionalPair.{w} k E E :=
  fun hEE ↦ hEE.left.id_ne_zero (hEE.hom_eq_zero (𝟙 E))

variable (k) in
/-- Over a nontrivial ring `k`, `(E, E)` is never a strongly exceptional pair for any `E : C`. -/
theorem not_isStronglyExceptionalPair_self (E : C) : ¬ IsStronglyExceptionalPair.{w} k E E :=
  fun hEE ↦ not_isExceptionalPair_self k E hEE.isExceptionalPair

/-- Over a nontrivial ring `k`, an exceptional pair `(E, F)` satisfies `IsEmpty (E ≅ F)`. -/
theorem IsExceptionalPair.isEmpty_iso (hEF : IsExceptionalPair.{w} k E F) : IsEmpty (E ≅ F) :=
  ⟨fun e ↦ hEF.left.id_ne_zero <| by
    rw [← e.hom_inv_id, hEF.hom_eq_zero e.inv, Limits.comp_zero]⟩

end NontrivialRing

end Abelian

section IsoInvariance

open _root_.CategoryTheory.Abelian
open Abelian

variable (k : Type t) [Ring k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C]

private lemma ext_eq_zero_iff_of_iso {X X' Y Y' : C} (eX : X ≅ X') (eY : Y ≅ Y') (i : ℕ) :
    (∀ x : Ext.{w} X Y i, x = 0) ↔ ∀ y : Ext.{w} X' Y' i, y = 0 :=
  ⟨fun h y ↦ (TauCeti.extAddEquivOfIso eX.symm eY.symm i).map_eq_zero_iff.mp
      (h (TauCeti.extAddEquivOfIso eX.symm eY.symm i y)),
    fun h x ↦ (TauCeti.extAddEquivOfIso eX eY i).map_eq_zero_iff.mp
      (h (TauCeti.extAddEquivOfIso eX eY i x))⟩

/-- Isomorphism invariance of `PaperLib.CategoryTheory.Abelian.IsExceptionalObject` along
`e : E ≅ E'`. -/
theorem Iso.isExceptionalObject_iff {E E' : C} (e : E ≅ E') :
    IsExceptionalObject.{w} k E ↔ IsExceptionalObject.{w} k E' := by
  rw [Abelian.isExceptionalObject_iff, Abelian.isExceptionalObject_iff,
    _root_.CategoryTheory.Iso.bijective_toSpanSingleton_id_iff k e]
  exact and_congr_right' (forall₂_congr fun i _ ↦ ext_eq_zero_iff_of_iso e e i)

/-- Isomorphism invariance of `PaperLib.CategoryTheory.Abelian.IsExceptionalPair` along
`eE : E ≅ E'` and `eF : F ≅ F'`. -/
theorem Iso.isExceptionalPair_iff {E E' F F' : C} (eE : E ≅ E') (eF : F ≅ F') :
    IsExceptionalPair.{w} k E F ↔ IsExceptionalPair.{w} k E' F' := by
  rw [Abelian.isExceptionalPair_iff, Abelian.isExceptionalPair_iff,
    Iso.isExceptionalObject_iff k eE, Iso.isExceptionalObject_iff k eF]
  exact and_congr_right' (and_congr_right' (forall_congr' fun i ↦ ext_eq_zero_iff_of_iso eF eE i))

/-- Isomorphism invariance of `PaperLib.CategoryTheory.Abelian.IsStronglyExceptionalPair` along
`eE : E ≅ E'` and `eF : F ≅ F'`. -/
theorem Iso.isStronglyExceptionalPair_iff {E E' F F' : C} (eE : E ≅ E') (eF : F ≅ F') :
    IsStronglyExceptionalPair.{w} k E F ↔ IsStronglyExceptionalPair.{w} k E' F' := by
  rw [Abelian.isStronglyExceptionalPair_iff, Abelian.isStronglyExceptionalPair_iff,
    Iso.isExceptionalPair_iff k eE eF]
  exact and_congr_right' (forall₂_congr fun i _ ↦ ext_eq_zero_iff_of_iso eE eF i)

end IsoInvariance

namespace Abelian

open _root_.CategoryTheory.Abelian

section DivisionRing

variable (k : Type t) [DivisionRing k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C]

/-- Over a division ring `k` (hence any field `k`), `E : C` is exceptional over `k` if and only if
`Module.finrank k (E ⟶ E) = 1` and `Ext.{w} E E i` vanishes for all `i ≥ 1`. -/
theorem isExceptionalObject_iff_finrank_eq_one (E : C) :
    IsExceptionalObject.{w} k E ↔
      Module.finrank k (E ⟶ E) = 1 ∧ ∀ i : ℕ, 1 ≤ i → ∀ x : Ext.{w} E E i, x = 0 := by
  rw [isExceptionalObject_iff, bijective_toSpanSingleton_id_iff_finrank_eq_one]

/-- Division-ring and field criterion: `E : C` is exceptional over `k` if and only if `𝟙 E ≠ 0`,
`Module.finrank k (E ⟶ E) = 1`, and `Ext.{w} E E i` vanishes for all `i ≥ 1`. -/
theorem isExceptionalObject_iff_id_ne_zero_and_finrank_eq_one (E : C) :
    IsExceptionalObject.{w} k E ↔
      𝟙 E ≠ 0 ∧ Module.finrank k (E ⟶ E) = 1 ∧ ∀ i : ℕ, 1 ≤ i → ∀ x : Ext.{w} E E i, x = 0 :=
  ⟨fun hE ↦ ⟨hE.id_ne_zero, (isExceptionalObject_iff_finrank_eq_one k E).mp hE⟩,
    fun ⟨_, hfin, hext⟩ ↦ (isExceptionalObject_iff_finrank_eq_one k E).mpr ⟨hfin, hext⟩⟩

/-- Cardinal-rank form of the division-ring and field criterion: `E : C` is exceptional over `k` if
and only if `𝟙 E ≠ 0`, `Module.rank k (E ⟶ E) = 1`, and `Ext.{w} E E i` vanishes for all
`i ≥ 1`. -/
theorem isExceptionalObject_iff_id_ne_zero_and_rank_eq_one (E : C) :
    IsExceptionalObject.{w} k E ↔
      𝟙 E ≠ 0 ∧ Module.rank k (E ⟶ E) = 1 ∧ ∀ i : ℕ, 1 ≤ i → ∀ x : Ext.{w} E E i, x = 0 := by
  rw [isExceptionalObject_iff_id_ne_zero_and_finrank_eq_one, Module.rank_eq_one_iff_finrank_eq_one]

end DivisionRing

end Abelian

end CategoryTheory

namespace ModuleCat

open _root_.CategoryTheory.Abelian
open _root_.ModuleCat (ofHom hom_ext)
open CategoryTheory.Abelian

section SelfAndProd

universe u

variable (k : Type u) [CommRing k]

/-- In `ModuleCat.{u} k` over a commutative ring `k`, `ModuleCat.of k k` is exceptional. -/
theorem isExceptionalObject_self : IsExceptionalObject.{u} k (_root_.ModuleCat.of k k) :=
  isExceptionalObject_of_projective k (_root_.ModuleCat.bijective_toSpanSingleton_id_self k)

/-- Over any nontrivial commutative ring `k`, `ModuleCat.of k (k × k)` is not exceptional. -/
theorem not_isExceptionalObject_prod_self [Nontrivial k] :
    ¬ IsExceptionalObject.{u} k (_root_.ModuleCat.of k (k × k)) :=
  fun h ↦
    _root_.ModuleCat.not_bijective_toSpanSingleton_id_prod_self k h.bijective_toSpanSingleton_id

end SelfAndProd

section ProdFactorIdeals

universe u

variable (k : Type u) [CommRing k]

/-- The first factor ideal `k × {0}` (`Ideal.prod ⊤ ⊥`) bundled in `ModuleCat.{u} (k × k)`. -/
@[expose]
def prodFstIdeal : _root_.ModuleCat.{u} (k × k) :=
  _root_.ModuleCat.of (k × k) (Ideal.prod (⊤ : Ideal k) (⊥ : Ideal k))

/-- The second factor ideal `{0} × k` (`Ideal.prod ⊥ ⊤`) bundled in `ModuleCat.{u} (k × k)`. -/
@[expose]
def prodSndIdeal : _root_.ModuleCat.{u} (k × k) :=
  _root_.ModuleCat.of (k × k) (Ideal.prod (⊥ : Ideal k) (⊤ : Ideal k))

private def prodFstIdealRetr :
    Retract (prodFstIdeal k) (_root_.ModuleCat.of (k × k) (k × k)) where
  i := ofHom (Submodule.subtype _)
  r := ofHom { toFun x := ⟨(x.1, 0), by simp⟩, map_add' _ _ := by apply Subtype.ext; ext <;> simp,
               map_smul' _ _ := by apply Subtype.ext; ext <;> simp }
  retract := hom_ext <| LinearMap.ext fun ⟨⟨_, y⟩, h⟩ ↦ by
    obtain rfl : y = 0 := by simpa using h
    rfl

private def prodSndIdealRetr :
    Retract (prodSndIdeal k) (_root_.ModuleCat.of (k × k) (k × k)) where
  i := ofHom (Submodule.subtype _)
  r := ofHom { toFun x := ⟨(0, x.2), by simp⟩, map_add' _ _ := by apply Subtype.ext; ext <;> simp,
               map_smul' _ _ := by apply Subtype.ext; ext <;> simp }
  retract := hom_ext <| LinearMap.ext fun ⟨⟨x, _⟩, h⟩ ↦ by
    obtain rfl : x = 0 := by simpa using h
    rfl

/-- The first factor ideal `k × {0}` is projective in `ModuleCat.{u} (k × k)`. -/
scoped instance instProjectiveProdFstIdeal : Projective (prodFstIdeal k) :=
  (prodFstIdealRetr k).projective

/-- The second factor ideal `{0} × k` is projective in `ModuleCat.{u} (k × k)`. -/
scoped instance instProjectiveProdSndIdeal : Projective (prodSndIdeal k) :=
  (prodSndIdealRetr k).projective

/-- Every `(k × k)`-linear morphism from `prodSndIdeal k` to `prodFstIdeal k` vanishes. -/
theorem hom_prodSndIdeal_prodFstIdeal_eq_zero (f : prodSndIdeal k ⟶ prodFstIdeal k) : f = 0 := by
  refine hom_ext (LinearMap.ext fun ⟨⟨x, y⟩, hxy⟩ ↦ ?_)
  obtain rfl : x = 0 := by simpa using hxy
  let g : Ideal.prod (⊥ : Ideal k) (⊤ : Ideal k) →ₗ[k × k]
      Ideal.prod (⊤ : Ideal k) (⊥ : Ideal k) := f.hom
  have hg : g ⟨(0, y), hxy⟩ = (((0 : k), (1 : k)) : k × k) • g ⟨(0, y), hxy⟩ := by
    conv_lhs => rw [show (⟨(0, y), hxy⟩ : Ideal.prod (⊥ : Ideal k) (⊤ : Ideal k)) =
      (((0 : k), (1 : k)) : k × k) • ⟨(0, y), hxy⟩ by apply Subtype.ext; ext <;> simp]
    exact g.map_smul _ _
  have hmem : (g ⟨(0, y), hxy⟩).1.2 = 0 := Ideal.mem_bot.mp (g ⟨(0, y), hxy⟩).2.2
  change g ⟨(0, y), hxy⟩ = 0
  apply Subtype.ext; ext; · rw [hg]; simp
  · simpa using hmem

open scoped _root_.ModuleCat.Algebra in
/-- Constructive `k`-linear equivalence `k ≃ₗ[k] (prodFstIdeal k ⟶ prodFstIdeal k)` sending
`c ↦ c • 𝟙 (prodFstIdeal k)` and evaluating at `(1, 0)` on the inverse. -/
def prodFstIdealEndLinearEquiv : k ≃ₗ[k] (prodFstIdeal k ⟶ prodFstIdeal k) where
  toLinearMap := LinearMap.toSpanSingleton k (prodFstIdeal k ⟶ prodFstIdeal k) (𝟙 (prodFstIdeal k))
  invFun f := (f.hom ⟨(1, 0), by simp⟩).1.1
  left_inv c := by
    change ((algebraMap k (k × k) c •
      (⟨(1, 0), by simp⟩ : Ideal.prod (⊤ : Ideal k) (⊥ : Ideal k))).1).1 = c; simp
  right_inv f := hom_ext <| LinearMap.ext fun ⟨⟨x, y⟩, hxy⟩ ↦ by
    obtain rfl : y = 0 := by simpa using hxy
    let g : Ideal.prod (⊤ : Ideal k) (⊥ : Ideal k) →ₗ[k × k]
        Ideal.prod (⊤ : Ideal k) (⊥ : Ideal k) := f.hom
    let e₁ : Ideal.prod (⊤ : Ideal k) (⊥ : Ideal k) := ⟨(1, 0), by simp⟩
    have hg : g ⟨(x, 0), hxy⟩ = ((x, (0 : k)) : k × k) • g e₁ := by
      rw [show (⟨(x, 0), hxy⟩ : Ideal.prod (⊤ : Ideal k) (⊥ : Ideal k)) =
        ((x, (0 : k)) : k × k) • e₁ by apply Subtype.ext; ext <;> simp [e₁], g.map_smul]
    have hmem : (g ⟨(x, 0), hxy⟩).1.2 = 0 := Ideal.mem_bot.mp (g ⟨(x, 0), hxy⟩).2.2
    change algebraMap k (k × k) (g e₁).1.1 •
      (⟨(x, 0), hxy⟩ : Ideal.prod (⊤ : Ideal k) (⊥ : Ideal k)) = g ⟨(x, 0), hxy⟩
    apply Subtype.ext; ext; · rw [hg]; simp [mul_comm]
    · simp [hmem]

open scoped _root_.ModuleCat.Algebra in
/-- Forward evaluation of `prodFstIdealEndLinearEquiv k` sends `c` to `c • 𝟙 (prodFstIdeal k)`. -/
@[simp, grind =]
theorem prodFstIdealEndLinearEquiv_apply (c : k) :
    prodFstIdealEndLinearEquiv k c = c • 𝟙 (prodFstIdeal k) := by rfl

open scoped _root_.ModuleCat.Algebra in
/-- Inverse evaluation of `prodFstIdealEndLinearEquiv k` extracts the first coordinate at
`(1, 0)`. -/
@[grind =]
theorem prodFstIdealEndLinearEquiv_symm_apply (f : prodFstIdeal k ⟶ prodFstIdeal k) :
    (prodFstIdealEndLinearEquiv k).symm f = (f.hom ⟨(1, 0), by simp⟩).1.1 := by rfl

open scoped _root_.ModuleCat.Algebra in
/-- Applying `(prodFstIdealEndLinearEquiv k).symm` to `𝟙 (prodFstIdeal k)` yields `1 : k`. -/
@[simp, grind =]
theorem prodFstIdealEndLinearEquiv_symm_id :
    (prodFstIdealEndLinearEquiv k).symm (𝟙 (prodFstIdeal k)) = 1 := by
  rw [← one_smul k (𝟙 (prodFstIdeal k)), ← prodFstIdealEndLinearEquiv_apply,
    LinearEquiv.symm_apply_apply]

open scoped _root_.ModuleCat.Algebra in
/-- Scaling `𝟙 (prodFstIdeal k)` by `(prodFstIdealEndLinearEquiv k).symm f` recovers `f`. -/
@[simp, grind =]
theorem prodFstIdealEndLinearEquiv_symm_apply_smul_id (f : prodFstIdeal k ⟶ prodFstIdeal k) :
    (prodFstIdealEndLinearEquiv k).symm f • 𝟙 (prodFstIdeal k) = f := by
  rw [← prodFstIdealEndLinearEquiv_apply, LinearEquiv.apply_symm_apply]

open scoped _root_.ModuleCat.Algebra in
/-- Constructive `k`-linear equivalence `k ≃ₗ[k] (prodSndIdeal k ⟶ prodSndIdeal k)` sending
`c ↦ c • 𝟙 (prodSndIdeal k)` and evaluating at `(0, 1)` on the inverse. -/
def prodSndIdealEndLinearEquiv : k ≃ₗ[k] (prodSndIdeal k ⟶ prodSndIdeal k) where
  toLinearMap := LinearMap.toSpanSingleton k (prodSndIdeal k ⟶ prodSndIdeal k) (𝟙 (prodSndIdeal k))
  invFun f := (f.hom ⟨(0, 1), by simp⟩).1.2
  left_inv c := by
    change ((algebraMap k (k × k) c •
      (⟨(0, 1), by simp⟩ : Ideal.prod (⊥ : Ideal k) (⊤ : Ideal k))).1).2 = c; simp
  right_inv f := hom_ext <| LinearMap.ext fun ⟨⟨x, y⟩, hxy⟩ ↦ by
    obtain rfl : x = 0 := by simpa using hxy
    let g : Ideal.prod (⊥ : Ideal k) (⊤ : Ideal k) →ₗ[k × k]
        Ideal.prod (⊥ : Ideal k) (⊤ : Ideal k) := f.hom
    let e₂ : Ideal.prod (⊥ : Ideal k) (⊤ : Ideal k) := ⟨(0, 1), by simp⟩
    have hg : g ⟨(0, y), hxy⟩ = (((0 : k), y) : k × k) • g e₂ := by
      rw [show (⟨(0, y), hxy⟩ : Ideal.prod (⊥ : Ideal k) (⊤ : Ideal k)) =
        (((0 : k), y) : k × k) • e₂ by apply Subtype.ext; ext <;> simp [e₂], g.map_smul]
    have hmem : (g ⟨(0, y), hxy⟩).1.1 = 0 := Ideal.mem_bot.mp (g ⟨(0, y), hxy⟩).2.1
    change algebraMap k (k × k) (g e₂).1.2 •
      (⟨(0, y), hxy⟩ : Ideal.prod (⊥ : Ideal k) (⊤ : Ideal k)) = g ⟨(0, y), hxy⟩
    apply Subtype.ext; ext; · simp [hmem]
    · rw [hg]; simp [mul_comm]

open scoped _root_.ModuleCat.Algebra in
/-- Forward evaluation of `prodSndIdealEndLinearEquiv k` sends `c` to `c • 𝟙 (prodSndIdeal k)`. -/
@[simp, grind =]
theorem prodSndIdealEndLinearEquiv_apply (c : k) :
    prodSndIdealEndLinearEquiv k c = c • 𝟙 (prodSndIdeal k) := by rfl

open scoped _root_.ModuleCat.Algebra in
/-- Inverse evaluation of `prodSndIdealEndLinearEquiv k` extracts the second coordinate at
`(0, 1)`. -/
@[grind =]
theorem prodSndIdealEndLinearEquiv_symm_apply (f : prodSndIdeal k ⟶ prodSndIdeal k) :
    (prodSndIdealEndLinearEquiv k).symm f = (f.hom ⟨(0, 1), by simp⟩).1.2 := by rfl

open scoped _root_.ModuleCat.Algebra in
/-- Applying `(prodSndIdealEndLinearEquiv k).symm` to `𝟙 (prodSndIdeal k)` yields `1 : k`. -/
@[simp, grind =]
theorem prodSndIdealEndLinearEquiv_symm_id :
    (prodSndIdealEndLinearEquiv k).symm (𝟙 (prodSndIdeal k)) = 1 := by
  rw [← one_smul k (𝟙 (prodSndIdeal k)), ← prodSndIdealEndLinearEquiv_apply,
    LinearEquiv.symm_apply_apply]

open scoped _root_.ModuleCat.Algebra in
/-- Scaling `𝟙 (prodSndIdeal k)` by `(prodSndIdealEndLinearEquiv k).symm f` recovers `f`. -/
@[simp, grind =]
theorem prodSndIdealEndLinearEquiv_symm_apply_smul_id (f : prodSndIdeal k ⟶ prodSndIdeal k) :
    (prodSndIdealEndLinearEquiv k).symm f • 𝟙 (prodSndIdeal k) = f := by
  rw [← prodSndIdealEndLinearEquiv_apply, LinearEquiv.apply_symm_apply]

open scoped _root_.ModuleCat.Algebra in
/-- Over any commutative ring `k`, `prodFstIdeal k` is exceptional in `ModuleCat.{u} (k × k)`. -/
theorem isExceptionalObject_prodFstIdeal : IsExceptionalObject.{u} k (prodFstIdeal k) :=
  isExceptionalObject_of_projective k (prodFstIdealEndLinearEquiv k).bijective

open scoped _root_.ModuleCat.Algebra in
/-- Over any commutative ring `k`, `prodSndIdeal k` is exceptional in `ModuleCat.{u} (k × k)`. -/
theorem isExceptionalObject_prodSndIdeal : IsExceptionalObject.{u} k (prodSndIdeal k) :=
  isExceptionalObject_of_projective k (prodSndIdealEndLinearEquiv k).bijective

open scoped _root_.ModuleCat.Algebra in
/-- Over any commutative ring `k`, `(prodFstIdeal k, prodSndIdeal k)` is a strongly exceptional
pair in `ModuleCat.{u} (k × k)` over `k`. -/
theorem isStronglyExceptionalPair_prodFstIdeal_prodSndIdeal :
    IsStronglyExceptionalPair.{u} k (prodFstIdeal k) (prodSndIdeal k) :=
  isStronglyExceptionalPair_of_projective k (prodFstIdealEndLinearEquiv k).bijective
    (prodSndIdealEndLinearEquiv k).bijective (hom_prodSndIdeal_prodFstIdeal_eq_zero k)

open scoped _root_.ModuleCat.Algebra in
/-- Over a nontrivial commutative ring `k`, `(prodFstIdeal k, ModuleCat.of (k × k) (k × k))` is not
an exceptional pair over `k`. -/
theorem not_isExceptionalPair_prodFstIdeal_prod [Nontrivial k] :
    ¬ IsExceptionalPair.{u} k (prodFstIdeal k) (_root_.ModuleCat.of (k × k) (k × k)) := fun h ↦
  (isExceptionalObject_prodFstIdeal k).id_ne_zero <| by
    rw [← (prodFstIdealRetr k).retract, h.hom_eq_zero (prodFstIdealRetr k).r, Limits.comp_zero]

open scoped _root_.ModuleCat.Algebra in
/-- Over a nontrivial commutative ring `k`, `(prodFstIdeal k, prodFstIdeal k)` is not strongly
exceptional. -/
theorem not_isStronglyExceptionalPair_prodFstIdeal_self [Nontrivial k] :
    ¬ IsStronglyExceptionalPair.{u} k (prodFstIdeal k) (prodFstIdeal k) :=
  not_isStronglyExceptionalPair_self k (prodFstIdeal k)

end ProdFactorIdeals

section ProdFactorIdealsField

universe u

/-- Over a field `k`, `prodFstIdeal k` in `ModuleCat.{u} (k × k)` is exceptional over `k`. -/
theorem isExceptionalObject_prodFstIdeal_of_field (k : Type u) [Field k] :
    IsExceptionalObject.{u} k (prodFstIdeal k) := isExceptionalObject_prodFstIdeal k

/-- Over a field `k`, `prodSndIdeal k` in `ModuleCat.{u} (k × k)` is exceptional over `k`. -/
theorem isExceptionalObject_prodSndIdeal_of_field (k : Type u) [Field k] :
    IsExceptionalObject.{u} k (prodSndIdeal k) := isExceptionalObject_prodSndIdeal k

/-- Over a field `k`, `(prodFstIdeal k, prodSndIdeal k)` is strongly exceptional over `k`. -/
theorem isStronglyExceptionalPair_prodFstIdeal_prodSndIdeal_of_field (k : Type u) [Field k] :
    IsStronglyExceptionalPair.{u} k (prodFstIdeal k) (prodSndIdeal k) :=
  isStronglyExceptionalPair_prodFstIdeal_prodSndIdeal k

end ProdFactorIdealsField

section SeparationWitnesses

open TauCeti

universe u

private abbrev a2Quiver : Type := TauCeti.Quiver.Kronecker (ULift.{u} Unit)

private lemma ext_ge_two_a2Simple (k : Type u) [Field k] (i j : a2Quiver.{u}) (n : ℕ)
    (hn : 2 ≤ n)
    (x : Ext.{u} (vertexSimpleModule k a2Quiver.{u} i) (vertexSimpleModule k a2Quiver.{u} j) n) :
    x = 0 := by
  have := hasProjectiveDimensionLT_two_vertexSimpleModule k i
  exact (HasProjectiveDimensionLT.subsingleton _ 2 n hn _).elim _ _

private lemma hom_a2VertexSimple_of_ne (k : Type u) [Field k] {i j : a2Quiver.{u}} (hij : i ≠ j)
    (f : vertexSimpleModule k a2Quiver.{u} i ⟶ vertexSimpleModule k a2Quiver.{u} j) : f = 0 := by
  by_contra hf
  have := isIso_of_hom_simple hf
  exact not_nonempty_simpleRep_iso hij ⟨(vertexSimpleModuleIso k a2Quiver.{u} i).symm ≪≫
    (quiverRepFunctor k a2Quiver.{u}).mapIso (asIso f) ≪≫ vertexSimpleModuleIso k a2Quiver.{u} j⟩

private lemma finrank_end_a2VertexSimple (k : Type u) [Field k] (i : a2Quiver.{u}) :
    Module.finrank k (vertexSimpleModule k a2Quiver.{u} i ⟶ vertexSimpleModule k a2Quiver.{u} i) =
      1 := by
  let S := vertexSimpleModuleResolution k i
  have := (shortExact_vertexSimpleModuleResolution k i).epi_g
  let eHom := _root_.CategoryTheory.Linear.homCongr k
    (vertexSimpleModuleResolutionX₃Iso k i).symm (Iso.refl (vertexSimpleModule k a2Quiver.{u} i))
  let φ := (_root_.CategoryTheory.Linear.leftComp k _ S.g).comp eHom.toLinearMap
  have hinj : Function.Injective φ := fun _ _ h ↦ eHom.injective ((cancel_epi S.g).mp h)
  have : FiniteDimensional k (S.X₂ ⟶ vertexSimpleModule k a2Quiver.{u} i) := by
    have := finiteDimensional_hom_indecProjModule k a2Quiver.{u} i _
      (finiteDimensional_vertexSimpleModule_obj k a2Quiver.{u} i i)
    exact Module.Finite.equiv
      (_root_.CategoryTheory.Linear.homCongr k
        (vertexSimpleModuleResolutionX₂Iso k i) (.refl _)).symm
  have := LinearMap.finrank_le_finrank_of_injective hinj
  have : Module.finrank k (S.X₂ ⟶ vertexSimpleModule k a2Quiver.{u} i) = 1 := by
    rw [(_root_.CategoryTheory.Linear.homCongr k (vertexSimpleModuleResolutionX₂Iso k i)
      (.refl _)).finrank_eq, finrank_hom_indecProjModule,
      dimVector_eq_of_iso (vertexSimpleModuleIso k a2Quiver.{u} i), dimVector_simpleRep,
      Pi.single_eq_same]
  have := Module.Finite.of_injective φ hinj
  have := Module.finrank_pos_iff_exists_ne_zero (R := k).mpr
    ⟨(𝟙 (vertexSimpleModule k a2Quiver.{u} i) : _), id_ne_zero _⟩
  lia

private lemma finrank_ext_one_a2VertexSimple (k : Type u) [Field k] (i j : a2Quiver.{u}) :
    (Module.finrank k
      (Ext.{u} (vertexSimpleModule k a2Quiver.{u} i) (vertexSimpleModule k a2Quiver.{u} j) 1) :
      ℤ) =
      (Module.finrank k
        (vertexSimpleModule k a2Quiver.{u} i ⟶ vertexSimpleModule k a2Quiver.{u} j) : ℤ) +
        Nat.card (i ⟶ j) - (if i = j then 1 else 0) := by
  have hchi := extEuler_vertexSimpleModule_vertexSimpleModule k a2Quiver.{u} i j
  have hbd : IsExtBoundedBy.{u}
      (vertexSimpleModule k a2Quiver.{u} i) (vertexSimpleModule k a2Quiver.{u} j) 2 :=
    ⟨fun m hm ↦ subsingleton_of_forall_eq 0 (ext_ge_two_a2Simple k i j m hm)⟩
  rw [extEuler_eq k _ hbd, truncatedExtEuler_succ, truncatedExtEuler_succ,
    truncatedExtEuler_zero, (Ext.linearEquiv₀ (R := k)).finrank_eq] at hchi
  lia

/-- Separation over any field `k`: the `A₂` vertex simples `(E, F)` satisfy
`IsExceptionalPair k E F`, `¬ IsStronglyExceptionalPair k E F`, and `¬ IsExceptionalPair k F E`. -/
theorem exists_isExceptionalPair_and_not_isStronglyExceptionalPair (k : Type u) [Field k] :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (E F : _root_.ModuleCat.{u} A),
      IsExceptionalPair.{u} k E F ∧ ¬ IsStronglyExceptionalPair.{u} k E F ∧
        ¬ IsExceptionalPair.{u} k F E := by
  -- Step 1: Vanishing criterion for degree-1 Ext and exceptionality of every A₂ vertex simple.
  have hext0 : ∀ u v : a2Quiver.{u}, Module.finrank k
      (Ext.{u} (vertexSimpleModule k a2Quiver.{u} u)
        (vertexSimpleModule k a2Quiver.{u} v) 1) = 0 →
      ∀ x : Ext.{u} (vertexSimpleModule k a2Quiver.{u} u)
        (vertexSimpleModule k a2Quiver.{u} v) 1, x = 0 :=
    fun u v h0 x ↦ by
      have := (isEulerAdmissible_vertexSimpleModule k a2Quiver.{u} u
        (vertexSimpleModule k a2Quiver.{u} v)
        (finiteDimensional_vertexSimpleModule_obj k a2Quiver.{u} v u)
        (fun a _ ↦
          finiteDimensional_vertexSimpleModule_obj k a2Quiver.{u} v a)).1.finiteDimensional 1
      exact (Module.finrank_zero_iff.mp h0).elim _ _
  have hexc : ∀ wv : a2Quiver.{u},
      IsExceptionalObject.{u} k (vertexSimpleModule k a2Quiver.{u} wv) :=
    fun wv ↦ (isExceptionalObject_iff_finrank_eq_one k _).mpr
      ⟨finrank_end_a2VertexSimple k wv, fun n hn x ↦ by
        rcases eq_or_lt_of_le hn with rfl | hn2
        · have h1 := finrank_ext_one_a2VertexSimple k wv wv
          have hcard : Nat.card (wv ⟶ wv) = 0 := by cases wv <;> simp
          rw [finrank_end_a2VertexSimple k wv, hcard] at h1; simp only [↓reduceIte] at h1
          exact hext0 wv wv (by lia) x
        · exact ext_ge_two_a2Simple k wv wv n hn2 x⟩
  -- Step 2: Compute Hom and Ext¹ between the distinct vertices src and tgt of A₂.
  let i : a2Quiver.{u} := TauCeti.Quiver.Kronecker.src
  let j : a2Quiver.{u} := TauCeti.Quiver.Kronecker.tgt
  have hij : i ≠ j := by decide
  have hhom : ∀ {u' v' : a2Quiver.{u}}, u' ≠ v' →
      Module.finrank k
        (vertexSimpleModule k a2Quiver.{u} u' ⟶ vertexSimpleModule k a2Quiver.{u} v') = 0 :=
    fun huv ↦ by
      have := subsingleton_of_forall_eq 0 (hom_a2VertexSimple_of_ne k huv)
      exact Module.finrank_zero_of_subsingleton
  have hfin1_ij : Module.finrank k
      (Ext.{u} (vertexSimpleModule k a2Quiver.{u} i)
        (vertexSimpleModule k a2Quiver.{u} j) 1) = 1 := by
    have h1 := finrank_ext_one_a2VertexSimple k i j
    have hcard : Nat.card (i ⟶ j) = 1 := by simp [i, j]
    simp only [hhom hij, hcard, hij, ↓reduceIte] at h1; lia
  obtain ⟨x_ij, hx_ij, -⟩ := finrank_eq_one_iff'.mp hfin1_ij
  -- Step 3: Package the path algebra and verify exceptionality vs non-strongness and asymmetry.
  refine ⟨pathAlgebra k a2Quiver.{u}, inferInstance, inferInstance,
    vertexSimpleModule k a2Quiver.{u} i, vertexSimpleModule k a2Quiver.{u} j,
    ⟨hexc i, hexc j, fun n x ↦ ?_⟩,
    fun hstr ↦ hx_ij (hstr.ext_forward_eq_zero le_rfl x_ij),
    fun hrev ↦ hx_ij (hrev.ext_eq_zero 1 x_ij)⟩
  rcases n with _ | _ | n
  · apply Ext.addEquiv₀.injective; rw [map_zero]; exact hom_a2VertexSimple_of_ne k hij.symm _
  · have h1 := finrank_ext_one_a2VertexSimple k j i
    have hcard : Nat.card (j ⟶ i) = 0 := by simp [i, j]
    simp only [hhom hij.symm, hcard, hij.symm, ↓reduceIte] at h1
    exact hext0 j i (by lia) x
  · exact ext_ge_two_a2Simple k j i (n + 2) (by lia) x

end SeparationWitnesses

end ModuleCat

end PaperLib
