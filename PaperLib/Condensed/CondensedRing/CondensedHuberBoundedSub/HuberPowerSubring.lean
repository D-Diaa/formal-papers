/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Condensed.Basic
public import TauCeti.RingTheory.Huber.LocalizationTopology.Pair
public import TauCeti.RingTheory.Huber.Padic.Field

import Mathlib.Condensed.Explicit
import Mathlib.Condensed.TopComparison
import TauCeti.RingTheory.Huber.AdicHom.Basic
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Condensed Commutative Rings, Huber Subring Filtrations, and Rational Localization

This module develops condensed commutative rings attached to topological commutative rings and
canonical `TauCeti.Huber` carriers (`PairOfDefinition`, `Pair`, and `Pair.Hom`), establishing
sectionwise subring identities, integral closure stability, and the universal property of completed
rational localizations in condensed commutative rings.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Condensed.CondensedRing.topCommRingToCondensed`: condensed commutative ring attached to
  a topological commutative ring via `S ↦ C(S, A)`.
* `PaperLib.Condensed.CondensedRing.topCommRingSectionEquiv`: canonical ring isomorphism between the
  `S`-sections of `topCommRingToCondensed A` and `C(S, A)`.
* `PaperLib.Condensed.CondensedRing.ringOfDefToPlus`,
  `PaperLib.Condensed.CondensedRing.plusToPowerBounded`,
  `PaperLib.Condensed.CondensedRing.powerBoundedToRing`: canonical condensed subring inclusions
  `A₀ ⟶ A⁺ ⟶ A° ⟶ A` for `P₀ : PairOfDefinition A` and `P : Pair A` with
  `P₀.ringOfDefinition ≤ P.plus`.
* `PaperLib.Condensed.CondensedRing.sectionRingOfDef`,
  `PaperLib.Condensed.CondensedRing.sectionPlus`,
  `PaperLib.Condensed.CondensedRing.sectionPowerBounded`,
  `PaperLib.Condensed.CondensedRing.sectionTopNilpotentIdeal`: sectionwise subrings and
  topologically nilpotent ideal inside `C(S, A)`.
* `PaperLib.Condensed.CondensedRing.condensedRationalLoc`: condensed commutative ring attached to
  the completed rational localization `A⟨T/s⟩`.

## Main results

* `PaperLib.Condensed.CondensedRing.topCommRingMapToCondensed_inj_iff`,
  `PaperLib.Condensed.CondensedRing.mono_topCommRingMapToCondensed_iff`: faithfulness and
  monomorphism characterization of `topCommRingMapToCondensed`.
* `PaperLib.Condensed.CondensedRing.isIntegrallyClosedIn_topCommRingSectionSubring`,
  `PaperLib.Condensed.CondensedRing.powerBoundedCondensed_integrallyClosed_subring`: filtration,
  integral closure, topologically nilpotent ideal inclusion, and monomorphism properties.
* `PaperLib.Condensed.CondensedRing.condensedRationalLoc_universalProperty`,
  `PaperLib.Condensed.CondensedRing.condensedRationalLoc_lift_unique`,
  `PaperLib.Condensed.CondensedRing.condensedRationalLoc_lift_naturality`: universal property of
  `A⟨T/s⟩` in `Condensed CommRingCat`.

## References

* [P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*][MR4446467] (2020), Annals of
  Mathematics Studies 207, Lectures II, VI, ISBN 978-0-691-20209-9, MR4446467.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  Chapter 9, doi:10.1017/cbo9781139171762, ISBN 9781139171762.
* [B. Bhatt and P. Scholze, *The pro-etale topology for schemes*][proetale2015] (2015), De la
  geometrie algebrique aux formes automorphes (I). Astérisque, 99-201, Section 4, ISBN
  978-2-85629-805-3, Zbl 1351.19001.

## Tags

condensed ring, Huber ring, Huber pair, power-bounded subring, rational localization
-/

public section

open CategoryTheory Limits Opposite Topology UniformSpace
open TauCeti.Huber TauCeti.Huber.PairOfDefinition

namespace PaperLib.Condensed.CondensedRing

universe u v

/-! ### 1. Condensed Commutative Rings from Topological Commutative Rings -/

section TopologicalCommRing

/-- The presheaf on compact Hausdorff spaces sending `S` to `C(S, A)` as a commutative ring. -/
private def topCommRingPresheaf (A : Type v) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] : CompHaus.{u}ᵒᵖ ⥤ CommRingCat.{max u v} where
  obj S := CommRingCat.of C(S.unop, A)
  map f := CommRingCat.ofHom
    { toFun g := g.comp (ConcreteCategory.hom f.unop)
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }
  map_id _ := CommRingCat.hom_ext <| RingHom.ext fun g ↦ by ext x; rfl
  map_comp _ _ := CommRingCat.hom_ext <| RingHom.ext fun g ↦ by ext x; rfl

private def topCommRingPresheafForgetIso (A : Type v) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] :
    topCommRingPresheaf.{u, v} A ⋙ CategoryTheory.forget CommRingCat.{max u v} ≅
      ContinuousMap.yonedaPresheaf compHausToTop.{u} A :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

private noncomputable instance instPreservesFiniteProductsTopCommRingPresheafForget
    (A : Type v) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    PreservesFiniteProducts
      (topCommRingPresheaf.{u, v} A ⋙ CategoryTheory.forget CommRingCat.{max u v}) where
  preserves _ :=
    preservesLimitsOfShape_of_natIso (topCommRingPresheafForgetIso.{u, v} A).symm

private theorem equalizerCondition_topCommRingPresheafForget
    (A : Type v) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    regularTopology.EqualizerCondition
      (topCommRingPresheaf.{u, v} A ⋙ CategoryTheory.forget CommRingCat.{max u v}) := by
  refine regularTopology.equalizerCondition_of_natIso
    (topCommRingPresheafForgetIso.{u, v} A).symm ?_
  refine equalizerCondition_yonedaPresheaf compHausToTop.{u} A fun Z B π _ ↦ ?_
  have hepi : Epi π := inferInstance
  exact IsQuotientMap.of_surjective_continuous
    ((CompHaus.epi_iff_surjective π).mp hepi) (compHausToTop.map π).hom.continuous

/-- The condensed commutative ring associated to a topological commutative ring `A`, constructed
from the sheaf `S ↦ C(S, A)` on `CompHaus.{u}`. -/
noncomputable def topCommRingToCondensed (A : Type v) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] : Condensed.{u} CommRingCat.{max u v} :=
  Condensed.ofSheafForgetCompHaus (topCommRingPresheaf.{u, v} A)
    (equalizerCondition_topCommRingPresheafForget.{u, v} A)

/-- The sections of `topCommRingToCondensed A` over `S : CompHaus.{u}` equal
`CommRingCat.of C(S, A)`. -/
theorem topCommRingToCondensed_obj_obj (A : Type v) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] (S : CompHaus.{u}) :
    (topCommRingToCondensed.{u, v} A).obj.obj ⟨S⟩ = CommRingCat.of C(S, A) := by
  rfl

/-- Canonical ring isomorphism identifying the `S`-sections of `topCommRingToCondensed A` with
`C(S, A)`. -/
noncomputable def topCommRingSectionEquiv (A : Type v) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] (S : CompHaus.{u}) :
    ((topCommRingToCondensed.{u, v} A).obj.obj ⟨S⟩) ≃+* C(S, A) :=
  RingEquiv.refl C(S, A)

/-- Restriction along `φ : S ⟶ T` on `topCommRingToCondensed A` acts via precomposition on
continuous sections. -/
@[simp]
theorem topCommRingSectionEquiv_restriction (A : Type v) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] {S T : CompHaus.{u}} (φ : S ⟶ T)
    (g : (topCommRingToCondensed.{u, v} A).obj.obj ⟨T⟩) :
    topCommRingSectionEquiv A S ((topCommRingToCondensed.{u, v} A).obj.map φ.op g) =
      (topCommRingSectionEquiv A T g).comp φ.hom.hom := by
  rfl

/-- Restriction along `φ : S ⟶ T` on `topCommRingToCondensed A` acts on inverse sections by
precomposition with `φ`. -/
@[simp]
theorem topCommRingToCondensed_map_symm (A : Type v) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] {S T : CompHaus.{u}} (φ : S ⟶ T) (g : C(T, A)) :
    (topCommRingToCondensed.{u, v} A).obj.map φ.op ((topCommRingSectionEquiv A T).symm g) =
      (topCommRingSectionEquiv A S).symm (g.comp φ.hom.hom) := by
  rfl

/-- If `A` is nontrivial and `S` is nonempty, then the `S`-sections of `topCommRingToCondensed A`
form a nontrivial ring. -/
theorem nontrivial_topCommRingToCondensed_section (A : Type v) [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [Nontrivial A] (S : CompHaus.{u}) [Nonempty S] :
    Nontrivial ((topCommRingToCondensed.{u, v} A).obj.obj ⟨S⟩) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne A
  refine ⟨⟨(topCommRingSectionEquiv A S).symm (ContinuousMap.const S x),
    (topCommRingSectionEquiv A S).symm (ContinuousMap.const S y), fun h ↦ ?_⟩⟩
  have hpt := congr_arg
    (fun z ↦ topCommRingSectionEquiv A S z (Classical.arbitrary S)) h
  exact hxy (by simpa using hpt)

/-- The morphism of condensed commutative rings induced by a continuous ring homomorphism
`f : A →+* B`. -/
noncomputable def topCommRingMapToCondensed {A B : Type v} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    (f : A →+* B) (hf : Continuous f) :
    topCommRingToCondensed.{u, v} A ⟶ topCommRingToCondensed.{u, v} B where
  hom :=
    { app S := CommRingCat.ofHom
        { toFun g := (⟨f, hf⟩ : C(A, B)).comp g
          map_one' := by ext _; exact map_one f
          map_mul' _ _ := by ext _; exact map_mul f _ _
          map_zero' := by ext _; exact map_zero f
          map_add' _ _ := by ext _; exact map_add f _ _ }
      naturality _ _ _ := CommRingCat.hom_ext <| RingHom.ext fun _ ↦ rfl }

/-- Pointwise evaluation of `topCommRingMapToCondensed f hf` on an `S`-section. -/
theorem topCommRingSectionEquiv_map {A B : Type v} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    (f : A →+* B) (hf : Continuous f) (S : CompHaus.{u})
    (g : (topCommRingToCondensed.{u, v} A).obj.obj ⟨S⟩) (s : S) :
    topCommRingSectionEquiv B S ((topCommRingMapToCondensed.{u, v} f hf).hom.app ⟨S⟩ g) s =
      f (topCommRingSectionEquiv A S g s) := by
  rfl

/-- `topCommRingMapToCondensed f hf` acts on `S`-sections by post-composition with `f`. -/
@[simp]
theorem topCommRingSectionEquiv_map_comp {A B : Type v} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    (f : A →+* B) (hf : Continuous f) (S : CompHaus.{u})
    (g : (topCommRingToCondensed.{u, v} A).obj.obj ⟨S⟩) :
    topCommRingSectionEquiv B S ((topCommRingMapToCondensed.{u, v} f hf).hom.app ⟨S⟩ g) =
      (⟨f, hf⟩ : C(A, B)).comp (topCommRingSectionEquiv A S g) := by
  rfl

/-- Application of `topCommRingMapToCondensed f hf` to an inverse section from `C(S, A)`. -/
@[simp]
theorem topCommRingMapToCondensed_app_symm {A B : Type v} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    (f : A →+* B) (hf : Continuous f) (S : CompHaus.{u}) (g : C(S, A)) :
    (topCommRingMapToCondensed.{u, v} f hf).hom.app ⟨S⟩
        ((topCommRingSectionEquiv A S).symm g) =
      (topCommRingSectionEquiv B S).symm ((⟨f, hf⟩ : C(A, B)).comp g) := by
  rfl

/-- Functorial identity law for `topCommRingMapToCondensed`. -/
@[simp]
theorem topCommRingMapToCondensed_id (A : Type v) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] :
    topCommRingMapToCondensed.{u, v} (RingHom.id A) continuous_id =
      𝟙 (topCommRingToCondensed.{u, v} A) := by
  ext ⟨S⟩ g
  rfl

/-- Functorial composition law for `topCommRingMapToCondensed`. -/
theorem topCommRingMapToCondensed_comp {A B C : Type v} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    [CommRing C] [TopologicalSpace C] [IsTopologicalRing C]
    (g : B →+* C) (hg : Continuous g) (f : A →+* B) (hf : Continuous f) :
    topCommRingMapToCondensed.{u, v} (g.comp f) (hg.comp hf) =
      topCommRingMapToCondensed.{u, v} f hf ≫ topCommRingMapToCondensed.{u, v} g hg := by
  ext ⟨S⟩ h
  rfl

/-- Faithfulness of `topCommRingMapToCondensed`: two continuous ring homomorphisms induce the same
condensed morphism if and only if they are equal. -/
theorem topCommRingMapToCondensed_inj_iff {A B : Type v} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    (f g : A →+* B) (hf : Continuous f) (hg : Continuous g) :
    topCommRingMapToCondensed.{u, v} f hf = topCommRingMapToCondensed.{u, v} g hg ↔ f = g := by
  refine ⟨fun h ↦ RingHom.ext fun a ↦ ?_, fun h ↦ by subst h; rfl⟩
  let pt : CompHaus.{u} := CompHaus.of PUnit.{u + 1}
  have happ := congr_arg
    (fun φ : topCommRingToCondensed.{u, v} A ⟶ topCommRingToCondensed.{u, v} B ↦
      topCommRingSectionEquiv B pt (φ.hom.app ⟨pt⟩
        ((topCommRingSectionEquiv A pt).symm (ContinuousMap.const pt a))) PUnit.unit) h
  simpa using happ

/-- Extensionality for morphisms between condensed commutative rings attached to topological
commutative rings, tested pointwise on `S`-sections. -/
theorem topCommRingToCondensed_hom_ext {A B : Type v} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    {φ ψ : topCommRingToCondensed.{u, v} A ⟶ topCommRingToCondensed.{u, v} B}
    (h : ∀ (S : CompHaus.{u}) (x : (topCommRingToCondensed.{u, v} A).obj.obj ⟨S⟩) (s : S),
      topCommRingSectionEquiv B S (φ.hom.app ⟨S⟩ x) s =
        topCommRingSectionEquiv B S (ψ.hom.app ⟨S⟩ x) s) :
    φ = ψ := by
  ext ⟨S⟩ x
  exact (topCommRingSectionEquiv B S).injective (ContinuousMap.ext (h S x))

/-- An injective continuous ring homomorphism induces a monomorphism of condensed commutative
rings. -/
theorem mono_topCommRingMapToCondensed {A B : Type v} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    (f : A →+* B) (hf : Continuous f) (hinj : Function.Injective f) :
    Mono (topCommRingMapToCondensed.{u, v} f hf) := by
  refine Sheaf.mono_of_injective _ fun ⟨S⟩ g₁ g₂ hg ↦ ?_
  have hs (s : S) :
      ((topCommRingSectionEquiv A S g₁) s : A) = ((topCommRingSectionEquiv A S g₂) s : A) := by
    refine hinj ?_
    change topCommRingSectionEquiv B S ((topCommRingMapToCondensed.{u, v} f hf).hom.app ⟨S⟩ g₁) s =
      topCommRingSectionEquiv B S ((topCommRingMapToCondensed.{u, v} f hf).hom.app ⟨S⟩ g₂) s
    exact congrArg (fun x ↦ topCommRingSectionEquiv B S x s) hg
  exact (topCommRingSectionEquiv A S).injective (ContinuousMap.ext hs)

/-- `topCommRingMapToCondensed f hf` is a monomorphism in condensed commutative rings if and only if
`f` is injective. -/
theorem mono_topCommRingMapToCondensed_iff {A B : Type v} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    (f : A →+* B) (hf : Continuous f) :
    Mono (topCommRingMapToCondensed.{u, v} f hf) ↔ Function.Injective f := by
  refine ⟨fun hmono a₁ a₂ ha ↦ ?_, fun hinj ↦ mono_topCommRingMapToCondensed f hf hinj⟩
  let R := ULift.{v} (Polynomial ℤ)
  let instTopR : TopologicalSpace R := ⊥
  have instDiscR : DiscreteTopology R := ⟨rfl⟩
  have instRingR : IsTopologicalRing R :=
    { continuous_add := continuous_of_discreteTopology
      continuous_mul := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  let ev (a : A) : R →+* A :=
    (Polynomial.eval₂RingHom (Int.castRingHom A) a).comp ULift.ringEquiv.toRingHom
  have hcomp :
      topCommRingMapToCondensed.{u, v} (ev a₁) continuous_of_discreteTopology ≫
          topCommRingMapToCondensed.{u, v} f hf =
        topCommRingMapToCondensed.{u, v} (ev a₂) continuous_of_discreteTopology ≫
          topCommRingMapToCondensed.{u, v} f hf := by
    rw [← topCommRingMapToCondensed_comp, ← topCommRingMapToCondensed_comp,
      topCommRingMapToCondensed_inj_iff]
    refine RingHom.ext fun p ↦ ?_
    change f (p.down.eval₂ (Int.castRingHom A) a₁) = f (p.down.eval₂ (Int.castRingHom A) a₂)
    rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [map_mul, map_pow, ha]
  have hev :
      topCommRingMapToCondensed.{u, v} (ev a₁) continuous_of_discreteTopology =
        topCommRingMapToCondensed.{u, v} (ev a₂) continuous_of_discreteTopology :=
    (cancel_mono (topCommRingMapToCondensed.{u, v} f hf)).mp hcomp
  rw [topCommRingMapToCondensed_inj_iff] at hev
  have hX := congrArg (fun φ : R →+* A ↦ φ (ULift.up Polynomial.X)) hev
  change Polynomial.eval₂ (Int.castRingHom A) a₁ Polynomial.X =
    Polynomial.eval₂ (Int.castRingHom A) a₂ Polynomial.X at hX
  simpa only [Polynomial.eval₂_X] using hX

/-- The condensed subring inclusion associated to a subring `R ≤ A` equipped with the subspace
topology. -/
noncomputable def topSubringInclusionToCondensed {A : Type v} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] (R : Subring A) :
    topCommRingToCondensed.{u, v} R ⟶ topCommRingToCondensed.{u, v} A :=
  topCommRingMapToCondensed.{u, v} R.subtype continuous_subtype_val

/-- The condensed inclusion `topSubringInclusionToCondensed R` is a monomorphism. -/
theorem mono_topSubringInclusionToCondensed {A : Type v} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] (R : Subring A) :
    Mono (topSubringInclusionToCondensed.{u, v} R) :=
  mono_topCommRingMapToCondensed.{u, v} R.subtype continuous_subtype_val Subtype.coe_injective

/-- Characterization of the sectionwise image of `topSubringInclusionToCondensed R`. -/
theorem mem_range_topSubringInclusionToCondensed_iff {A : Type v} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] (R : Subring A) (S : CompHaus.{u})
    (g : C(S, A)) :
    (topCommRingSectionEquiv A S).symm g ∈
        Set.range ((topSubringInclusionToCondensed.{u, v} R).hom.app ⟨S⟩) ↔
      ∀ s : S, g s ∈ R := by
  constructor
  · rintro ⟨x, hx⟩ s
    have hs : ((topCommRingSectionEquiv R S x) s : A) = g s :=
      congr_arg (fun y : C(S, A) ↦ y s) hx
    exact hs ▸ (topCommRingSectionEquiv R S x s).2
  · intro hg
    refine ⟨(topCommRingSectionEquiv R S).symm ⟨fun s ↦ ⟨g s, hg s⟩,
      g.continuous.subtype_mk hg⟩, ?_⟩
    rfl

/-- The subring of `C(S, A)` consisting of continuous maps landing pointwise in `R ≤ A`. -/
def topCommRingSectionSubring {A : Type v} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] (R : Subring A) (S : CompHaus.{u}) : Subring C(S, A) where
  carrier := {f : C(S, A) | ∀ s : S, f s ∈ R}
  mul_mem' ha hb s := R.mul_mem (ha s) (hb s)
  one_mem' _ := R.one_mem
  add_mem' ha hb s := R.add_mem (ha s) (hb s)
  zero_mem' _ := R.zero_mem
  neg_mem' ha s := R.neg_mem (ha s)

/-- Membership characterization for `topCommRingSectionSubring R S`. -/
theorem mem_topCommRingSectionSubring {A : Type v} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] (R : Subring A) (S : CompHaus.{u}) {f : C(S, A)} :
    f ∈ topCommRingSectionSubring R S ↔ ∀ s : S, f s ∈ R :=
  Iff.rfl

/-- Any section in `topCommRingSectionSubring R S` takes values in `R` at every point `s : S`. -/
theorem apply_mem_topCommRingSectionSubring {A : Type v} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] {R : Subring A} {S : CompHaus.{u}} {f : C(S, A)}
    (hf : f ∈ topCommRingSectionSubring R S) (s : S) : f s ∈ R :=
  hf s

/-- Inclusion of subrings induces inclusion of sectionwise subrings. -/
@[gcongr]
theorem topCommRingSectionSubring_mono {A : Type v} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] {R₁ R₂ : Subring A} (h : R₁ ≤ R₂) (S : CompHaus.{u}) :
    topCommRingSectionSubring R₁ S ≤ topCommRingSectionSubring R₂ S :=
  fun _ hf s ↦ h (hf s)

/-- The sectionwise subring of the top subring `⊤ ≤ A` is all of `C(S, A)`. -/
@[simp]
theorem topCommRingSectionSubring_top (A : Type v) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] (S : CompHaus.{u}) :
    topCommRingSectionSubring (⊤ : Subring A) S = ⊤ :=
  eq_top_iff.mpr fun _ _ _ ↦ trivial

/-- A constant continuous map with value in `R` lies in `topCommRingSectionSubring R S`. -/
theorem const_mem_topCommRingSectionSubring {A : Type v} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] {R : Subring A} (S : CompHaus.{u}) {a : A} (ha : a ∈ R) :
    ContinuousMap.const S a ∈ topCommRingSectionSubring R S :=
  fun _ ↦ ha

/-- Canonical ring isomorphism between the `S`-sections of `topCommRingToCondensed R` and
`topCommRingSectionSubring R S`. -/
noncomputable def topCommRingSubringSectionEquiv {A : Type v} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] (R : Subring A) (S : CompHaus.{u}) :
    ((topCommRingToCondensed.{u, v} R).obj.obj ⟨S⟩) ≃+* topCommRingSectionSubring R S where
  toFun x := ⟨⟨fun s ↦ (topCommRingSectionEquiv R S x s : A),
    continuous_subtype_val.comp (topCommRingSectionEquiv R S x).continuous⟩,
    fun s ↦ (topCommRingSectionEquiv R S x s).2⟩
  invFun f := (topCommRingSectionEquiv R S).symm
    ⟨fun s ↦ ⟨f.1 s, f.2 s⟩, f.1.continuous.subtype_mk f.2⟩
  left_inv x := by
    apply (topCommRingSectionEquiv R S).injective
    ext s
    rfl
  right_inv f := Subtype.ext <| ContinuousMap.ext fun _ ↦ rfl
  map_mul' _ _ := Subtype.ext <| ContinuousMap.ext fun _ ↦ rfl
  map_add' _ _ := Subtype.ext <| ContinuousMap.ext fun _ ↦ rfl

/-- Compatibility between `topCommRingSubringSectionEquiv` and `topSubringInclusionToCondensed`. -/
@[simp]
theorem coe_topCommRingSubringSectionEquiv_apply {A : Type v} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] (R : Subring A) (S : CompHaus.{u})
    (x : (topCommRingToCondensed.{u, v} R).obj.obj ⟨S⟩) (s : S) :
    ((topCommRingSubringSectionEquiv R S x : C(S, A)) s) =
      topCommRingSectionEquiv A S ((topSubringInclusionToCondensed.{u, v} R).hom.app ⟨S⟩ x) s := by
  rfl

/-- If `R` is integrally closed in `A`, then `topCommRingSectionSubring R S` is integrally closed
in `C(S, A)` for every `S : CompHaus.{u}`. -/
theorem isIntegrallyClosedIn_topCommRingSectionSubring {A : Type v} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] (R : Subring A) [IsIntegrallyClosedIn R A]
    (S : CompHaus.{u}) :
    IsIntegrallyClosedIn (topCommRingSectionSubring R S) C(S, A) := by
  refine Subring.isIntegrallyClosedIn_iff.mpr fun f hf s ↦ ?_
  let ev : C(S, A) →+* A :=
    { toFun g := g s
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }
  let evR : topCommRingSectionSubring R S →+* R :=
    (ev.comp (topCommRingSectionSubring R S).subtype).codRestrict R fun g ↦ g.2 s
  have hfs : IsIntegral R (f s) := hf.map_of_comp_eq evR ev rfl
  exact Subring.isIntegrallyClosedIn_iff.mp ‹IsIntegrallyClosedIn R A› hfs

end TopologicalCommRing

/-! ### 2. Canonical Huber Condensed Subring Filtration & Morphisms -/

section HuberFiltration

/-- The canonical condensed inclusion `A° ⟶ A`. -/
noncomputable def powerBoundedToRing (A : Type v) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [NonarchimedeanAddGroup A] :
    topCommRingToCondensed.{u, v} (powerBoundedSubring A) ⟶
      topCommRingToCondensed.{u, v} A :=
  topSubringInclusionToCondensed.{u, v} (powerBoundedSubring A)

variable {A : Type v} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

/-- The canonical condensed inclusion `A₀ ⟶ A⁺` for a compatible pair of definition
`P₀ : PairOfDefinition A` and Huber pair `P : Pair A` (`P₀.ringOfDefinition ≤ P.plus`). -/
noncomputable def ringOfDefToPlus [IsHuberRing A] (P₀ : PairOfDefinition A) (P : Pair A)
    (hP : P₀.ringOfDefinition ≤ P.plus) :
    topCommRingToCondensed.{u, v} P₀.ringOfDefinition ⟶
      topCommRingToCondensed.{u, v} P.plus :=
  topCommRingMapToCondensed.{u, v} (Subring.inclusion hP)
    (continuous_subtype_val.subtype_mk _)

/-- The canonical condensed inclusion `A⁺ ⟶ A°` into the condensed power-bounded subring. -/
noncomputable def plusToPowerBounded [IsHuberRing A] (P : Pair A) :
    topCommRingToCondensed.{u, v} P.plus ⟶
      topCommRingToCondensed.{u, v} (powerBoundedSubring A) :=
  topCommRingMapToCondensed.{u, v}
    (Subring.inclusion P.isRingOfIntegralElements.le_powerBoundedSubring)
    (continuous_subtype_val.subtype_mk _)

/-- The canonical condensed inclusion `A₀ ⟶ A`. -/
noncomputable def ringOfDefToRing (P₀ : PairOfDefinition A) :
    topCommRingToCondensed.{u, v} P₀.ringOfDefinition ⟶ topCommRingToCondensed.{u, v} A :=
  topSubringInclusionToCondensed.{u, v} P₀.ringOfDefinition

/-- The canonical condensed inclusion `A⁺ ⟶ A`. -/
noncomputable def plusToRing [IsHuberRing A] (P : Pair A) :
    topCommRingToCondensed.{u, v} P.plus ⟶ topCommRingToCondensed.{u, v} A :=
  topSubringInclusionToCondensed.{u, v} P.plus

/-- The canonical condensed inclusion `A₀ ⟶ A°` via `P₀.ringOfDefinition ≤ P.plus ≤ A°`. -/
noncomputable def ringOfDefToPowerBounded [IsHuberRing A] (P₀ : PairOfDefinition A) (P : Pair A)
    (hP : P₀.ringOfDefinition ≤ P.plus) :
    topCommRingToCondensed.{u, v} P₀.ringOfDefinition ⟶
      topCommRingToCondensed.{u, v} (powerBoundedSubring A) :=
  topCommRingMapToCondensed.{u, v}
    (Subring.inclusion (hP.trans P.isRingOfIntegralElements.le_powerBoundedSubring))
    (continuous_subtype_val.subtype_mk _)

/-- The condensed inclusion `ringOfDefToPlus P₀ P hP` is a monomorphism. -/
theorem mono_ringOfDefToPlus [IsHuberRing A] (P₀ : PairOfDefinition A) (P : Pair A)
    (hP : P₀.ringOfDefinition ≤ P.plus) : Mono (ringOfDefToPlus.{u, v} P₀ P hP) :=
  mono_topCommRingMapToCondensed _ _ (Subring.inclusion_injective hP)

/-- The condensed inclusion `plusToPowerBounded P` is a monomorphism. -/
theorem mono_plusToPowerBounded [IsHuberRing A] (P : Pair A) :
    Mono (plusToPowerBounded.{u, v} P) :=
  mono_topCommRingMapToCondensed _ _
    (Subring.inclusion_injective P.isRingOfIntegralElements.le_powerBoundedSubring)

/-- The condensed inclusion `powerBoundedToRing A` is a monomorphism. -/
theorem mono_powerBoundedToRing [NonarchimedeanAddGroup A] :
    Mono (powerBoundedToRing.{u, v} A) :=
  mono_topSubringInclusionToCondensed (powerBoundedSubring A)

/-- The condensed inclusion `ringOfDefToRing P₀` is a monomorphism. -/
theorem mono_ringOfDefToRing (P₀ : PairOfDefinition A) : Mono (ringOfDefToRing.{u, v} P₀) :=
  mono_topSubringInclusionToCondensed P₀.ringOfDefinition

/-- The condensed inclusion `plusToRing P` is a monomorphism. -/
theorem mono_plusToRing [IsHuberRing A] (P : Pair A) : Mono (plusToRing.{u, v} P) :=
  mono_topSubringInclusionToCondensed P.plus

/-- The condensed inclusion `ringOfDefToPowerBounded P₀ P hP` is a monomorphism. -/
theorem mono_ringOfDefToPowerBounded [IsHuberRing A] (P₀ : PairOfDefinition A) (P : Pair A)
    (hP : P₀.ringOfDefinition ≤ P.plus) :
    Mono (ringOfDefToPowerBounded.{u, v} P₀ P hP) :=
  mono_topCommRingMapToCondensed _ _
    (Subring.inclusion_injective (hP.trans P.isRingOfIntegralElements.le_powerBoundedSubring))

/-- Composition of `ringOfDefToPlus` and `plusToPowerBounded` equals `ringOfDefToPowerBounded`. -/
@[reassoc (attr := simp)]
theorem ringOfDefToPlus_comp_plusToPowerBounded [IsHuberRing A] (P₀ : PairOfDefinition A)
    (P : Pair A) (hP : P₀.ringOfDefinition ≤ P.plus) :
    ringOfDefToPlus.{u, v} P₀ P hP ≫ plusToPowerBounded.{u, v} P =
      ringOfDefToPowerBounded.{u, v} P₀ P hP := by
  ext ⟨S⟩ g; rfl

/-- Composition of `plusToPowerBounded` and `powerBoundedToRing` equals `plusToRing`. -/
@[reassoc (attr := simp)]
theorem plusToPowerBounded_comp_powerBoundedToRing [IsHuberRing A] (P : Pair A) :
    plusToPowerBounded.{u, v} P ≫ powerBoundedToRing.{u, v} A = plusToRing.{u, v} P := by
  ext ⟨S⟩ g; rfl

/-- Composition of `ringOfDefToPlus` and `plusToRing` equals `ringOfDefToRing`. -/
@[reassoc (attr := simp)]
theorem ringOfDefToPlus_comp_plusToRing [IsHuberRing A] (P₀ : PairOfDefinition A) (P : Pair A)
    (hP : P₀.ringOfDefinition ≤ P.plus) :
    ringOfDefToPlus.{u, v} P₀ P hP ≫ plusToRing.{u, v} P = ringOfDefToRing.{u, v} P₀ := by
  ext ⟨S⟩ g; rfl

/-- Composition of `ringOfDefToPowerBounded` and `powerBoundedToRing` equals `ringOfDefToRing`. -/
@[reassoc (attr := simp)]
theorem ringOfDefToPowerBounded_comp_powerBoundedToRing [IsHuberRing A]
    (P₀ : PairOfDefinition A) (P : Pair A) (hP : P₀.ringOfDefinition ≤ P.plus) :
    ringOfDefToPowerBounded.{u, v} P₀ P hP ≫ powerBoundedToRing.{u, v} A =
      ringOfDefToRing.{u, v} P₀ := by
  ext ⟨S⟩ g; rfl

/-! #### Functoriality on `TauCeti.Huber.Pair.Hom` -/

section PairHom

variable {A₁ A₂ A₃ : Type v}
  [CommRing A₁] [TopologicalSpace A₁] [IsTopologicalRing A₁] [IsHuberRing A₁]
  [CommRing A₂] [TopologicalSpace A₂] [IsTopologicalRing A₂] [IsHuberRing A₂]
  [CommRing A₃] [TopologicalSpace A₃] [IsTopologicalRing A₃] [IsHuberRing A₃]
  {P₁ : Pair A₁} {P₂ : Pair A₂} {P₃ : Pair A₃}

/-- The condensed ring morphism `topCommRingToCondensed A₁ ⟶ topCommRingToCondensed A₂`
induced by a Huber pair morphism `f : Pair.Hom P₁ P₂`. -/
noncomputable def pairHomToCondensedRingHom (f : Pair.Hom P₁ P₂) :
    topCommRingToCondensed.{u, v} A₁ ⟶ topCommRingToCondensed.{u, v} A₂ :=
  topCommRingMapToCondensed.{u, v} f.toRingHom f.continuous_toRingHom

/-- The condensed morphism `topCommRingToCondensed P₁.plus ⟶ topCommRingToCondensed P₂.plus`
induced by `f : Pair.Hom P₁ P₂`. -/
noncomputable def pairHomToCondensedPlusHom (f : Pair.Hom P₁ P₂) :
    topCommRingToCondensed.{u, v} P₁.plus ⟶ topCommRingToCondensed.{u, v} P₂.plus :=
  topCommRingMapToCondensed.{u, v}
    (f.toRingHom.restrict P₁.plus P₂.plus fun _ ha ↦ f.map_mem_plus _ ha)
    ((f.continuous_toRingHom.comp continuous_subtype_val).subtype_mk _)

/-- The condensed morphism on power-bounded subrings induced by a power-bounded-preserving
`f : Pair.Hom P₁ P₂`. -/
noncomputable def pairHomToCondensedPowerBoundedHom (f : Pair.Hom P₁ P₂)
    (hf : ∀ ⦃a : A₁⦄, IsPowerBounded a → IsPowerBounded (f.toRingHom a)) :
    topCommRingToCondensed.{u, v} (powerBoundedSubring A₁) ⟶
      topCommRingToCondensed.{u, v} (powerBoundedSubring A₂) :=
  topCommRingMapToCondensed.{u, v}
    (f.toRingHom.restrict (powerBoundedSubring A₁) (powerBoundedSubring A₂)
      fun _ ha ↦ mem_powerBoundedSubring.mpr (hf (mem_powerBoundedSubring.mp ha)))
    ((f.continuous_toRingHom.comp continuous_subtype_val).subtype_mk _)

/-- Identity law for `pairHomToCondensedRingHom`. -/
@[simp]
theorem pairHomToCondensedRingHom_id (P : Pair A₁) :
    pairHomToCondensedRingHom.{u, v} (Pair.Hom.id P) = 𝟙 (topCommRingToCondensed.{u, v} A₁) := by
  rw [pairHomToCondensedRingHom, ← topCommRingMapToCondensed_id, topCommRingMapToCondensed_inj_iff]
  exact Pair.Hom.toRingHom_id P

/-- Composition law for `pairHomToCondensedRingHom`. -/
@[simp]
theorem pairHomToCondensedRingHom_comp (g : Pair.Hom P₂ P₃) (f : Pair.Hom P₁ P₂) :
    pairHomToCondensedRingHom.{u, v} (g.comp f) =
      pairHomToCondensedRingHom.{u, v} f ≫ pairHomToCondensedRingHom.{u, v} g := by
  rw [pairHomToCondensedRingHom, pairHomToCondensedRingHom, pairHomToCondensedRingHom,
    ← topCommRingMapToCondensed_comp, topCommRingMapToCondensed_inj_iff]
  exact Pair.Hom.toRingHom_comp g f

/-- Identity law for `pairHomToCondensedPlusHom`. -/
@[simp]
theorem pairHomToCondensedPlusHom_id (P : Pair A₁) :
    pairHomToCondensedPlusHom.{u, v} (Pair.Hom.id P) =
      𝟙 (topCommRingToCondensed.{u, v} P.plus) := by
  refine topCommRingToCondensed_hom_ext fun S x s ↦ Subtype.ext ?_
  exact RingHom.congr_fun (Pair.Hom.toRingHom_id P) (topCommRingSectionEquiv _ S x s).1

/-- Composition law for `pairHomToCondensedPlusHom`. -/
@[simp]
theorem pairHomToCondensedPlusHom_comp (g : Pair.Hom P₂ P₃) (f : Pair.Hom P₁ P₂) :
    pairHomToCondensedPlusHom.{u, v} (g.comp f) =
      pairHomToCondensedPlusHom.{u, v} f ≫ pairHomToCondensedPlusHom.{u, v} g := by
  refine topCommRingToCondensed_hom_ext fun S x s ↦ Subtype.ext ?_
  exact RingHom.congr_fun (Pair.Hom.toRingHom_comp g f) (topCommRingSectionEquiv _ S x s).1

/-- Identity law for `pairHomToCondensedPowerBoundedHom`. -/
@[simp]
theorem pairHomToCondensedPowerBoundedHom_id (P : Pair A₁)
    (h : ∀ ⦃a : A₁⦄, IsPowerBounded a → IsPowerBounded ((Pair.Hom.id P).toRingHom a)) :
    pairHomToCondensedPowerBoundedHom.{u, v} (Pair.Hom.id P) h =
      𝟙 (topCommRingToCondensed.{u, v} (powerBoundedSubring A₁)) := by
  refine topCommRingToCondensed_hom_ext fun S x s ↦ Subtype.ext ?_
  exact RingHom.congr_fun (Pair.Hom.toRingHom_id P) (topCommRingSectionEquiv _ S x s).1

/-- Composition law for `pairHomToCondensedPowerBoundedHom`. -/
theorem pairHomToCondensedPowerBoundedHom_comp (g : Pair.Hom P₂ P₃) (f : Pair.Hom P₁ P₂)
    (hf : ∀ ⦃a : A₁⦄, IsPowerBounded a → IsPowerBounded (f.toRingHom a))
    (hg : ∀ ⦃b : A₂⦄, IsPowerBounded b → IsPowerBounded (g.toRingHom b)) :
    pairHomToCondensedPowerBoundedHom.{u, v} (g.comp f) (fun _ ha ↦ by
        rw [Pair.Hom.toRingHom_comp]; exact hg (hf ha)) =
      pairHomToCondensedPowerBoundedHom.{u, v} f hf ≫
        pairHomToCondensedPowerBoundedHom.{u, v} g hg := by
  refine topCommRingToCondensed_hom_ext fun S x s ↦ Subtype.ext ?_
  exact RingHom.congr_fun (Pair.Hom.toRingHom_comp g f) (topCommRingSectionEquiv _ S x s).1

/-- Naturality of `plusToRing` with respect to Huber pair morphisms. -/
@[reassoc]
theorem plusToRing_naturality (f : Pair.Hom P₁ P₂) :
    plusToRing.{u, v} P₁ ≫ pairHomToCondensedRingHom.{u, v} f =
      pairHomToCondensedPlusHom.{u, v} f ≫ plusToRing.{u, v} P₂ :=
  topCommRingToCondensed_hom_ext fun _ _ _ ↦ rfl

/-- Naturality of `plusToPowerBounded` with respect to power-bounded-preserving Huber pair
morphisms. -/
@[reassoc]
theorem plusToPowerBounded_naturality (f : Pair.Hom P₁ P₂)
    (hf : ∀ ⦃a : A₁⦄, IsPowerBounded a → IsPowerBounded (f.toRingHom a)) :
    plusToPowerBounded.{u, v} P₁ ≫ pairHomToCondensedPowerBoundedHom.{u, v} f hf =
      pairHomToCondensedPlusHom.{u, v} f ≫ plusToPowerBounded.{u, v} P₂ :=
  topCommRingToCondensed_hom_ext fun _ _ _ ↦ Subtype.ext rfl

/-- Naturality of `powerBoundedToRing` with respect to power-bounded-preserving Huber pair
morphisms. -/
@[reassoc]
theorem powerBoundedToRing_naturality (f : Pair.Hom P₁ P₂)
    (hf : ∀ ⦃a : A₁⦄, IsPowerBounded a → IsPowerBounded (f.toRingHom a)) :
    powerBoundedToRing.{u, v} A₁ ≫ pairHomToCondensedRingHom.{u, v} f =
      pairHomToCondensedPowerBoundedHom.{u, v} f hf ≫ powerBoundedToRing.{u, v} A₂ :=
  topCommRingToCondensed_hom_ext fun _ _ _ ↦ rfl

end PairHom

/-- When `A₁` is Tate, every morphism `f : Pair.Hom P₁ P₂` is automatically adic and induces a
morphism on condensed power-bounded subrings. -/
noncomputable def pairHomToCondensedPowerBoundedHomOfTate {A₁ A₂ : Type v}
    [CommRing A₁] [TopologicalSpace A₁] [IsTopologicalRing A₁] [IsTateRing A₁]
    [CommRing A₂] [TopologicalSpace A₂] [IsTopologicalRing A₂] [IsHuberRing A₂]
    {P₁ : Pair A₁} {P₂ : Pair A₂} (f : Pair.Hom P₁ P₂) :
    topCommRingToCondensed.{u, v} (powerBoundedSubring A₁) ⟶
      topCommRingToCondensed.{u, v} (powerBoundedSubring A₂) :=
  pairHomToCondensedPowerBoundedHom.{u, v} f fun _ ha ↦
    (IsAdicHom.of_isTateRing f.continuous_toRingHom).isPowerBounded_map ha

/-- Identity law for `pairHomToCondensedPowerBoundedHomOfTate`. -/
@[simp]
theorem pairHomToCondensedPowerBoundedHomOfTate_id {A₁ : Type v} [CommRing A₁]
    [TopologicalSpace A₁] [IsTopologicalRing A₁] [IsTateRing A₁] (P : Pair A₁) :
    pairHomToCondensedPowerBoundedHomOfTate.{u, v} (Pair.Hom.id P) =
      𝟙 (topCommRingToCondensed.{u, v} (powerBoundedSubring A₁)) :=
  pairHomToCondensedPowerBoundedHom_id P _

/-- Composition law for `pairHomToCondensedPowerBoundedHomOfTate`. -/
@[simp]
theorem pairHomToCondensedPowerBoundedHomOfTate_comp {A₁ A₂ A₃ : Type v}
    [CommRing A₁] [TopologicalSpace A₁] [IsTopologicalRing A₁] [IsTateRing A₁]
    [CommRing A₂] [TopologicalSpace A₂] [IsTopologicalRing A₂] [IsTateRing A₂]
    [CommRing A₃] [TopologicalSpace A₃] [IsTopologicalRing A₃] [IsHuberRing A₃]
    {P₁ : Pair A₁} {P₂ : Pair A₂} {P₃ : Pair A₃}
    (g : Pair.Hom P₂ P₃) (f : Pair.Hom P₁ P₂) :
    pairHomToCondensedPowerBoundedHomOfTate.{u, v} (g.comp f) =
      pairHomToCondensedPowerBoundedHomOfTate.{u, v} f ≫
        pairHomToCondensedPowerBoundedHomOfTate.{u, v} g :=
  pairHomToCondensedPowerBoundedHom_comp g f _ _

/-- Naturality of `plusToPowerBounded` with respect to Huber pair morphisms out of a Tate ring. -/
@[reassoc]
theorem plusToPowerBounded_naturality_ofTate {A₁ A₂ : Type v}
    [CommRing A₁] [TopologicalSpace A₁] [IsTopologicalRing A₁] [IsTateRing A₁]
    [CommRing A₂] [TopologicalSpace A₂] [IsTopologicalRing A₂] [IsHuberRing A₂]
    {P₁ : Pair A₁} {P₂ : Pair A₂} (f : Pair.Hom P₁ P₂) :
    plusToPowerBounded.{u, v} P₁ ≫ pairHomToCondensedPowerBoundedHomOfTate.{u, v} f =
      pairHomToCondensedPlusHom.{u, v} f ≫ plusToPowerBounded.{u, v} P₂ :=
  plusToPowerBounded_naturality f _

/-- Naturality of `powerBoundedToRing` with respect to Huber pair morphisms out of a Tate ring. -/
@[reassoc]
theorem powerBoundedToRing_naturality_ofTate {A₁ A₂ : Type v}
    [CommRing A₁] [TopologicalSpace A₁] [IsTopologicalRing A₁] [IsTateRing A₁]
    [CommRing A₂] [TopologicalSpace A₂] [IsTopologicalRing A₂] [IsHuberRing A₂]
    {P₁ : Pair A₁} {P₂ : Pair A₂} (f : Pair.Hom P₁ P₂) :
    powerBoundedToRing.{u, v} A₁ ≫ pairHomToCondensedRingHom.{u, v} f =
      pairHomToCondensedPowerBoundedHomOfTate.{u, v} f ≫ powerBoundedToRing.{u, v} A₂ :=
  powerBoundedToRing_naturality f _

end HuberFiltration

/-! ### 3. Sectionwise Subrings, Topologically Nilpotent Ideal & Integral Closure -/

section SectionSubrings

/-- The subring of `C(S, A)` consisting of pointwise power-bounded sections. -/
def sectionPowerBounded (A : Type v) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [NonarchimedeanAddGroup A] (S : CompHaus.{u}) : Subring C(S, A) :=
  topCommRingSectionSubring (powerBoundedSubring A) S

/-- Canonical ring isomorphism identifying `S`-sections of
`topCommRingToCondensed (powerBoundedSubring A)` with `sectionPowerBounded A S`. -/
noncomputable def sectionPowerBoundedEquiv (A : Type v) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [NonarchimedeanAddGroup A] (S : CompHaus.{u}) :
    ((topCommRingToCondensed.{u, v} (powerBoundedSubring A)).obj.obj ⟨S⟩) ≃+*
      sectionPowerBounded A S :=
  topCommRingSubringSectionEquiv (powerBoundedSubring A) S

/-- The ideal of pointwise topologically nilpotent sections inside `sectionPowerBounded A S`. -/
def sectionTopNilpotentIdeal (A : Type v) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [NonarchimedeanAddGroup A] (S : CompHaus.{u}) : Ideal (sectionPowerBounded A S) where
  carrier :=
    {f : sectionPowerBounded A S | ∀ s : S, IsTopologicallyNilpotent ((f : C(S, A)) s)}
  zero_mem' _ := IsTopologicallyNilpotent.zero
  add_mem' ha hb s := isTopologicallyNilpotent_add (ha s) (hb s)
  smul_mem' c _ hb s := (mem_powerBoundedSubring.mp (c.2 s)).isTopologicallyNilpotent_mul (hb s)

variable {A : Type v} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

/-- The subring of `C(S, A)` consisting of sections landing in `P₀.ringOfDefinition`. -/
def sectionRingOfDef (P₀ : PairOfDefinition A) (S : CompHaus.{u}) : Subring C(S, A) :=
  topCommRingSectionSubring P₀.ringOfDefinition S

/-- The subring of `C(S, A)` consisting of sections landing in `P.plus`. -/
def sectionPlus [IsHuberRing A] (P : Pair A) (S : CompHaus.{u}) : Subring C(S, A) :=
  topCommRingSectionSubring P.plus S

/-- Membership characterization for `sectionRingOfDef P₀ S`. -/
theorem mem_sectionRingOfDef_iff (P₀ : PairOfDefinition A) (S : CompHaus.{u})
    {f : C(S, A)} : f ∈ sectionRingOfDef P₀ S ↔ ∀ s : S, f s ∈ P₀.ringOfDefinition :=
  Iff.rfl

/-- Membership characterization for `sectionPlus P S`. -/
theorem mem_sectionPlus_iff [IsHuberRing A] (P : Pair A) (S : CompHaus.{u}) {f : C(S, A)} :
    f ∈ sectionPlus P S ↔ ∀ s : S, f s ∈ P.plus :=
  Iff.rfl

/-- Pointwise power-boundedness characterization for `sectionPowerBounded A S`. -/
theorem mem_sectionPowerBounded_iff [NonarchimedeanAddGroup A] (S : CompHaus.{u})
    {f : C(S, A)} :
    f ∈ sectionPowerBounded A S ↔ ∀ s : S, IsPowerBounded (f s) := by
  simp only [sectionPowerBounded, mem_topCommRingSectionSubring, mem_powerBoundedSubring]

/-- Membership characterization for `sectionPowerBounded A S` via `powerBoundedSubring A`. -/
theorem mem_sectionPowerBounded_iff_mem [NonarchimedeanAddGroup A] (S : CompHaus.{u})
    {f : C(S, A)} :
    f ∈ sectionPowerBounded A S ↔ ∀ s : S, f s ∈ powerBoundedSubring A :=
  Iff.rfl

/-- In a linearly topologized ring `A`, every continuous section on `S` is pointwise
power-bounded. -/
@[simp]
theorem sectionPowerBounded_eq_top [NonarchimedeanAddGroup A] [IsLinearTopology A A]
    (S : CompHaus.{u}) :
    sectionPowerBounded A S = ⊤ :=
  eq_top_iff.mpr fun _ _ s ↦ by
    simp only [powerBoundedSubring_eq_top]
    trivial

/-- Canonical ring isomorphism identifying `S`-sections of
`topCommRingToCondensed P₀.ringOfDefinition` with `sectionRingOfDef P₀ S`. -/
noncomputable def sectionRingOfDefEquiv (P₀ : PairOfDefinition A) (S : CompHaus.{u}) :
    ((topCommRingToCondensed.{u, v} P₀.ringOfDefinition).obj.obj ⟨S⟩) ≃+*
      sectionRingOfDef P₀ S :=
  topCommRingSubringSectionEquiv P₀.ringOfDefinition S

/-- Canonical ring isomorphism identifying `S`-sections of `topCommRingToCondensed P.plus` with
`sectionPlus P S`. -/
noncomputable def sectionPlusEquiv [IsHuberRing A] (P : Pair A) (S : CompHaus.{u}) :
    ((topCommRingToCondensed.{u, v} P.plus).obj.obj ⟨S⟩) ≃+* sectionPlus P S :=
  topCommRingSubringSectionEquiv P.plus S

/-- Compatibility between `sectionRingOfDefEquiv` and `ringOfDefToRing`. -/
@[simp]
theorem coe_sectionRingOfDefEquiv_apply (P₀ : PairOfDefinition A) (S : CompHaus.{u})
    (x : (topCommRingToCondensed.{u, v} P₀.ringOfDefinition).obj.obj ⟨S⟩) (s : S) :
    ((sectionRingOfDefEquiv P₀ S x : C(S, A)) s) =
      topCommRingSectionEquiv A S ((ringOfDefToRing.{u, v} P₀).hom.app ⟨S⟩ x) s := by
  rfl

/-- Compatibility between `sectionPlusEquiv` and `plusToRing`. -/
@[simp]
theorem coe_sectionPlusEquiv_apply [IsHuberRing A] (P : Pair A) (S : CompHaus.{u})
    (x : (topCommRingToCondensed.{u, v} P.plus).obj.obj ⟨S⟩) (s : S) :
    ((sectionPlusEquiv P S x : C(S, A)) s) =
      topCommRingSectionEquiv A S ((plusToRing.{u, v} P).hom.app ⟨S⟩ x) s := by
  rfl

/-- Compatibility between `sectionPowerBoundedEquiv` and `powerBoundedToRing`. -/
@[simp]
theorem coe_sectionPowerBoundedEquiv_apply [NonarchimedeanAddGroup A] (S : CompHaus.{u})
    (x : (topCommRingToCondensed.{u, v} (powerBoundedSubring A)).obj.obj ⟨S⟩) (s : S) :
    ((sectionPowerBoundedEquiv A S x : C(S, A)) s) =
      topCommRingSectionEquiv A S ((powerBoundedToRing.{u, v} A).hom.app ⟨S⟩ x) s := by
  rfl

/-- Membership characterization for `sectionTopNilpotentIdeal A S`. -/
theorem mem_sectionTopNilpotentIdeal_iff [NonarchimedeanAddGroup A] (S : CompHaus.{u})
    {f : sectionPowerBounded A S} :
    f ∈ sectionTopNilpotentIdeal A S ↔
      ∀ s : S, IsTopologicallyNilpotent ((f : C(S, A)) s) :=
  Iff.rfl

/-- Every constant section with topologically nilpotent value lifts to
`sectionTopNilpotentIdeal A S`. -/
theorem const_mem_sectionTopNilpotentIdeal [NonarchimedeanAddGroup A] (S : CompHaus.{u})
    {a : A} (ha : IsTopologicallyNilpotent a) :
    ∃ g ∈ sectionTopNilpotentIdeal A S, (g : C(S, A)) = ContinuousMap.const S a :=
  ⟨⟨ContinuousMap.const S a, fun _ ↦
    mem_powerBoundedSubring.mpr (IsPowerBounded.of_isTopologicallyNilpotent ha)⟩,
    fun _ ↦ ha, rfl⟩

/-- Left multiplication by a pointwise power-bounded section preserves
`sectionTopNilpotentIdeal`. -/
theorem sectionPowerBounded_mul_mem_sectionTopNilpotentIdeal [NonarchimedeanAddGroup A]
    (S : CompHaus.{u}) (c f : sectionPowerBounded A S) (hf : f ∈ sectionTopNilpotentIdeal A S) :
    c * f ∈ sectionTopNilpotentIdeal A S :=
  (sectionTopNilpotentIdeal A S).mul_mem_left c hf

/-- If a positive power of `f` lies in `sectionTopNilpotentIdeal A S`, then `f` lies in
`sectionTopNilpotentIdeal A S`. -/
theorem mem_sectionTopNilpotentIdeal_of_pow_mem [NonarchimedeanAddGroup A] (S : CompHaus.{u})
    {f : sectionPowerBounded A S} {n : ℕ} (hn : 0 < n)
    (hf : f ^ n ∈ sectionTopNilpotentIdeal A S) :
    f ∈ sectionTopNilpotentIdeal A S := by
  intro s
  have hpow : IsTopologicallyNilpotent (((f : C(S, A)) s) ^ n) := by
    simpa [Subring.coe_pow] using hf s
  exact IsTopologicallyNilpotent.of_pow hn.ne' hpow

/-- The sectionwise topologically nilpotent ideal `sectionTopNilpotentIdeal A S` is radical. -/
theorem radical_sectionTopNilpotentIdeal [NonarchimedeanAddGroup A] (S : CompHaus.{u}) :
    (sectionTopNilpotentIdeal A S).radical = sectionTopNilpotentIdeal A S := by
  refine le_antisymm ?_ Ideal.le_radical
  intro f ⟨n, hn⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [pow_zero] at hn
    simpa only [mul_one] using (sectionTopNilpotentIdeal A S).mul_mem_left f hn
  · exact mem_sectionTopNilpotentIdeal_of_pow_mem S hpos hn

/-- Every section in `sectionTopNilpotentIdeal A S` lies in `sectionPlus P S`. -/
theorem sectionTopNilpotentIdeal_le_sectionPlus [IsHuberRing A] (P : Pair A) (S : CompHaus.{u})
    {f : sectionPowerBounded A S} (hf : f ∈ sectionTopNilpotentIdeal A S) :
    (f : C(S, A)) ∈ sectionPlus P S := fun s ↦
  P.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent (hf s)

/-- Compatibility `P₀.ringOfDefinition ≤ P.plus` passes to `sectionRingOfDef ≤ sectionPlus`. -/
theorem sectionRingOfDef_le_sectionPlus [IsHuberRing A] (P₀ : PairOfDefinition A) (P : Pair A)
    (hP : P₀.ringOfDefinition ≤ P.plus) (S : CompHaus.{u}) :
    sectionRingOfDef P₀ S ≤ sectionPlus P S :=
  topCommRingSectionSubring_mono hP S

/-- Every section in `sectionPlus P S` is pointwise power-bounded. -/
theorem sectionPlus_le_sectionPowerBounded [IsHuberRing A] (P : Pair A) (S : CompHaus.{u}) :
    sectionPlus P S ≤ sectionPowerBounded A S :=
  topCommRingSectionSubring_mono P.isRingOfIntegralElements.le_powerBoundedSubring S

/-- The sectionwise integral-element subring `sectionPlus P S` is integrally closed in `C(S, A)`. -/
theorem isIntegrallyClosedIn_sectionPlus [IsHuberRing A] (P : Pair A) (S : CompHaus.{u}) :
    IsIntegrallyClosedIn (sectionPlus P S) C(S, A) :=
  have := P.isRingOfIntegralElements.isIntegrallyClosedIn
  isIntegrallyClosedIn_topCommRingSectionSubring P.plus S

/-- The sectionwise power-bounded subring `sectionPowerBounded A S` is integrally closed in
`C(S, A)`. -/
theorem isIntegrallyClosedIn_sectionPowerBounded [NonarchimedeanAddGroup A] (S : CompHaus.{u}) :
    IsIntegrallyClosedIn (sectionPowerBounded A S) C(S, A) :=
  have := isIntegrallyClosedIn_powerBoundedSubring (A := A)
  isIntegrallyClosedIn_topCommRingSectionSubring (powerBoundedSubring A) S

/-- For every Huber ring `A`, compatible pair of definition `P₀`, Huber pair `P`
(`P₀.ringOfDefinition ≤ P.plus`), and `S : CompHaus.{u}`:
1. `sectionRingOfDef P₀ S ≤ sectionPlus P S ≤ sectionPowerBounded A S`;
2. both `sectionPlus P S` and `sectionPowerBounded A S` are integrally closed in `C(S, A)`;
3. every element of `sectionTopNilpotentIdeal A S` lies in `sectionPlus P S`, and every pointwise
   topologically nilpotent continuous section lifts to `sectionTopNilpotentIdeal A S`;
4. the induced condensed inclusions `ringOfDefToPlus`, `plusToPowerBounded`, and
   `powerBoundedToRing` are monomorphisms. -/
theorem powerBoundedCondensed_integrallyClosed_subring [IsHuberRing A]
    (P₀ : PairOfDefinition A) (P : Pair A) (hP : P₀.ringOfDefinition ≤ P.plus)
    (S : CompHaus.{u}) :
    sectionRingOfDef P₀ S ≤ sectionPlus P S ∧
      sectionPlus P S ≤ sectionPowerBounded A S ∧
      (IsIntegrallyClosedIn (sectionPlus P S) C(S, A) ∧
        IsIntegrallyClosedIn (sectionPowerBounded A S) C(S, A)) ∧
      ((∀ f : sectionPowerBounded A S, f ∈ sectionTopNilpotentIdeal A S →
        (f : C(S, A)) ∈ sectionPlus P S) ∧
        (∀ f : C(S, A), (∀ s : S, IsTopologicallyNilpotent (f s)) →
          ∃ g ∈ sectionTopNilpotentIdeal A S, (g : C(S, A)) = f)) ∧
      (Mono (ringOfDefToPlus.{u, v} P₀ P hP) ∧ Mono (plusToPowerBounded.{u, v} P) ∧
        Mono (powerBoundedToRing.{u, v} A)) := by
  refine ⟨sectionRingOfDef_le_sectionPlus P₀ P hP S, sectionPlus_le_sectionPowerBounded P S,
    ⟨isIntegrallyClosedIn_sectionPlus P S, isIntegrallyClosedIn_sectionPowerBounded S⟩,
    ⟨fun f hf ↦ sectionTopNilpotentIdeal_le_sectionPlus P S hf, fun f hf ↦ ?_⟩,
    ⟨mono_ringOfDefToPlus P₀ P hP, mono_plusToPowerBounded P, mono_powerBoundedToRing⟩⟩
  have hpb : f ∈ sectionPowerBounded A S := fun s ↦
    mem_powerBoundedSubring.mpr (IsPowerBounded.of_isTopologicallyNilpotent (hf s))
  exact ⟨⟨f, hpb⟩, hf, rfl⟩

end SectionSubrings

/-! ### 4. Rational Localization Universal Property in `Cond(CommRing)` -/

section RationalLocalization

section SetNumerators

variable {A : Type v} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (P₀ : PairOfDefinition A) (T : Set A) (s : A) (S : Type v)
  [CommRing S] [Algebra A S] [IsLocalization.Away s S]
  (hden : P₀.HasDenominatorPower T s S)

/-- The condensed commutative ring associated to the completed rational localization `A⟨T/s⟩`. -/
noncomputable abbrev condensedRationalLoc : Condensed.{u} CommRingCat.{max u v} :=
  let _ := P₀.locUniformSpace T s S hden
  let _ := P₀.isUniformAddGroup_locUniformSpace T s S hden
  let _ := P₀.isTopologicalRing_locUniformSpace T s S hden
  topCommRingToCondensed.{u, v} (UniformSpace.Completion S)

/-- The canonical structure morphism `topCommRingToCondensed A ⟶ condensedRationalLoc`. -/
noncomputable def condensedToRationalLoc :
    topCommRingToCondensed.{u, v} A ⟶ condensedRationalLoc.{u, v} P₀ T s S hden :=
  let _ := P₀.locUniformSpace T s S hden
  let _ := P₀.isUniformAddGroup_locUniformSpace T s S hden
  let _ := P₀.isTopologicalRing_locUniformSpace T s S hden
  topCommRingMapToCondensed.{u, v} (P₀.toCompletionLoc T s S hden)
    (P₀.continuous_toCompletionLoc T s S hden)

/-- Composition of `condensedToRationalLoc` with `topCommRingMapToCondensed g hg`. -/
theorem condensedToRationalLoc_comp_map {B : Type v} [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B] :
    let _ := P₀.locUniformSpace T s S hden
    let _ := P₀.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P₀.isTopologicalRing_locUniformSpace T s S hden
    ∀ (g : UniformSpace.Completion S →+* B) (hg : Continuous g),
      condensedToRationalLoc.{u, v} P₀ T s S hden ≫ topCommRingMapToCondensed.{u, v} g hg =
        topCommRingMapToCondensed.{u, v}
          (g.comp (P₀.toCompletionLoc T s S hden))
          (hg.comp (P₀.continuous_toCompletionLoc T s S hden)) := by
  intro _ _ _ g hg
  exact (topCommRingMapToCondensed_comp g hg _ _).symm

/-- Uniqueness of continuous ring homomorphisms out of `A⟨T/s⟩` tested via condensed
morphisms. -/
theorem condensedRationalLoc_hom_ext_of_continuous {B : Type v} [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B] [T2Space B] :
    let _ := P₀.locUniformSpace T s S hden
    let _ := P₀.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P₀.isTopologicalRing_locUniformSpace T s S hden
    ∀ (g₁ g₂ : UniformSpace.Completion S →+* B) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂),
      condensedToRationalLoc.{u, v} P₀ T s S hden ≫ topCommRingMapToCondensed.{u, v} g₁ hg₁ =
        condensedToRationalLoc.{u, v} P₀ T s S hden ≫ topCommRingMapToCondensed.{u, v} g₂ hg₂ →
      topCommRingMapToCondensed.{u, v} g₁ hg₁ = topCommRingMapToCondensed.{u, v} g₂ hg₂ ∧
        g₁ = g₂ := by
  intro _ _ _ g₁ g₂ hg₁ hg₂ heq
  rw [condensedToRationalLoc_comp_map, condensedToRationalLoc_comp_map,
    topCommRingMapToCondensed_inj_iff] at heq
  have hg : g₁ = g₂ :=
    P₀.completion_locTopology_ringHom_ext_of_continuous T s S hden g₁ g₂ hg₁ hg₂ heq
  subst hg
  exact ⟨rfl, rfl⟩

/-- Universal property of `condensedRationalLoc` for arbitrary numerator sets `T`. -/
theorem condensedRationalLoc_universalProperty_of_isBounded {B : Type v} [CommRing B]
    [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B] [CompleteSpace B] [T0Space B]
    (f : A →+* B) (hf : Continuous f) (hs : IsUnit (f s))
    (hpow : IsBounded (Submonoid.closure ((fun t ↦ f t * ↑hs.unit⁻¹) '' T) : Set B)) :
    let _ := P₀.locUniformSpace T s S hden
    let _ := P₀.isUniformAddGroup_locUniformSpace T s S hden
    let _ := P₀.isTopologicalRing_locUniformSpace T s S hden
    ∃! g : UniformSpace.Completion S →+* B,
      ∃ hg : Continuous g,
        condensedToRationalLoc.{u, v} P₀ T s S hden ≫
            topCommRingMapToCondensed.{u, v} g hg =
          topCommRingMapToCondensed.{u, v} f hf := by
  let instU := P₀.locUniformSpace T s S hden
  have instAdd := P₀.isUniformAddGroup_locUniformSpace T s S hden
  have instTop := P₀.isTopologicalRing_locUniformSpace T s S hden
  obtain ⟨g, ⟨hg, hgf⟩, huniq⟩ :=
    P₀.existsUnique_continuous_ringHom_completion_locTopology_of_isBounded_submonoidClosure
      T s S hden hf.continuousAt hs hpow
  refine ⟨g, ⟨hg, ?_⟩, fun g' ⟨hg', hg'f⟩ ↦ huniq g' ⟨hg', ?_⟩⟩
  · rw [condensedToRationalLoc_comp_map, topCommRingMapToCondensed_inj_iff]
    exact hgf
  · rw [condensedToRationalLoc_comp_map, topCommRingMapToCondensed_inj_iff] at hg'f
    exact hg'f

end SetNumerators

section FinsetNumerators

variable {A : Type v} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (P₀ : PairOfDefinition A)

/-- Universal property of `condensedRationalLoc` in `Condensed CommRingCat` for finite numerator
sets `T : Finset A`. -/
theorem condensedRationalLoc_universalProperty (T : Finset A) (s : A) (S : Type v)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : P₀.HasDenominatorPower (T : Set A) s S)
    {B : Type v} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B]
    [CompleteSpace B] [T0Space B]
    (f : A →+* B) (hf : Continuous f) (hs : IsUnit (f s))
    (hpow : ∀ t ∈ T, IsPowerBounded (f t * ↑hs.unit⁻¹)) :
    let _ := P₀.locUniformSpace (T : Set A) s S hden
    let _ := P₀.isUniformAddGroup_locUniformSpace (T : Set A) s S hden
    let _ := P₀.isTopologicalRing_locUniformSpace (T : Set A) s S hden
    ∃! g : UniformSpace.Completion S →+* B,
      ∃ hg : Continuous g,
        condensedToRationalLoc.{u, v} P₀ (T : Set A) s S hden ≫
            topCommRingMapToCondensed.{u, v} g hg =
          topCommRingMapToCondensed.{u, v} f hf := by
  let instU := P₀.locUniformSpace (T : Set A) s S hden
  have instAdd := P₀.isUniformAddGroup_locUniformSpace (T : Set A) s S hden
  have instTop := P₀.isTopologicalRing_locUniformSpace (T : Set A) s S hden
  obtain ⟨g, ⟨hg, hgf⟩, huniq⟩ :=
    P₀.existsUnique_continuous_ringHom_completion_locTopology
      T s S hden hf.continuousAt hs hpow
  refine ⟨g, ⟨hg, ?_⟩, fun g' ⟨hg', hg'f⟩ ↦ huniq g' ⟨hg', ?_⟩⟩
  · rw [condensedToRationalLoc_comp_map, topCommRingMapToCondensed_inj_iff]
    exact hgf
  · rw [condensedToRationalLoc_comp_map, topCommRingMapToCondensed_inj_iff] at hg'f
    exact hg'f

/-- The unique continuous ring homomorphism `A⟨T/s⟩ →+* B` supplied by the universal property of
`condensedRationalLoc`. -/
noncomputable def condensedRationalLocLiftRingHom (T : Finset A) (s : A)
    (S : Type v) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : P₀.HasDenominatorPower (T : Set A) s S)
    {B : Type v} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B]
    [CompleteSpace B] [T0Space B]
    (f : A →+* B) (hf : Continuous f) (hs : IsUnit (f s))
    (hpow : ∀ t ∈ T, IsPowerBounded (f t * ↑hs.unit⁻¹)) :
    let _ := P₀.locUniformSpace (T : Set A) s S hden
    let _ := P₀.isUniformAddGroup_locUniformSpace (T : Set A) s S hden
    let _ := P₀.isTopologicalRing_locUniformSpace (T : Set A) s S hden
    UniformSpace.Completion S →+* B :=
  let _ := P₀.locUniformSpace (T : Set A) s S hden
  let _ := P₀.isUniformAddGroup_locUniformSpace (T : Set A) s S hden
  let _ := P₀.isTopologicalRing_locUniformSpace (T : Set A) s S hden
  (P₀.existsUnique_continuous_ringHom_completion_locTopology
    T s S hden hf.continuousAt hs hpow).choose

/-- Continuity of `condensedRationalLocLiftRingHom`. -/
theorem continuous_condensedRationalLocLiftRingHom (T : Finset A) (s : A)
    (S : Type v) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : P₀.HasDenominatorPower (T : Set A) s S)
    {B : Type v} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B]
    [CompleteSpace B] [T0Space B]
    (f : A →+* B) (hf : Continuous f) (hs : IsUnit (f s))
    (hpow : ∀ t ∈ T, IsPowerBounded (f t * ↑hs.unit⁻¹)) :
    let _ := P₀.locUniformSpace (T : Set A) s S hden
    let _ := P₀.isUniformAddGroup_locUniformSpace (T : Set A) s S hden
    let _ := P₀.isTopologicalRing_locUniformSpace (T : Set A) s S hden
    Continuous (condensedRationalLocLiftRingHom P₀ T s S hden f hf hs hpow) :=
  let _ := P₀.locUniformSpace (T : Set A) s S hden
  let _ := P₀.isUniformAddGroup_locUniformSpace (T : Set A) s S hden
  let _ := P₀.isTopologicalRing_locUniformSpace (T : Set A) s S hden
  (P₀.existsUnique_continuous_ringHom_completion_locTopology
    T s S hden hf.continuousAt hs hpow).choose_spec.1.1

/-- The unique condensed morphism `condensedRationalLoc P₀ T s S hden ⟶ topCommRingToCondensed B`
extending `topCommRingMapToCondensed f hf`. -/
noncomputable def condensedRationalLocLift (T : Finset A) (s : A) (S : Type v)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : P₀.HasDenominatorPower (T : Set A) s S)
    {B : Type v} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B]
    [CompleteSpace B] [T0Space B]
    (f : A →+* B) (hf : Continuous f) (hs : IsUnit (f s))
    (hpow : ∀ t ∈ T, IsPowerBounded (f t * ↑hs.unit⁻¹)) :
    condensedRationalLoc.{u, v} P₀ (T : Set A) s S hden ⟶
      topCommRingToCondensed.{u, v} B :=
  let _ := P₀.locUniformSpace (T : Set A) s S hden
  let _ := P₀.isUniformAddGroup_locUniformSpace (T : Set A) s S hden
  let _ := P₀.isTopologicalRing_locUniformSpace (T : Set A) s S hden
  topCommRingMapToCondensed.{u, v}
    (condensedRationalLocLiftRingHom P₀ T s S hden f hf hs hpow)
    (continuous_condensedRationalLocLiftRingHom P₀ T s S hden f hf hs hpow)

/-- Composition of `condensedToRationalLoc` with `condensedRationalLocLift` recovers
`topCommRingMapToCondensed f hf`. -/
@[reassoc (attr := simp)]
theorem condensedToRationalLoc_comp_lift (T : Finset A) (s : A) (S : Type v)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : P₀.HasDenominatorPower (T : Set A) s S)
    {B : Type v} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B]
    [CompleteSpace B] [T0Space B]
    (f : A →+* B) (hf : Continuous f) (hs : IsUnit (f s))
    (hpow : ∀ t ∈ T, IsPowerBounded (f t * ↑hs.unit⁻¹)) :
    condensedToRationalLoc.{u, v} P₀ (T : Set A) s S hden ≫
        condensedRationalLocLift.{u, v} P₀ T s S hden f hf hs hpow =
      topCommRingMapToCondensed.{u, v} f hf := by
  let instU := P₀.locUniformSpace (T : Set A) s S hden
  have instAdd := P₀.isUniformAddGroup_locUniformSpace (T : Set A) s S hden
  have instTop := P₀.isTopologicalRing_locUniformSpace (T : Set A) s S hden
  have hcomp := (P₀.existsUnique_continuous_ringHom_completion_locTopology
    T s S hden hf.continuousAt hs hpow).choose_spec.1.2
  rw [condensedRationalLocLift, condensedToRationalLoc_comp_map, topCommRingMapToCondensed_inj_iff]
  exact hcomp

/-- Uniqueness of the condensed lift `condensedRationalLocLift` among condensed morphisms induced
by continuous ring homomorphisms. -/
theorem condensedRationalLoc_lift_unique (T : Finset A) (s : A) (S : Type v)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : P₀.HasDenominatorPower (T : Set A) s S)
    {B : Type v} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B]
    [CompleteSpace B] [T0Space B]
    (f : A →+* B) (hf : Continuous f) (hs : IsUnit (f s))
    (hpow : ∀ t ∈ T, IsPowerBounded (f t * ↑hs.unit⁻¹)) :
    let _ := P₀.locUniformSpace (T : Set A) s S hden
    let _ := P₀.isUniformAddGroup_locUniformSpace (T : Set A) s S hden
    let _ := P₀.isTopologicalRing_locUniformSpace (T : Set A) s S hden
    ∀ (g : UniformSpace.Completion S →+* B) (hg : Continuous g),
      condensedToRationalLoc.{u, v} P₀ (T : Set A) s S hden ≫
          topCommRingMapToCondensed.{u, v} g hg =
        topCommRingMapToCondensed.{u, v} f hf →
      topCommRingMapToCondensed.{u, v} g hg =
        condensedRationalLocLift.{u, v} P₀ T s S hden f hf hs hpow := by
  intro _ _ _ g hg heq
  have hg_eq : g = condensedRationalLocLiftRingHom P₀ T s S hden f hf hs hpow := by
    refine (P₀.existsUnique_continuous_ringHom_completion_locTopology
      T s S hden hf.continuousAt hs hpow).choose_spec.2 g ⟨hg, ?_⟩
    rw [condensedToRationalLoc_comp_map, topCommRingMapToCondensed_inj_iff] at heq
    exact heq
  subst hg_eq
  rfl

/-- Naturality of `condensedRationalLocLift` under post-composition with a continuous ring
homomorphism `h : B →+* C`. -/
theorem condensedRationalLoc_lift_naturality (T : Finset A) (s : A) (S : Type v)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : P₀.HasDenominatorPower (T : Set A) s S)
    {B C : Type v} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B]
    [CompleteSpace B] [T0Space B] [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [NonarchimedeanRing C] [CompleteSpace C] [T0Space C]
    (f : A →+* B) (hf : Continuous f) (hs : IsUnit (f s))
    (hpow : ∀ t ∈ T, IsPowerBounded (f t * ↑hs.unit⁻¹))
    (h : B →+* C) (hh : Continuous h)
    (hpow' : ∀ t ∈ T, IsPowerBounded ((h.comp f) t * ↑(hs.map h).unit⁻¹)) :
    condensedRationalLocLift.{u, v} P₀ T s S hden f hf hs hpow ≫
        topCommRingMapToCondensed.{u, v} h hh =
      condensedRationalLocLift.{u, v} P₀ T s S hden (h.comp f) (hh.comp hf)
        (hs.map h) hpow' := by
  let instU := P₀.locUniformSpace (T : Set A) s S hden
  have instAdd := P₀.isUniformAddGroup_locUniformSpace (T : Set A) s S hden
  have instTop := P₀.isTopologicalRing_locUniformSpace (T : Set A) s S hden
  have hcomp :
      condensedToRationalLoc.{u, v} P₀ (T : Set A) s S hden ≫
          topCommRingMapToCondensed.{u, v}
            (h.comp (condensedRationalLocLiftRingHom P₀ T s S hden f hf hs hpow))
            (hh.comp (continuous_condensedRationalLocLiftRingHom P₀ T s S hden f hf hs hpow)) =
        topCommRingMapToCondensed.{u, v} (h.comp f) (hh.comp hf) := by
    rw [topCommRingMapToCondensed_comp, ← Category.assoc]
    change (condensedToRationalLoc.{u, v} P₀ (T : Set A) s S hden ≫
        condensedRationalLocLift.{u, v} P₀ T s S hden f hf hs hpow) ≫
      topCommRingMapToCondensed.{u, v} h hh =
        topCommRingMapToCondensed.{u, v} (h.comp f) (hh.comp hf)
    rw [condensedToRationalLoc_comp_lift, ← topCommRingMapToCondensed_comp]
  have huniq := condensedRationalLoc_lift_unique.{u, v} P₀ T s S hden (h.comp f) (hh.comp hf)
    (hs.map h) hpow'
    (h.comp (condensedRationalLocLiftRingHom P₀ T s S hden f hf hs hpow))
    (hh.comp (continuous_condensedRationalLocLiftRingHom P₀ T s S hden f hf hs hpow)) hcomp
  rw [← huniq]
  exact topCommRingMapToCondensed_comp h hh
    (condensedRationalLocLiftRingHom P₀ T s S hden f hf hs hpow)
    (continuous_condensedRationalLocLiftRingHom P₀ T s S hden f hf hs hpow)

end FinsetNumerators

end RationalLocalization

/-! ### 5. Concrete Discrete and `p`-adic Specializations -/

section ConcreteExamples

/-- For every discrete topological commutative ring `R`, `sectionPlus (Pair.discrete R) S = ⊤`. -/
@[simp]
theorem condensedHuber_discrete_sectionPlus_eq_top (R : Type v) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [DiscreteTopology R] (S : CompHaus.{u}) :
    sectionPlus (Pair.discrete R) S = ⊤ :=
  eq_top_iff.mpr fun _ _ _ ↦ by simp only [Pair.discrete_plus]; trivial

private theorem condensedHuber_padicField_p_isTopologicallyNilpotent (p : ℕ) [Fact p.Prime] :
    IsTopologicallyNilpotent (p : ℚ_[p]) :=
  Padic.isPseudoUniformizer_p.isTopologicallyNilpotent

private theorem condensedHuber_padicField_p_mem_plus (p : ℕ) [Fact p.Prime] :
    (p : ℚ_[p]) ∈ (Pair.powerBounded ℚ_[p]).plus :=
  (Pair.powerBounded ℚ_[p]).isRingOfIntegralElements.mem_of_isTopologicallyNilpotent
    (condensedHuber_padicField_p_isTopologicallyNilpotent p)

/-- The constant section `p` belongs to `sectionTopNilpotentIdeal ℚ_[p] S` for every
`S : CompHaus.{u}`. -/
theorem condensedHuber_padicField_p_mem_sectionTopNilpotentIdeal (p : ℕ) [Fact p.Prime]
    (S : CompHaus.{u}) :
    ∃ g ∈ sectionTopNilpotentIdeal ℚ_[p] S,
      (g : C(S, ℚ_[p])) = ContinuousMap.const S (p : ℚ_[p]) :=
  const_mem_sectionTopNilpotentIdeal S (condensedHuber_padicField_p_isTopologicallyNilpotent p)

/-- In `ℚ_[p]`, `p⁻¹` is not power-bounded because `‖(p : ℚ_[p])⁻¹‖ = p > 1`. -/
theorem condensedHuber_padicField_inv_p_not_isPowerBounded (p : ℕ) [Fact p.Prime] :
    ¬ IsPowerBounded ((p : ℚ_[p])⁻¹) := by
  rw [isPowerBounded_iff_norm_le_one, norm_inv, Padic.norm_p, inv_inv]
  have hp : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  linarith

/-- The power-bounded subring `powerBoundedSubring ℚ_[p]` is a strict subring of `ℚ_[p]`. -/
theorem condensedHuber_padicField_powerBounded_lt_top (p : ℕ) [Fact p.Prime] :
    powerBoundedSubring ℚ_[p] < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  apply condensedHuber_padicField_inv_p_not_isPowerBounded p
  rw [← mem_powerBoundedSubring, htop]
  trivial

/-- Over the terminal compact Hausdorff space `*`, `sectionPowerBounded ℚ_[p] *` is strictly
smaller than `C(*, ℚ_[p])`. -/
theorem condensedHuber_padicField_sectionPowerBounded_lt_top (p : ℕ) [Fact p.Prime] :
    sectionPowerBounded ℚ_[p] (CompHaus.of PUnit.{u + 1}) < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  apply condensedHuber_padicField_inv_p_not_isPowerBounded p
  let f₀ : C(CompHaus.of PUnit.{u + 1}, ℚ_[p]) :=
    ContinuousMap.const (CompHaus.of PUnit.{u + 1}) ((p : ℚ_[p])⁻¹)
  have hmem : f₀ ∈ sectionPowerBounded ℚ_[p] (CompHaus.of PUnit.{u + 1}) := by
    rw [htop]
    trivial
  exact (mem_sectionPowerBounded_iff (CompHaus.of PUnit.{u + 1})).mp hmem PUnit.unit

/-- The global sections of `topCommRingToCondensed (Pair.powerBounded ℚ_[p]).plus` are
nontrivial, and `p` is a nonzero element of `(Pair.powerBounded ℚ_[p]).plus`. -/
theorem condensedHuber_padicField_condensedPlus_nontrivial (p : ℕ) [Fact p.Prime] :
    Nontrivial ((topCommRingToCondensed.{u, 0} (Pair.powerBounded ℚ_[p]).plus).obj.obj
      ⟨CompHaus.of PUnit.{u + 1}⟩) ∧
      ((p : ℚ_[p]) ≠ 0 ∧ (p : ℚ_[p]) ∈ (Pair.powerBounded ℚ_[p]).plus) :=
  ⟨nontrivial_topCommRingToCondensed_section.{u, 0} _ (CompHaus.of PUnit.{u + 1}),
    by exact_mod_cast (Fact.out : p.Prime).ne_zero,
    condensedHuber_padicField_p_mem_plus p⟩

-- Non-vacuity sanity checks on discrete `ℤ` and non-discrete Tate `ℚ_[p]`.
example (S : CompHaus.{u}) :
    (PairOfDefinition.discrete ℤ).ringOfDefinition = ⊤ ∧
      (Pair.discrete ℤ).plus = ⊤ ∧
      powerBoundedSubring ℤ = ⊤ ∧
      sectionPlus (Pair.discrete ℤ) S = ⊤ :=
  ⟨PairOfDefinition.discrete_ringOfDefinition ℤ, Pair.discrete_plus,
    powerBoundedSubring_eq_top, condensedHuber_discrete_sectionPlus_eq_top ℤ S⟩

example (p : ℕ) [Fact p.Prime] (S : CompHaus.{u}) :
    IsTateRing ℚ_[p] ∧
      (Padic.pairOfDefinition (p := p)).ringOfDefinition ≤ (Pair.powerBounded ℚ_[p]).plus ∧
      sectionPowerBounded ℚ_[p] (CompHaus.of PUnit.{u + 1}) < ⊤ ∧
      Nontrivial ((topCommRingToCondensed.{u, 0} (Pair.powerBounded ℚ_[p]).plus).obj.obj
        ⟨CompHaus.of PUnit.{u + 1}⟩) ∧
      (sectionRingOfDef (Padic.pairOfDefinition (p := p)) S ≤
          sectionPlus (Pair.powerBounded ℚ_[p]) S ∧
        sectionPlus (Pair.powerBounded ℚ_[p]) S ≤ sectionPowerBounded ℚ_[p] S) := by
  have hle : (Padic.pairOfDefinition (p := p)).ringOfDefinition ≤
      (Pair.powerBounded ℚ_[p]).plus := by
    rw [Pair.powerBounded_plus]
    exact Padic.pairOfDefinition.le_powerBoundedSubring
  refine ⟨inferInstance, hle, condensedHuber_padicField_sectionPowerBounded_lt_top p,
    (condensedHuber_padicField_condensedPlus_nontrivial p).1,
    sectionRingOfDef_le_sectionPlus _ _ hle S, sectionPlus_le_sectionPowerBounded _ S⟩

end ConcreteExamples

end PaperLib.Condensed.CondensedRing

end
