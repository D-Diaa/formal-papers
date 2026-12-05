module

public import PaperLib.CategoryTheory.Limits.Coimage
public import PaperLib.CategoryTheory.RegularCategory.ProperFactorization
public import Mathlib.Algebra.Category.Grp.FiniteGrp
public import Mathlib.Algebra.Field.Rat
public import Mathlib.CategoryTheory.FinCategory.Basic
public import Mathlib.CategoryTheory.FintypeCat

import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.Lattice

/-!
# Locally Finite Categories and Categorical Hom-Counting

This module develops locally finite categories (`PaperLib.CategoryTheory.IsLocallyFinite`),
Lovász's mutual monomorphism and mutual epimorphism lemma, combinatorial categories
(`PaperLib.CategoryTheory.IsCombinatorial`), Lovász's direct-product cancellation law, Pultr's
hom-set fiber decomposition and combinatoriality theorems via categorical images and Pultr quotient
morphisms (`PaperLib.CategoryTheory.IsPultrQuotient`), finite epimorphic sieve inclusion–exclusion
via wide pushouts, and the combinatoriality theorems of Dawar–Jakl–Reggio and Reggio for categories
equipped with proper factorization systems. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.IsLocallyFinite`, `PaperLib.CategoryTheory.isLocallyFinite_iff`,
  `PaperLib.CategoryTheory.finite_iso`, `PaperLib.CategoryTheory.finite_aut`: locally finite
  categories and finiteness of isomorphism and automorphism types.
- `PaperLib.CategoryTheory.IsCombinatorial`, `PaperLib.CategoryTheory.isCombinatorial_iff`:
  combinatorial categories in which incoming hom-set cardinalities determine objects up to
  isomorphism.
- `PaperLib.CategoryTheory.IsPultrQuotient`, `PaperLib.CategoryTheory.isPultrQuotient_iff`:
  Pultr quotient morphisms `e : X ⟶ Y` characterized by `(Y, 𝟙 Y, e)` being a categorical image.

## Main results

- `PaperLib.CategoryTheory.IsLocallyFinite.of_fullyFaithful`,
  `PaperLib.CategoryTheory.IsLocallyFinite.of_equivalence`,
  `PaperLib.CategoryTheory.isLocallyFinite_iff_of_equivalence`: closure of local finiteness under
  faithful functors, equivalences, opposites, binary products, and functor categories `J ⥤ D`
  from finite categories, with instances on finite categories, thin categories, `FintypeCat`, and
  `FiniteGrp`.
- `PaperLib.CategoryTheory.isIso_of_endo_mono`, `PaperLib.CategoryTheory.isIso_of_endo_epi`,
  `PaperLib.CategoryTheory.isIso_of_mono_of_mono`,
  `PaperLib.CategoryTheory.isIso_and_isIso_of_mono_of_mono`,
  `PaperLib.CategoryTheory.nonempty_iso_of_mono_of_mono`,
  `PaperLib.CategoryTheory.isIso_of_epi_of_epi`,
  `PaperLib.CategoryTheory.isIso_and_isIso_of_epi_of_epi`,
  `PaperLib.CategoryTheory.nonempty_iso_of_epi_of_epi`,
  `PaperLib.CategoryTheory.endo_mono_iff_isIso`,
  `PaperLib.CategoryTheory.endo_epi_iff_isIso`,
  `PaperLib.CategoryTheory.endo_extremalEpi_iff_isIso`: Lovász's mutual monomorphism and mutual
  epimorphism lemma and endomorphism characterizations.
- `PaperLib.CategoryTheory.natCard_hom_eq_of_iso`,
  `PaperLib.CategoryTheory.IsCombinatorial.nonempty_iso_iff_forall_natCard_hom_eq`,
  `PaperLib.CategoryTheory.IsCombinatorial.of_equivalence`,
  `PaperLib.CategoryTheory.isCombinatorial_iff_of_equivalence`,
  `PaperLib.CategoryTheory.IsCombinatorial.nonempty_iso_of_prod_iso'`,
  `PaperLib.CategoryTheory.IsCombinatorial.nonempty_iso_of_prod_iso`,
  `PaperLib.CategoryTheory.isCombinatorial_of_partialOrder`: equivalence invariance, Lovász's
  direct-product cancellation law, and thin/`FintypeCat` combinatoriality instances.
- `PaperLib.CategoryTheory.IsPultrQuotient.of_isImage`,
  `PaperLib.CategoryTheory.IsPultrQuotient.extremalEpi`,
  `PaperLib.CategoryTheory.finite_isomorphismClasses_extremalEpi_mono`,
  `PaperLib.CategoryTheory.pultr_natCard_hom_eq_sum`,
  `PaperLib.CategoryTheory.exists_extremalEpi_not_isIso_mono_natCard_ne`,
  `PaperLib.CategoryTheory.isCombinatorial_of_finite_subobject`,
  `PaperLib.CategoryTheory.isCombinatorial_of_pultrQuotient_epi`,
  `PaperLib.CategoryTheory.isCombinatorial_of_wellFoundedLT_quotientObject`,
  `PaperLib.CategoryTheory.isCombinatorial_of_pultrQuotient_epi_of_wellFoundedLT`: Pultr's
  hom-set fiber decomposition formula and combinatoriality theorems, instantiated on `FiniteGrp`.
- `PaperLib.CategoryTheory.natCard_hom_not_factors_eq_sum`,
  `PaperLib.CategoryTheory.natCard_hom_not_factors_eq`,
  `PaperLib.CategoryTheory.isCombinatorial_of_isProperFactorization_of_hasPushout_epi`,
  `PaperLib.CategoryTheory.isCombinatorial_of_isProperFactorization_of_hasPushouts`,
  `PaperLib.CategoryTheory.exists_mem_left_not_isIso_mem_right_natCard_ne`,
  `PaperLib.CategoryTheory.isCombinatorial_of_isProperFactorization_of_isQuotientWellFounded`,
  `PaperLib.CategoryTheory.isCombinatorial_fin2_via_reggio`: finite epimorphic sieve
  inclusion–exclusion, the Dawar–Jakl–Reggio and Reggio theorems, and `Fin 2` benchmark.

## References

- László Lovász, *Operations with structures*, Acta Mathematica Academiae Scientiarum Hungaricae
  18 (1967), 321–328, DOI `10.1007/bf02280291`.
- László Lovász, *Direct product in locally finite categories*, Acta Scientiarum Mathematicarum
  33 (1972), 319–322, zbMATH `0251.18004`.
- Aleš Pultr, *Isomorphism types of objects in categories determined by numbers of morphisms*,
  Acta Scientiarum Mathematicarum 35 (1973), 155–160, zbMATH `0278.18001`.
- Pavol Hell and Jaroslav Nešetřil, *Graphs and Homomorphisms*, Oxford Lecture Series in
  Mathematics and Its Applications 28, Oxford University Press, 2004, ISBN `0-19-852817-5`.
- Jiří Adámek, Horst Herrlich, and George E. Strecker, *Abstract and Concrete Categories: The Joy
  of Cats*, John Wiley & Sons, New York, 1990, ISBN `0-471-60922-6`.
- László Lovász, *Large Networks and Graph Limits*, American Mathematical Society Colloquium
  Publications 60, American Mathematical Society, Providence, RI, 2012, DOI `10.1090/coll/060`.
-/

public section

universe v₁ v₂ u₁ u₂ v u

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits
  Opposite _root_.CategoryTheory.MorphismProperty

namespace PaperLib.CategoryTheory

open scoped PaperLib.CategoryTheory.Limits

/-! ### 1. Locally Finite Categories, Lovász's Lemma, and Combinatorial Categories -/

section LocallyFinite

/-- A category `C` is locally finite if every hom-type `X ⟶ Y` is finite. -/
class IsLocallyFinite (C : Type u) [Category.{v} C] : Prop where
  /-- Every hom-type `X ⟶ Y` in `C` is finite. -/
  finite_hom : ∀ X Y : C, Finite (X ⟶ Y) := by infer_instance

attribute [scoped instance] IsLocallyFinite.finite_hom

open scoped PaperLib.CategoryTheory

/-- Definitional characterization of `IsLocallyFinite C`. -/
@[grind =] theorem isLocallyFinite_iff (C : Type u) [Category.{v} C] :
    IsLocallyFinite C ↔ ∀ X Y : C, Finite (X ⟶ Y) := ⟨fun h ↦ h.finite_hom, fun h ↦ ⟨h⟩⟩

/-- Every finite small category (`FinCategory`) is locally finite. -/
instance (priority := 100) instIsLocallyFiniteOfFinCategory (J : Type v) [SmallCategory J]
    [FinCategory J] : IsLocallyFinite J where

/-- Every thin category (including every preordered or partially ordered type) is locally finite. -/
instance (priority := 100) instIsLocallyFiniteOfIsThin (C : Type u) [Category.{v} C]
    [Quiver.IsThin C] : IsLocallyFinite C where

/-- The opposite of a locally finite category is locally finite. -/
instance instIsLocallyFiniteOp (C : Type u) [Category.{v} C] [IsLocallyFinite C] :
    IsLocallyFinite Cᵒᵖ where
  finite_hom X Y := Finite.of_equiv (unop Y ⟶ unop X) (opEquiv X Y).symm

/-- The binary product of two locally finite categories is locally finite. -/
instance instIsLocallyFiniteProd (C : Type u₁) [Category.{v₁} C] [IsLocallyFinite C]
    (D : Type u₂) [Category.{v₂} D] [IsLocallyFinite D] : IsLocallyFinite (C × D) where
  finite_hom X Y := inferInstanceAs (Finite ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))

/-- Local finiteness pulls back along any faithful functor. -/
theorem IsLocallyFinite.of_fullyFaithful {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : D ⥤ C) [F.Faithful] [IsLocallyFinite C] :
    IsLocallyFinite D where finite_hom _ _ := Finite.of_injective F.map F.map_injective

/-- Local finiteness transfers across any equivalence of categories `C ≌ D`. -/
theorem IsLocallyFinite.of_equivalence {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (e : C ≌ D) [IsLocallyFinite C] : IsLocallyFinite D :=
  IsLocallyFinite.of_fullyFaithful e.inverse

/-- Two equivalent categories are simultaneously locally finite or not locally finite. -/
theorem isLocallyFinite_iff_of_equivalence {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (e : C ≌ D) : IsLocallyFinite C ↔ IsLocallyFinite D :=
  ⟨fun _ ↦ IsLocallyFinite.of_equivalence e, fun _ ↦ IsLocallyFinite.of_equivalence e.symm⟩

/-- The category `FintypeCat.{u}` of finite types is locally finite. -/
instance instIsLocallyFiniteFintypeCat : IsLocallyFinite FintypeCat.{u} where

/-- The category `FiniteGrp.{u}` of finite groups is locally finite. -/
instance instIsLocallyFiniteFiniteGrp : IsLocallyFinite FiniteGrp.{u} where
  finite_hom G H := Finite.of_injective (fun (f : G ⟶ H) (x : G) ↦ f x) fun _ _ h ↦
    ConcreteCategory.hom_ext _ _ (congrFun h)

/-- Any functor category `J ⥤ D` from a finite small category into a locally finite category is
locally finite. -/
instance instIsLocallyFiniteFunctor (J : Type v₁) [SmallCategory J] [FinCategory J]
    (D : Type u₂) [Category.{v₂} D] [IsLocallyFinite D] : IsLocallyFinite (J ⥤ D) where
  finite_hom F G :=
    Finite.of_injective (fun (η : F ⟶ G) (j : J) ↦ η.app j) fun _ _ h ↦ NatTrans.ext h

/-- In a locally finite category, `X ≅ Y` is finite for all objects `X, Y`. -/
scoped instance finite_iso {C : Type u} [Category.{v} C] [IsLocallyFinite C] (X Y : C) :
    Finite (X ≅ Y) := Finite.of_injective Iso.hom fun _ _ h ↦ Iso.ext h

/-- In a locally finite category, `Aut X` is finite for every object `X`. -/
scoped instance finite_aut {C : Type u} [Category.{v} C] [IsLocallyFinite C] (X : C) :
    Finite (Aut X) := Finite.of_equiv (X ≅ X) (Aut.isoEquiv (X := X)).symm

end LocallyFinite

section LovaszMutualMonoEpi

variable {C : Type u} [Category.{v} C]

private def endoIter {A : C} (u : A ⟶ A) : ℕ → (A ⟶ A)
  | 0 => 𝟙 A
  | k + 1 => u ≫ endoIter u k

private lemma endoIter_add {A : C} (u : A ⟶ A) (a b : ℕ) :
    endoIter u (a + b) = endoIter u a ≫ endoIter u b := by
  induction a with
  | zero => rw [Nat.zero_add]; exact (id_comp _).symm
  | succ a ih =>
    rw [Nat.succ_add]; change u ≫ endoIter u (a + b) = (u ≫ endoIter u a) ≫ endoIter u b
    rw [ih, assoc]

private lemma endoIter_comm {A : C} (u : A ⟶ A) (k : ℕ) :
    endoIter u k ≫ u = u ≫ endoIter u k := by
  have h₁ := endoIter_add u k 1; have h₂ := endoIter_add u 1 k; rw [Nat.add_comm] at h₁
  have h1 : endoIter u 1 = u := comp_id u; rw [h1] at h₁ h₂; exact h₁.symm.trans h₂

private lemma mono_endoIter {A : C} (u : A ⟶ A) [Mono u] (k : ℕ) : Mono (endoIter u k) := by
  induction k with
  | zero => change Mono (𝟙 A); infer_instance
  | succ k _ => exact mono_comp u (endoIter u k)

section WithLocallyFinite

variable [IsLocallyFinite C]

/-- Every monomorphic endomorphism `m : A ⟶ A` in a locally finite category is an isomorphism. -/
theorem isIso_of_endo_mono {A : C} (m : A ⟶ A) [Mono m] : IsIso m := by
  have hnotinj : ¬ Function.Injective (endoIter m) := not_injective_infinite_finite (endoIter m)
  rw [Function.Injective] at hnotinj; push Not at hnotinj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnotinj
  have hex : ∃ r s : ℕ, endoIter m (s + 1 + r) = endoIter m r := by
    rcases Nat.lt_or_gt_of_ne hij_ne with hlt | hgt
    · exact ⟨i, j - i - 1, by rw [show j - i - 1 + 1 + i = j by omega]; exact hij_eq.symm⟩
    · exact ⟨j, i - j - 1, by rw [show i - j - 1 + 1 + j = i by omega]; exact hij_eq⟩
  obtain ⟨r, s, hrs⟩ := hex; have : Mono (endoIter m r) := mono_endoIter m r
  have hs1 : endoIter m (s + 1) = 𝟙 A :=
    (cancel_mono (endoIter m r)).mp (by rw [← endoIter_add, hrs, id_comp])
  exact ⟨⟨endoIter m s, hs1, (endoIter_comm m s).trans hs1⟩⟩

/-- **Lovász's mutual monomorphism lemma**: mutual monomorphisms `m : A ⟶ B` and `n : B ⟶ A` in a
locally finite category are isomorphisms. -/
theorem isIso_of_mono_of_mono {A B : C} (m : A ⟶ B) [Mono m] (n : B ⟶ A) [Mono n] : IsIso m := by
  have : Mono (m ≫ n) := mono_comp m n; have : IsIso (m ≫ n) := isIso_of_endo_mono (m ≫ n)
  let g : B ⟶ A := n ≫ inv (m ≫ n)
  have hmg : m ≫ g = 𝟙 A := by dsimp [g]; rw [← assoc, IsIso.hom_inv_id]
  have hgm : g ≫ m = 𝟙 B := (cancel_mono n).mp (by
    dsimp [g]; rw [assoc, assoc, IsIso.inv_hom_id, comp_id, id_comp])
  exact ⟨⟨g, hmg, hgm⟩⟩

/-- Mutual monomorphisms `m : A ⟶ B` and `n : B ⟶ A` in a locally finite category are both
isomorphisms. -/
theorem isIso_and_isIso_of_mono_of_mono {A B : C} (m : A ⟶ B) [Mono m] (n : B ⟶ A) [Mono n] :
    IsIso m ∧ IsIso n := ⟨isIso_of_mono_of_mono m n, isIso_of_mono_of_mono n m⟩

/-- Objects admitting mutual monomorphisms in a locally finite category are isomorphic. -/
theorem nonempty_iso_of_mono_of_mono {A B : C} (m : A ⟶ B) [Mono m] (n : B ⟶ A) [Mono n] :
    Nonempty (A ≅ B) := have := isIso_of_mono_of_mono m n; ⟨asIso m⟩

/-- **Lovász's mutual epimorphism lemma**: mutual epimorphisms `e : A ⟶ B` and `f : B ⟶ A` in a
locally finite category are isomorphisms. -/
theorem isIso_of_epi_of_epi {A B : C} (e : A ⟶ B) [Epi e] (f : B ⟶ A) [Epi f] : IsIso e :=
  have : IsIso e.op := isIso_of_mono_of_mono e.op f.op; isIso_of_op e

/-- Mutual epimorphisms `e : A ⟶ B` and `f : B ⟶ A` in a locally finite category are both
isomorphisms. -/
theorem isIso_and_isIso_of_epi_of_epi {A B : C} (e : A ⟶ B) [Epi e] (f : B ⟶ A) [Epi f] :
    IsIso e ∧ IsIso f := ⟨isIso_of_epi_of_epi e f, isIso_of_epi_of_epi f e⟩

/-- Objects admitting mutual epimorphisms in a locally finite category are isomorphic. -/
theorem nonempty_iso_of_epi_of_epi {A B : C} (e : A ⟶ B) [Epi e] (f : B ⟶ A) [Epi f] :
    Nonempty (A ≅ B) := have := isIso_of_epi_of_epi e f; ⟨asIso e⟩

/-- Every epimorphic endomorphism `e : A ⟶ A` in a locally finite category is an isomorphism. -/
theorem isIso_of_endo_epi {A : C} (e : A ⟶ A) [Epi e] : IsIso e := isIso_of_epi_of_epi e (𝟙 A)

/-- An endomorphism in a locally finite category is a monomorphism iff it is an isomorphism. -/
theorem endo_mono_iff_isIso {A : C} (f : A ⟶ A) : Mono f ↔ IsIso f :=
  ⟨fun _ ↦ isIso_of_endo_mono f, fun _ ↦ inferInstance⟩

/-- An endomorphism in a locally finite category is an epimorphism iff it is an isomorphism. -/
theorem endo_epi_iff_isIso {A : C} (f : A ⟶ A) : Epi f ↔ IsIso f :=
  ⟨fun _ ↦ isIso_of_endo_epi f, fun _ ↦ inferInstance⟩

/-- An endomorphism in a locally finite category is extremal epic iff it is an isomorphism. -/
theorem endo_extremalEpi_iff_isIso {A : C} (f : A ⟶ A) : ExtremalEpi f ↔ IsIso f :=
  ⟨fun h ↦ @isIso_of_endo_epi _ _ _ _ f h.toEpi, fun _ ↦ inferInstance⟩

end WithLocallyFinite

end LovaszMutualMonoEpi

section Combinatorial

/-- A locally finite category `C` is combinatorial if any two objects `A, B : C` satisfying
`Nat.card (X ⟶ A) = Nat.card (X ⟶ B)` for all `X : C` are isomorphic. -/
class IsCombinatorial (C : Type u) [Category.{v} C] : Prop extends IsLocallyFinite C where
  /-- Incoming hom-set cardinalities determine objects up to isomorphism. -/
  nonempty_iso_of_natCard_hom_eq :
    ∀ {A B : C}, (∀ X : C, Nat.card (X ⟶ A) = Nat.card (X ⟶ B)) → Nonempty (A ≅ B)

/-- Definitional characterization of `IsCombinatorial C`. -/
@[grind =] theorem isCombinatorial_iff (C : Type u) [Category.{v} C] :
    IsCombinatorial C ↔ IsLocallyFinite C ∧
      ∀ ⦃A B : C⦄, (∀ X : C, Nat.card (X ⟶ A) = Nat.card (X ⟶ B)) → Nonempty (A ≅ B) :=
  ⟨fun h ↦ ⟨h.toIsLocallyFinite, fun _ _ hcard ↦ h.nonempty_iso_of_natCard_hom_eq hcard⟩,
   fun ⟨hlf, hcomb⟩ ↦ { toIsLocallyFinite := hlf, nonempty_iso_of_natCard_hom_eq := @hcomb }⟩

/-- Isomorphic targets `A ≅ B` receive the same `Nat.card` of morphisms from every object `X`. -/
theorem natCard_hom_eq_of_iso {C : Type u} [Category.{v} C] {A B : C} (e : A ≅ B) (X : C) :
    Nat.card (X ⟶ A) = Nat.card (X ⟶ B) :=
  Nat.card_congr ⟨(· ≫ e.hom), (· ≫ e.inv), fun _ ↦ by simp, fun _ ↦ by simp⟩

namespace IsCombinatorial

/-- In a combinatorial category, `A ≅ B` is nonempty iff `∀ X, Nat.card (X ⟶ A) =
Nat.card (X ⟶ B)`. -/
theorem nonempty_iso_iff_forall_natCard_hom_eq {C : Type u} [Category.{v} C] [IsCombinatorial C]
    {A B : C} : Nonempty (A ≅ B) ↔ ∀ X : C, Nat.card (X ⟶ A) = Nat.card (X ⟶ B) :=
  ⟨fun ⟨e⟩ ↦ natCard_hom_eq_of_iso e, nonempty_iso_of_natCard_hom_eq⟩

/-- Combinatoriality transfers across any categorical equivalence `C ≌ D`. -/
theorem of_equivalence {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (e : C ≌ D) [IsCombinatorial C] : IsCombinatorial D where
  toIsLocallyFinite := IsLocallyFinite.of_equivalence e
  nonempty_iso_of_natCard_hom_eq {A B} hcard := by
    have hcardC (X : C) : Nat.card (X ⟶ e.inverse.obj A) = Nat.card (X ⟶ e.inverse.obj B) := by
      rw [Nat.card_congr (e.toAdjunction.homEquiv X A).symm,
        Nat.card_congr (e.toAdjunction.homEquiv X B).symm, hcard (e.functor.obj X)]
    obtain ⟨i⟩ := nonempty_iso_of_natCard_hom_eq hcardC
    exact ⟨(e.counitIso.app A).symm ≪≫ e.functor.mapIso i ≪≫ e.counitIso.app B⟩

/-- **Lovász's direct-product cancellation law** (binary product instance form). -/
theorem nonempty_iso_of_prod_iso' {C : Type u} [Category.{v} C] [IsCombinatorial C]
    {A B D : C} [HasBinaryProduct A B] [HasBinaryProduct A D]
    (hiso : Nonempty (prod A B ≅ prod A D)) (hne : ∀ Z : C, Nonempty (Z ⟶ A)) :
    Nonempty (B ≅ D) := by
  obtain ⟨i⟩ := hiso; refine nonempty_iso_of_natCard_hom_eq fun Z ↦ ?_
  let prodEquiv (X Y : C) [HasBinaryProduct X Y] : (Z ⟶ prod X Y) ≃ (Z ⟶ X) × (Z ⟶ Y) :=
    ⟨fun f ↦ (f ≫ prod.fst, f ≫ prod.snd), fun p ↦ prod.lift p.1 p.2,
      fun _ ↦ by apply prod.hom_ext <;> simp, fun _ ↦ by ext <;> simp⟩
  have hmul : Nat.card (Z ⟶ A) * Nat.card (Z ⟶ B) = Nat.card (Z ⟶ A) * Nat.card (Z ⟶ D) := by
    rw [← Nat.card_prod, ← Nat.card_congr (prodEquiv A B), natCard_hom_eq_of_iso i Z,
      Nat.card_congr (prodEquiv A D), Nat.card_prod]
  have : Nonempty (Z ⟶ A) := hne Z
  exact Nat.mul_left_cancel Nat.card_pos hmul

/-- **Lovász's direct-product cancellation law**: in a combinatorial category `C` with binary
products, if `prod A B ≅ prod A D` and `∀ Z, Nonempty (Z ⟶ A)`, then `B ≅ D`. -/
theorem nonempty_iso_of_prod_iso {C : Type u} [Category.{v} C] [IsCombinatorial C]
    [HasBinaryProducts C] {A B D : C}
    (hiso : Nonempty (prod A B ≅ prod A D)) (hne : ∀ Z : C, Nonempty (Z ⟶ A)) :
    Nonempty (B ≅ D) := nonempty_iso_of_prod_iso' hiso hne

end IsCombinatorial

/-- Equivalent categories are simultaneously combinatorial or non-combinatorial. -/
theorem isCombinatorial_iff_of_equivalence {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (e : C ≌ D) : IsCombinatorial C ↔ IsCombinatorial D :=
  ⟨fun _ ↦ IsCombinatorial.of_equivalence e, fun _ ↦ IsCombinatorial.of_equivalence e.symm⟩

/-- Every thin category (including every preordered or partially ordered type) is combinatorial. -/
instance (priority := 100) instIsCombinatorialOfIsThin (C : Type u) [Category.{v} C]
    [Quiver.IsThin C] : IsCombinatorial C where
  nonempty_iso_of_natCard_hom_eq {A B} hcard := by
    have : Unique (A ⟶ A) := ⟨⟨𝟙 A⟩, fun _ ↦ Subsingleton.elim _ _⟩
    have : Unique (B ⟶ B) := ⟨⟨𝟙 B⟩, fun _ ↦ Subsingleton.elim _ _⟩
    have hAB : 0 < Nat.card (A ⟶ B) := by rw [← hcard A, Nat.card_unique]; exact Nat.zero_lt_one
    have hBA : 0 < Nat.card (B ⟶ A) := by rw [hcard B, Nat.card_unique]; exact Nat.zero_lt_one
    obtain ⟨u⟩ := (Nat.card_pos_iff.mp hAB).1; obtain ⟨v⟩ := (Nat.card_pos_iff.mp hBA).1
    exact ⟨⟨u, v, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- Every partially ordered type `P`, viewed as a thin category, is combinatorial. -/
theorem isCombinatorial_of_partialOrder (P : Type u) [PartialOrder P] : IsCombinatorial P :=
  inferInstance

/-- The category `FintypeCat.{u}` of finite types is combinatorial. -/
instance instIsCombinatorialFintypeCat : IsCombinatorial FintypeCat.{u} where
  nonempty_iso_of_natCard_hom_eq {A B} hcard := by
    let pt : FintypeCat.{u} := FintypeCat.of PUnit.{u + 1}
    let ptEquiv (Y : FintypeCat.{u}) : (pt ⟶ Y) ≃ Y :=
      ⟨fun f ↦ f PUnit.unit, fun y ↦ FintypeCat.homMk fun _ ↦ y,
        fun _ ↦ by ext ⟨⟩; rfl, fun _ ↦ rfl⟩
    have hAB : Nat.card A = Nat.card B := by
      rw [← Nat.card_congr (ptEquiv A), hcard pt, Nat.card_congr (ptEquiv B)]
    cases nonempty_fintype A; cases nonempty_fintype B
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hAB
    exact ⟨FintypeCat.equivEquivIso (Fintype.equivOfCardEq hAB)⟩

end Combinatorial

/-! ### 2. Fiber-Counting Engine and Pultr's Hom-Counting Theorems -/

section FiberCountingEngine

variable {C : Type u} [Category.{v} C]

private abbrev IsoClass (C : Type u) [Category.{v} C] : Type u := Quotient (isIsomorphicSetoid C)

private def isoClassMk (X : C) : IsoClass C := Quotient.mk (isIsomorphicSetoid C) X

private lemma isoClassMk_out (c : IsoClass C) : isoClassMk c.out = c := Quotient.out_eq c

private lemma isoClassMk_eq_iff {X Y : C} : isoClassMk X = isoClassMk Y ↔ Nonempty (X ≅ Y) :=
  ⟨@Quotient.exact C (isIsomorphicSetoid C) X Y, @Quotient.sound C (isIsomorphicSetoid C) X Y⟩

private lemma nonempty_iso_out_of_isoClassMk_eq {X : C} {c : IsoClass C} (h : isoClassMk X = c) :
    Nonempty (X ≅ c.out) := isoClassMk_eq_iff.mp (h.trans (isoClassMk_out c).symm)

private lemma nonempty_iso_of_forall_natCard_subtype_eq [IsLocallyFinite C] {A B : C}
    (P : _root_.CategoryTheory.MorphismProperty C) (hP_id : ∀ X : C, P (𝟙 X))
    (hP_mono : P ≤ monomorphisms C)
    (hcard : ∀ T : C, Nat.card { m : T ⟶ A // P m } = Nat.card { m : T ⟶ B // P m }) :
    Nonempty (A ≅ B) := by
  have : Nonempty { m : A ⟶ A // P m } := ⟨⟨𝟙 A, hP_id A⟩⟩
  have : Nonempty { m : B ⟶ B // P m } := ⟨⟨𝟙 B, hP_id B⟩⟩
  have hAB : 0 < Nat.card { m : A ⟶ B // P m } := by rw [← hcard A]; exact Nat.card_pos
  have hBA : 0 < Nat.card { m : B ⟶ A // P m } := by rw [hcard B]; exact Nat.card_pos
  obtain ⟨⟨m₁, hm₁⟩⟩ := (Nat.card_pos_iff.mp hAB).1
  obtain ⟨⟨m₂, hm₂⟩⟩ := (Nat.card_pos_iff.mp hBA).1
  have : Mono m₁ := hP_mono m₁ hm₁; have : Mono m₂ := hP_mono m₂ hm₂
  exact nonempty_iso_of_mono_of_mono m₁ m₂

private lemma natCard_subtype_precomp_iso_eq {P : _root_.CategoryTheory.MorphismProperty C}
    [P.RespectsIso] {X X' Y : C} (i : X ≅ X') :
    Nat.card { m : X ⟶ Y // P m } = Nat.card { m : X' ⟶ Y // P m } :=
  Nat.card_congr ⟨fun m ↦ ⟨i.inv ≫ m.1, RespectsIso.precomp P i.inv m.1 m.2⟩,
    fun m ↦ ⟨i.hom ≫ m.1, RespectsIso.precomp P i.hom m.1 m.2⟩,
    fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp)⟩

section SharedFactorizationEngine

variable {E M : _root_.CategoryTheory.MorphismProperty C} [E.RespectsIso] [M.RespectsIso]
  (hE_epi : E ≤ epimorphisms C) (midObj : ∀ {X Y : C}, (X ⟶ Y) → C)
  (hex : ∀ {X Y : C} (h : X ⟶ Y),
    ∃ (e : X ⟶ midObj h) (m : midObj h ⟶ Y), E e ∧ M m ∧ e ≫ m = h)
  (huniq : ∀ {X Y : C} {h : X ⟶ Y} {R₁ R₂ : C} {e₁ : X ⟶ R₁} {m₁ : R₁ ⟶ Y}
    {e₂ : X ⟶ R₂} {m₂ : R₂ ⟶ Y},
    E e₁ → M m₁ → e₁ ≫ m₁ = h → E e₂ → M m₂ → e₂ ≫ m₂ = h →
      ∃ u : R₁ ≅ R₂, e₁ ≫ u.hom = e₂ ∧ u.inv ≫ m₁ = m₂)

include hE_epi midObj hex huniq

private lemma natCard_factorization_fiber_mul_eq (A B R : C) :
    Nat.card { e : A ⟶ R // E e } * Nat.card { m : R ⟶ B // M m } =
      Nat.card (R ≅ R) * Nat.card { h : A ⟶ B // isoClassMk (midObj h) = isoClassMk R } := by
  let Fib := { h : A ⟶ B // isoClassMk (midObj h) = isoClassMk R }
  let Pair := { e : A ⟶ R // E e } × { m : R ⟶ B // M m }
  have hbase (h : Fib) : ∃ (e : A ⟶ R) (m : R ⟶ B), E e ∧ M m ∧ e ≫ m = h.1 := by
    obtain ⟨φ⟩ := isoClassMk_eq_iff.mp h.2; obtain ⟨e₀, m₀, he₀, hm₀, hfac₀⟩ := hex h.1
    exact ⟨e₀ ≫ φ.hom, φ.inv ≫ m₀, RespectsIso.postcomp E φ.hom e₀ he₀,
      RespectsIso.precomp M φ.inv m₀ hm₀,
      by rw [assoc, Iso.hom_inv_id_assoc, hfac₀]⟩
  let eBase (h : Fib) : A ⟶ R := (hbase h).choose
  let mBase (h : Fib) : R ⟶ B := (hbase h).choose_spec.choose
  have heBase (h : Fib) : E (eBase h) := (hbase h).choose_spec.choose_spec.1
  have hmBase (h : Fib) : M (mBase h) := (hbase h).choose_spec.choose_spec.2.1
  have hfacBase (h : Fib) : eBase h ≫ mBase h = h.1 := (hbase h).choose_spec.choose_spec.2.2
  have hclass (p : Pair) : isoClassMk (midObj (p.1.1 ≫ p.2.1)) = isoClassMk R := by
    obtain ⟨e₀, m₀, he₀, hm₀, hfac₀⟩ := hex (p.1.1 ≫ p.2.1)
    obtain ⟨u, -, -⟩ := huniq he₀ hm₀ hfac₀ p.1.2 p.2.2 rfl; exact isoClassMk_eq_iff.mpr ⟨u⟩
  let compMap : Pair → Fib := fun p ↦ ⟨p.1.1 ≫ p.2.1, hclass p⟩
  let fiberEquiv (h : Fib) : (R ≅ R) ≃ { p : Pair // compMap p = h } :=
    { toFun := fun α ↦
        ⟨(⟨eBase h ≫ α.hom, RespectsIso.postcomp E α.hom (eBase h) (heBase h)⟩,
          ⟨α.inv ≫ mBase h, RespectsIso.precomp M α.inv (mBase h) (hmBase h)⟩),
         Subtype.ext (by dsimp [compMap]; rw [assoc, Iso.hom_inv_id_assoc, hfacBase])⟩
      invFun := fun q ↦ (huniq (heBase h) (hmBase h) (hfacBase h) q.1.1.2 q.1.2.2
        (congrArg Subtype.val q.2)).choose
      left_inv := fun α ↦ by
        have : Epi (eBase h) := hE_epi (eBase h) (heBase h)
        have hspec := (huniq (heBase h) (hmBase h) (hfacBase h)
          (RespectsIso.postcomp E α.hom (eBase h) (heBase h))
          (RespectsIso.precomp M α.inv (mBase h) (hmBase h))
          (by rw [assoc, Iso.hom_inv_id_assoc, hfacBase])).choose_spec
        exact Iso.ext ((cancel_epi (eBase h)).mp hspec.1)
      right_inv := fun q ↦ by
        have hspec := (huniq (heBase h) (hmBase h) (hfacBase h) q.1.1.2 q.1.2.2
          (congrArg Subtype.val q.2)).choose_spec
        exact Subtype.ext (Prod.ext (Subtype.ext hspec.1) (Subtype.ext hspec.2)) }
  rw [← Nat.card_prod, ← Nat.card_prod]
  exact Nat.card_congr ((Equiv.sigmaFiberEquiv compMap).symm.trans
    ((Equiv.sigmaCongrRight fun h ↦ (fiberEquiv h).symm).trans
      ((Equiv.sigmaEquivProd Fib (R ≅ R)).trans (Equiv.prodComm Fib (R ≅ R)))))

private lemma natCard_hom_eq_sum_isoClass [IsLocallyFinite C] {A B : C} (ℐ : Finset (IsoClass C))
    (hℐ : ∀ h : A ⟶ B, isoClassMk (midObj h) ∈ ℐ) :
    (Nat.card (A ⟶ B) : ℚ) = ∑ c ∈ ℐ, (Nat.card { e : A ⟶ c.out // E e } : ℚ) /
      (Nat.card (c.out ≅ c.out) : ℚ) * (Nat.card { m : c.out ⟶ B // M m } : ℚ) := by
  classical
  cases nonempty_fintype (A ⟶ B)
  have hpart : Fintype.card (A ⟶ B) =
      ∑ c ∈ ℐ, (Finset.univ.filter fun h : A ⟶ B ↦ isoClassMk (midObj h) = c).card := by
    rw [← Finset.card_univ, ← Finset.card_biUnion]
    · congr 1; ext h
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact ⟨isoClassMk (midObj h), hℐ h, rfl⟩
    · intro _ _ _ _ hne; exact Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [Nat.card_eq_fintype_card, hpart, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have hmul := natCard_factorization_fiber_mul_eq hE_epi midObj hex huniq A B c.out
  rw [isoClassMk_out c] at hmul
  have hpos : 0 < Nat.card (c.out ≅ c.out) := by
    have : Nonempty (c.out ≅ c.out) := ⟨Iso.refl c.out⟩; exact Nat.card_pos
  have hne_zero : (Nat.card (c.out ≅ c.out) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hmulQ : (Nat.card { e : A ⟶ c.out // E e } : ℚ) * (Nat.card { m : c.out ⟶ B // M m } : ℚ) =
      (Nat.card (c.out ≅ c.out) : ℚ) *
        (Nat.card { h : A ⟶ B // isoClassMk (midObj h) = c } : ℚ) := by exact_mod_cast hmul
  apply mul_left_cancel₀ hne_zero
  rw [hmulQ.symm, ← mul_assoc, mul_div_cancel₀ _ hne_zero]

private lemma exists_left_not_isIso_right_natCard_ne [IsLocallyFinite C]
    (hE_iso : isomorphisms C ≤ E) {B D T : C}
    (hcard : ∀ X : C, Nat.card (X ⟶ B) = Nat.card (X ⟶ D))
    (hneq : Nat.card { m : T ⟶ B // M m } ≠ Nat.card { m : T ⟶ D // M m }) :
    ∃ (T' : C) (e : T ⟶ T'), E e ∧ ¬ IsIso e ∧
      Nat.card { m : T' ⟶ B // M m } ≠ Nat.card { m : T' ⟶ D // M m } := by
  classical
  cases nonempty_fintype (T ⟶ B); cases nonempty_fintype (T ⟶ D)
  let c₀ : IsoClass C := isoClassMk T
  let ℐ : Finset (IsoClass C) := insert c₀
    ((Finset.univ.image fun h : T ⟶ B ↦ isoClassMk (midObj h)) ∪
      (Finset.univ.image fun h : T ⟶ D ↦ isoClassMk (midObj h)))
  have hc₀ : c₀ ∈ ℐ := Finset.mem_insert_self _ _
  have hℐB (h : T ⟶ B) : isoClassMk (midObj h) ∈ ℐ := Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ h)))
  have hℐD (h : T ⟶ D) : isoClassMk (midObj h) ∈ ℐ := Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ h)))
  have hsumB := natCard_hom_eq_sum_isoClass hE_epi midObj hex huniq ℐ hℐB
  have hsumD := natCard_hom_eq_sum_isoClass hE_epi midObj hex huniq ℐ hℐD
  obtain ⟨i₀⟩ := nonempty_iso_out_of_isoClassMk_eq (rfl : isoClassMk T = c₀)
  have hdiagE : Nat.card { e : T ⟶ c₀.out // E e } = Nat.card (c₀.out ≅ c₀.out) :=
    Nat.card_congr ⟨fun e ↦
        have : Epi (i₀.inv ≫ e.1) := by have := hE_epi e.1 e.2; exact epi_comp i₀.inv e.1
        have := isIso_of_endo_epi (i₀.inv ≫ e.1); asIso (i₀.inv ≫ e.1),
      fun α ↦ ⟨i₀.hom ≫ α.hom, hE_iso _ inferInstance⟩,
      fun _ ↦ Subtype.ext (by simp), fun _ ↦ Iso.ext (by simp)⟩
  have hpos₀ : 0 < Nat.card (c₀.out ≅ c₀.out) := by
    have : Nonempty (c₀.out ≅ c₀.out) := ⟨Iso.refl c₀.out⟩; exact Nat.card_pos
  have hne₀ : (Nat.card (c₀.out ≅ c₀.out) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos₀.ne'
  let fTerm (Y : C) (c : IsoClass C) : ℚ :=
    (Nat.card { e : T ⟶ c.out // E e } : ℚ) / (Nat.card (c.out ≅ c.out) : ℚ) *
      (Nat.card { m : c.out ⟶ Y // M m } : ℚ)
  have hterm₀ (Y : C) : fTerm Y c₀ = (Nat.card { m : T ⟶ Y // M m } : ℚ) := by
    dsimp [fTerm]; rw [hdiagE, div_self hne₀, one_mul, natCard_subtype_precomp_iso_eq i₀]
  have hsplitB : (Nat.card (T ⟶ B) : ℚ) =
      (Nat.card { m : T ⟶ B // M m } : ℚ) + ∑ c ∈ ℐ.erase c₀, fTerm B c := by
    rw [hsumB, ← Finset.add_sum_erase ℐ (fTerm B) hc₀, hterm₀ B]
  have hsplitD : (Nat.card (T ⟶ D) : ℚ) =
      (Nat.card { m : T ⟶ D // M m } : ℚ) + ∑ c ∈ ℐ.erase c₀, fTerm D c := by
    rw [hsumD, ← Finset.add_sum_erase ℐ (fTerm D) hc₀, hterm₀ D]
  have hrest_ne : ∑ c ∈ ℐ.erase c₀, fTerm B c ≠ ∑ c ∈ ℐ.erase c₀, fTerm D c := fun hrest_eq ↦ by
    have hTB_eq_TD : (Nat.card (T ⟶ B) : ℚ) = (Nat.card (T ⟶ D) : ℚ) := by exact_mod_cast hcard T
    exact hneq (Nat.cast_injective (add_right_cancel (hsplitB.symm.trans
      (hTB_eq_TD.trans (hsplitD.trans (congrArg _ hrest_eq.symm))))))
  have hex_c : ∃ c ∈ ℐ.erase c₀, fTerm B c ≠ fTerm D c := by
    by_contra! hall; exact hrest_ne (Finset.sum_congr rfl hall)
  obtain ⟨c, hc_mem, hc_term_ne⟩ := hex_c
  have hc_ne : c ≠ c₀ := (Finset.mem_erase.mp hc_mem).1
  have hm_ne : Nat.card { m : c.out ⟶ B // M m } ≠ Nat.card { m : c.out ⟶ D // M m } :=
    fun hm_eq ↦ hc_term_ne (by dsimp [fTerm]; rw [hm_eq])
  have he_ne : Nat.card { e : T ⟶ c.out // E e } ≠ 0 :=
    fun he_zero ↦ hc_term_ne (by dsimp [fTerm]; simp [he_zero])
  obtain ⟨⟨e, he⟩⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero he_ne)).1
  have hnotiso : ¬ IsIso e := fun hiso ↦
    hc_ne ((isoClassMk_out c).symm.trans (isoClassMk_eq_iff.mpr ⟨(asIso e).symm⟩))
  exact ⟨c.out, e, he, hnotiso, hm_ne⟩

end SharedFactorizationEngine

end FiberCountingEngine

section PultrHomCounting

variable {C : Type u} [Category.{v} C]

/-- A morphism `e : X ⟶ Y` is a Pultr quotient morphism if `(Y, 𝟙 Y, e)` satisfies the universal
property of a categorical image of `e`. -/
@[expose]
def IsPultrQuotient {X Y : C} (e : X ⟶ Y) : Prop :=
  Nonempty (IsImage ⟨Y, 𝟙 Y, e, Category.comp_id e⟩)

/-- A morphism `e` is a Pultr quotient morphism if and only if `⟨Y, 𝟙 Y, e, Category.comp_id e⟩`
admits a categorical image structure. -/
@[grind =] theorem isPultrQuotient_iff {X Y : C} (e : X ⟶ Y) :
    IsPultrQuotient e ↔ Nonempty (IsImage ⟨Y, 𝟙 Y, e, Category.comp_id e⟩) := Iff.rfl

/-- For any categorical image factorisation `F` of `f : X ⟶ Y`, the left factor `F.e : X ⟶ F.I` is
a Pultr quotient morphism. -/
theorem IsPultrQuotient.of_isImage {X Y : C} {f : X ⟶ Y} (F : MonoFactorisation f)
    (hF : IsImage F) : IsPultrQuotient F.e :=
  ⟨{ lift := fun F' ↦ hF.lift ⟨F'.I, F'.m ≫ F.m, F'.e, by rw [← assoc, F'.fac, F.fac]⟩
     lift_fac := fun F' ↦ (cancel_mono F.m).mp (by
       rw [assoc, id_comp]
       exact hF.lift_fac ⟨F'.I, F'.m ≫ F.m, F'.e, by rw [← assoc, F'.fac, F.fac]⟩) }⟩

/-- Any Pultr quotient morphism that is also an epimorphism is an extremal epimorphism. -/
theorem IsPultrQuotient.extremalEpi {X Y : C} {e : X ⟶ Y} (hq : IsPultrQuotient e) [Epi e] :
    ExtremalEpi e where
  isIso {Z} p i fac _ := by
    obtain ⟨hIm⟩ := hq; let u : Y ⟶ Z := hIm.lift ⟨Z, i, p, fac⟩
    have hui : u ≫ i = 𝟙 Y := hIm.lift_fac ⟨Z, i, p, fac⟩
    exact ⟨⟨u, (cancel_mono i).mp (by rw [assoc, hui, comp_id, id_comp]), hui⟩⟩

private noncomputable def isImageOfExtremalEpiMono [HasImages C] {X Y R : C} {f : X ⟶ Y}
    (e : X ⟶ R) [ExtremalEpi e] (m : R ⟶ Y) [Mono m] (fac : e ≫ m = f) :
    IsImage ⟨R, m, e, fac⟩ := by
  let F : MonoFactorisation f := ⟨R, m, e, fac⟩
  let hF₀ := Image.isImage f; let u : image f ⟶ R := hF₀.lift F
  have hu_fac : u ≫ m = image.ι f := hF₀.lift_fac F
  have : Mono u := mono_of_mono_fac hu_fac
  have : IsIso u := ExtremalEpi.isIso e (factorThruImage f) u (hF₀.fac_lift F)
  exact { lift := fun F' ↦ inv u ≫ hF₀.lift F'
          lift_fac := fun F' ↦ by
            dsimp only
            rw [assoc, hF₀.lift_fac, image.as_ι, ← hu_fac, IsIso.inv_hom_id_assoc] }

private lemma pultrImageUniq [HasImages C] {X Y : C} {h : X ⟶ Y} {R₁ R₂ : C}
    {e₁ : X ⟶ R₁} {m₁ : R₁ ⟶ Y} {e₂ : X ⟶ R₂} {m₂ : R₂ ⟶ Y}
    (he₁ : MorphismProperty.extremalEpimorphisms C e₁) (hm₁ : monomorphisms C m₁)
    (hfac₁ : e₁ ≫ m₁ = h) (he₂ : MorphismProperty.extremalEpimorphisms C e₂)
    (hm₂ : monomorphisms C m₂) (hfac₂ : e₂ ≫ m₂ = h) :
    ∃ u : R₁ ≅ R₂, e₁ ≫ u.hom = e₂ ∧ u.inv ≫ m₁ = m₂ := by
  let hIm₁ := @isImageOfExtremalEpiMono _ _ _ _ _ _ h e₁ he₁ m₁ hm₁ hfac₁
  let hIm₂ := @isImageOfExtremalEpiMono _ _ _ _ _ _ h e₂ he₂ m₂ hm₂ hfac₂
  exact ⟨IsImage.isoExt hIm₁ hIm₂,
    IsImage.e_isoExt_hom hIm₁ hIm₂, IsImage.isoExt_inv_m hIm₁ hIm₂⟩

section WithLocallyFiniteAndImages

variable [IsLocallyFinite C] [HasImages C]

/-- In a locally finite category with images, only finitely many isomorphism classes
`c : Quotient (isIsomorphicSetoid C)` admit both an extremal epimorphism out of `A` and a
monomorphism into `B`. -/
theorem finite_isomorphismClasses_extremalEpi_mono {A B : C} :
    Set.Finite { c : Quotient (isIsomorphicSetoid C) |
      Nonempty ({ e : A ⟶ c.out // ExtremalEpi e } × { m : c.out ⟶ B // Mono m }) } := by
  refine (Set.finite_range fun h : A ⟶ B ↦
    Quotient.mk (isIsomorphicSetoid C) (image h)).subset fun c ⟨⟨⟨e, he⟩, ⟨m, hm⟩⟩⟩ ↦ ?_
  have hIm := @isImageOfExtremalEpiMono _ _ _ _ _ _ (e ≫ m) e he m hm rfl
  exact ⟨e ≫ m, (isoClassMk_eq_iff.mpr
    ⟨IsImage.isoExt (Image.isImage (e ≫ m)) hIm⟩).trans (isoClassMk_out c)⟩

/-- **Pultr's hom-set fiber decomposition formula**: `Nat.card (A ⟶ B)` equals the rational sum
over isomorphism classes `c` of `|Extr(A, c.out)| / |Aut(c.out)| * |Mono(c.out, B)|`. -/
theorem pultr_natCard_hom_eq_sum
    (hextr : ∀ ⦃X Y : C⦄ {h : X ⟶ Y} (F : MonoFactorisation h),
      IsImage F → ExtremalEpi F.e) (A B : C) :
    (Nat.card (A ⟶ B) : ℚ) =
      ∑ c ∈ (finite_isomorphismClasses_extremalEpi_mono (A := A) (B := B)).toFinset,
        (Nat.card { e : A ⟶ c.out // ExtremalEpi e } : ℚ) /
          (Nat.card (c.out ≅ c.out) : ℚ) * (Nat.card { m : c.out ⟶ B // Mono m } : ℚ) := by
  apply natCard_hom_eq_sum_isoClass
    (E := MorphismProperty.extremalEpimorphisms C) (M := monomorphisms C)
    MorphismProperty.extremalEpimorphisms_le_epimorphisms (fun h ↦ image h)
    (fun h ↦ ⟨factorThruImage h, image.ι h, hextr _ (Image.isImage h),
      monomorphisms.infer_property (image.ι h), image.fac h⟩)
    fun he₁ hm₁ hfac₁ he₂ hm₂ hfac₂ ↦ pultrImageUniq he₁ hm₁ hfac₁ he₂ hm₂ hfac₂
  intro h; rw [Set.Finite.mem_toFinset]
  obtain ⟨φ⟩ := nonempty_iso_out_of_isoClassMk_eq (rfl : isoClassMk (image h) = _)
  let Fh := (Image.imageFactorisation h).ofIsoI φ
  exact ⟨(⟨Fh.F.e, hextr Fh.F Fh.isImage⟩, ⟨Fh.F.m, Fh.F.m_mono⟩)⟩

/-- **Pultr's proper-quotient step lemma**: equal incoming hom-counts into `B` and `D` coupled with
unequal monomorphism counts from `T` produce a proper extremal epimorphism `e : T ⟶ T'` preserving
the monomorphism-count inequality. -/
theorem exists_extremalEpi_not_isIso_mono_natCard_ne
    (hextr : ∀ ⦃X Y : C⦄ {h : X ⟶ Y} (F : MonoFactorisation h),
      IsImage F → ExtremalEpi F.e)
    {B D T : C} (hcard : ∀ X : C, Nat.card (X ⟶ B) = Nat.card (X ⟶ D))
    (hneq : Nat.card { m : T ⟶ B // Mono m } ≠ Nat.card { m : T ⟶ D // Mono m }) :
    ∃ (T' : C) (e : T ⟶ T'), ExtremalEpi e ∧ ¬ IsIso e ∧
      Nat.card { m : T' ⟶ B // Mono m } ≠ Nat.card { m : T' ⟶ D // Mono m } :=
  exists_left_not_isIso_right_natCard_ne
    (E := MorphismProperty.extremalEpimorphisms C) (M := monomorphisms C)
    MorphismProperty.extremalEpimorphisms_le_epimorphisms (fun h ↦ image h)
    (fun h ↦ ⟨factorThruImage h, image.ι h, hextr _ (Image.isImage h),
      monomorphisms.infer_property (image.ι h), image.fac h⟩)
    (fun he₁ hm₁ hfac₁ he₂ hm₂ hfac₂ ↦ pultrImageUniq he₁ hm₁ hfac₁ he₂ hm₂ hfac₂)
    MorphismProperty.isomorphisms_le_extremalEpimorphisms hcard hneq

private lemma mono_natCard_eq_of_exists_minimal_quotientObject
    (hextr : ∀ ⦃X Y : C⦄ {h : X ⟶ Y} (F : MonoFactorisation h),
      IsImage F → ExtremalEpi F.e)
    {B D T₀ : C} (hcard : ∀ X : C, Nat.card (X ⟶ B) = Nat.card (X ⟶ D))
    (hmin_ex : ∀ V : Set (QuotientObject T₀),
      (V = { q : QuotientObject T₀ |
        Nat.card { m : q.obj ⟶ B // Mono m } ≠ Nat.card { m : q.obj ⟶ D // Mono m } }) →
      V.Nonempty → ∃ q₀ ∈ V, ∀ q ∈ V, ¬ q < q₀) :
    Nat.card { m : T₀ ⟶ B // Mono m } = Nat.card { m : T₀ ⟶ D // Mono m } := by
  by_contra hneq₀
  let V : Set (QuotientObject T₀) :=
    { q | Nat.card { m : q.obj ⟶ B // Mono m } ≠ Nat.card { m : q.obj ⟶ D // Mono m } }
  have htop : (⊤ : QuotientObject T₀) ∈ V := by
    let iTop : T₀ ≅ (⊤ : QuotientObject T₀).obj := asIso (⊤ : QuotientObject T₀).arrow
    change Nat.card { m : (⊤ : QuotientObject T₀).obj ⟶ B // monomorphisms C m } ≠
      Nat.card { m : (⊤ : QuotientObject T₀).obj ⟶ D // monomorphisms C m }
    rwa [← natCard_subtype_precomp_iso_eq iTop, ← natCard_subtype_precomp_iso_eq iTop]
  obtain ⟨q₀, hq₀, hmin⟩ := hmin_ex V rfl ⟨⊤, htop⟩
  obtain ⟨T', e, he, hnotiso, hneq'⟩ := exists_extremalEpi_not_isIso_mono_natCard_ne hextr hcard hq₀
  have : Epi e := he.toEpi; have : Epi (q₀.arrow ≫ e) := epi_comp q₀.arrow e
  let q₁ : QuotientObject T₀ := QuotientObject.mk (q₀.arrow ≫ e)
  have hq₁_mem : q₁ ∈ V := by
    let i₁ : q₁.obj ≅ T' := QuotientObject.underlyingIso (q₀.arrow ≫ e)
    change Nat.card { m : q₁.obj ⟶ B // monomorphisms C m } ≠
      Nat.card { m : q₁.obj ⟶ D // monomorphisms C m }
    rwa [natCard_subtype_precomp_iso_eq i₁, natCard_subtype_precomp_iso_eq i₁]
  have hle : q₁ ≤ q₀ := by rw [← q₀.mk_arrow]; exact QuotientObject.mk_le_mk_of_comm e rfl
  have hnotge : ¬ q₀ ≤ q₁ := by
    rw [← q₀.mk_arrow, QuotientObject.mk_le_mk_iff]; rintro ⟨u, hu⟩
    have heu : e ≫ u = 𝟙 q₀.obj := (cancel_epi q₀.arrow).mp (by rw [← assoc, hu, comp_id])
    have : Mono e := mono_of_mono_fac heu
    exact hnotiso (@isIso_of_extremalEpi_of_mono _ _ _ _ e he this)
  exact hmin q₁ hq₁_mem (lt_of_le_not_ge hle hnotge)

/-- **Pultr's subobject-finite combinatoriality theorem**: a locally finite category with images,
finitely many subobjects of every object, and extremal-epic image projections is combinatorial. -/
theorem isCombinatorial_of_finite_subobject (hfin : ∀ X : C, Finite (Subobject X))
    (hextr : ∀ ⦃X Y : C⦄ {h : X ⟶ Y} (F : MonoFactorisation h),
      IsImage F → ExtremalEpi F.e) : IsCombinatorial C where
  nonempty_iso_of_natCard_hom_eq {B D} hcard := by
    refine nonempty_iso_of_forall_natCard_subtype_eq (monomorphisms C)
      (fun _ ↦ inferInstance) le_rfl fun T₀ ↦ ?_
    refine mono_natCard_eq_of_exists_minimal_quotientObject hextr hcard fun V hV_def hV_ne ↦ ?_
    have : Finite (Subobject B) := hfin B; have : Finite (Subobject D) := hfin D
    let U : Set (IsoClass C) := (Set.range fun s : Subobject B ↦ isoClassMk (s : C)) ∪
      (Set.range fun s : Subobject D ↦ isoClassMk (s : C))
    have : Finite U := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
    let g : (Σ u : U, { e : T₀ ⟶ u.1.out // Epi e }) → QuotientObject T₀ :=
      fun p ↦ @QuotientObject.mk _ _ _ _ p.2.1 p.2.2
    have hV_fin : V.Finite := (Set.finite_range g).subset fun q hq ↦ by
      rw [hV_def] at hq
      have hne_or : Nonempty { m : q.obj ⟶ B // Mono m } ∨
          Nonempty { m : q.obj ⟶ D // Mono m } := by
        by_contra! hboth
        exact hq ((Nat.card_eq_zero.mpr (Or.inl hboth.1)).trans
          (Nat.card_eq_zero.mpr (Or.inl hboth.2)).symm)
      have hmemU : isoClassMk q.obj ∈ U := by
        rcases hne_or with ⟨⟨m, hm⟩⟩ | ⟨⟨m, hm⟩⟩
        · exact Or.inl ⟨@Subobject.mk _ _ _ _ m hm,
            isoClassMk_eq_iff.mpr ⟨@Subobject.underlyingIso _ _ _ _ m hm⟩⟩
        · exact Or.inr ⟨@Subobject.mk _ _ _ _ m hm,
            isoClassMk_eq_iff.mpr ⟨@Subobject.underlyingIso _ _ _ _ m hm⟩⟩
      obtain ⟨φ⟩ := nonempty_iso_out_of_isoClassMk_eq (rfl : isoClassMk q.obj = _)
      have hepi_comp : Epi (q.arrow ≫ φ.hom) := epi_comp q.arrow φ.hom
      exact ⟨⟨⟨isoClassMk q.obj, hmemU⟩, ⟨q.arrow ≫ φ.hom, hepi_comp⟩⟩,
        (@QuotientObject.mk_eq_mk_of_comm _ _ _ _ _ q.arrow _ (q.arrow ≫ φ.hom) hepi_comp
          φ rfl).symm.trans q.mk_arrow⟩
    have : Finite V := hV_fin.to_subtype; have hwfV : WellFoundedLT V := Finite.to_wellFoundedLT
    obtain ⟨m, -, hmin⟩ :=
      (WellFounded.intro hwfV.1).has_min Set.univ ⟨⟨hV_ne.some, hV_ne.some_mem⟩, trivial⟩
    exact ⟨m.1, m.2, fun q hq hlt ↦ hmin ⟨q, hq⟩ trivial hlt⟩

/-- **Pultr's quotient-morphism combinatoriality theorem**: a locally finite category with images,
finitely many subobjects of every object, and epic Pultr quotient morphisms is combinatorial. -/
theorem isCombinatorial_of_pultrQuotient_epi (hfin : ∀ X : C, Finite (Subobject X))
    (hquot : ∀ ⦃X Y : C⦄ (e : X ⟶ Y), IsPultrQuotient e → Epi e) : IsCombinatorial C :=
  isCombinatorial_of_finite_subobject hfin fun _ _ _ F hF ↦
    have hq := IsPultrQuotient.of_isImage F hF; have := hquot F.e hq; hq.extremalEpi

/-- **Pultr's quotient-well-founded combinatoriality theorem**: a locally finite category with
images, well-founded `QuotientObject X`, and extremal-epic image projections is combinatorial. -/
theorem isCombinatorial_of_wellFoundedLT_quotientObject
    (hwf : ∀ X : C, WellFoundedLT (QuotientObject X))
    (hextr : ∀ ⦃X Y : C⦄ {h : X ⟶ Y} (F : MonoFactorisation h),
      IsImage F → ExtremalEpi F.e) : IsCombinatorial C where
  nonempty_iso_of_natCard_hom_eq hcard :=
    nonempty_iso_of_forall_natCard_subtype_eq (monomorphisms C)
      (fun _ ↦ inferInstance) le_rfl fun T₀ ↦
      mono_natCard_eq_of_exists_minimal_quotientObject hextr hcard fun V _ hV_ne ↦
        (WellFounded.intro (hwf T₀).1).has_min V hV_ne

/-- Quotient-well-founded variant of Pultr's quotient-morphism criterion. -/
theorem isCombinatorial_of_pultrQuotient_epi_of_wellFoundedLT
    (hwf : ∀ X : C, WellFoundedLT (QuotientObject X))
    (hquot : ∀ ⦃X Y : C⦄ (e : X ⟶ Y), IsPultrQuotient e → Epi e) : IsCombinatorial C :=
  isCombinatorial_of_wellFoundedLT_quotientObject hwf fun _ _ _ F hF ↦
    have hq := IsPultrQuotient.of_isImage F hF; have := hquot F.e hq; hq.extremalEpi

end WithLocallyFiniteAndImages

end PultrHomCounting

/-! ### 3. Inclusion–Exclusion Hom-Counting, Dawar–Jakl–Reggio, and Reggio Theorems -/

section InclusionExclusionAndProperFactorization

variable {C : Type u} [Category.{v} C]

private lemma hasWidePushout_of_equiv {J : Type v₁} {J' : Type v₂} (e : J' ≃ J) (X : C)
    (objs : J → C) (arrows : ∀ j, X ⟶ objs j)
    [HasWidePushout X (fun j' ↦ objs (e j')) (fun j' ↦ arrows (e j'))] :
    HasWidePushout X objs arrows := by
  let objs' : J' → C := fun j' ↦ objs (e j')
  let arrows' : ∀ j', X ⟶ objs' j' := fun j' ↦ arrows (e j')
  have harrow {j₁ j₂ : J} (hj : j₁ = j₂) : arrows j₁ ≫ eqToHom (congrArg objs hj) = arrows j₂ := by
    cases hj; exact comp_id _
  let F := WidePushoutShape.wideSpan X objs arrows
  let c : Cocone F :=
    WidePushoutShape.mkCocone (F := F) (WidePushout.head (B := X) arrows')
      (fun j ↦ eqToHom (congrArg objs (e.apply_symm_apply j).symm) ≫
        WidePushout.ι (B := X) arrows' (e.symm j))
      (fun j ↦ by
        dsimp [F]; rw [← assoc, harrow (e.apply_symm_apply j).symm]
        exact WidePushout.arrow_ι (B := X) arrows' (e.symm j))
  refine HasColimit.mk ⟨c, {
    desc := fun s ↦ WidePushout.desc (B := X) (objs := objs') (s.ι.app none : X ⟶ s.pt)
      (fun j' ↦ (s.ι.app (some (e j')) : objs' j' ⟶ s.pt)) (fun j' ↦ s.w (.init (e j')))
    fac := ?_, uniq := ?_ }⟩
  · rintro s (_ | j)
    · dsimp [c]
      exact WidePushout.head_desc (B := X) (objs := objs') (arrows := arrows') _ _ _
    · dsimp [c]; rw [assoc, WidePushout.ι_desc]
      have happ {j₁ j₂ : J} (hj : j₁ = j₂) :
          eqToHom (congrArg objs hj) ≫ s.ι.app (some j₂) = s.ι.app (some j₁) := by
        cases hj; exact id_comp _
      exact happ (e.apply_symm_apply j).symm
  · intro s m hm
    refine WidePushout.hom_ext (B := X) arrows' _ _ (fun j' ↦ ?_) ?_
    · rw [WidePushout.ι_desc, ← hm (some (e j'))]; dsimp [c]; rw [assoc]
      have h_ι {k₁ k₂ : J'} (hk : k₁ = k₂) (ho : objs (e k₂) = objs (e k₁)) :
          WidePushout.ι (B := X) arrows' k₂ =
            eqToHom ho ≫ WidePushout.ι (B := X) arrows' k₁ := by
        cases hk; exact (id_comp _).symm
      exact (congrArg (· ≫ m) (h_ι (e.symm_apply_apply j') _)).trans (assoc _ _ _)
    · rw [WidePushout.head_desc]; exact hm none

variable [IsLocallyFinite C]

/-- **Inclusion–exclusion hom-counting formula via wide pushouts of epimorphisms**: for a finite
family `q : Fin m → Σ Q : C, Z ⟶ Q` of epimorphisms out of `Z` whose nonempty subfamilies admit
wide pushouts, the count of morphisms `Z ⟶ Y` avoiding all `q i` equals the alternating sum over
subsets `S ⊆ Fin m` of `Nat.card` out of the corresponding wide pushout (with `Z` at `S = ∅`). -/
theorem natCard_hom_not_factors_eq_sum {Z : C} (Y : C) {m : ℕ}
    (q : Fin m → Σ Q : C, Z ⟶ Q) (hepi : ∀ i, Epi (q i).2)
    (hpush : ∀ S : Finset (Fin m), S.Nonempty →
      HasWidePushout Z (fun i : S ↦ (q i.1).1) (fun i : S ↦ (q i.1).2)) :
    (Nat.card { f : Z ⟶ Y // ∀ i : Fin m, ¬ ∃ g : (q i).1 ⟶ Y, (q i).2 ≫ g = f } : ℤ) =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset, (-1 : ℤ) ^ S.card *
        (if hS : S.Nonempty then
          have := hpush S hS
          (Nat.card (widePushout Z (fun i : S ↦ (q i.1).1)
            (fun i : S ↦ (q i.1).2) ⟶ Y) : ℤ)
        else (Nat.card (Z ⟶ Y) : ℤ)) := by
  classical
  cases nonempty_fintype (Z ⟶ Y)
  let U : Fin m → Finset (Z ⟶ Y) :=
    fun i ↦ Finset.univ.filter fun f ↦ ∃ g : (q i).1 ⟶ Y, (q i).2 ≫ g = f
  have hlhs : Nat.card { f : Z ⟶ Y // ∀ i : Fin m, ¬ ∃ g : (q i).1 ⟶ Y, (q i).2 ≫ g = f } =
      ((Finset.univ : Finset (Fin m)).inf fun i ↦ (U i)ᶜ).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext f; simp [Finset.mem_inf, U]
  rw [hlhs, Finset.inclusion_exclusion_card_inf_compl]
  refine Finset.sum_congr rfl fun S _ ↦ congrArg ((_ : ℤ) * ·) ?_
  split_ifs with hS
  · have : HasWidePushout Z (fun i : S ↦ (q i.1).1) (fun i : S ↦ (q i.1).2) := hpush S hS
    have : ∀ i : S, Epi (q i.1).2 := fun i ↦ hepi i.1
    have hset : ((S.inf U : Finset (Z ⟶ Y)) : Set (Z ⟶ Y)) =
        Set.range (fun g : widePushout Z (fun i : S ↦ (q i.1).1)
          (fun i : S ↦ (q i.1).2) ⟶ Y ↦
          WidePushout.head (fun i : S ↦ (q i.1).2) ≫ g) := by
      rw [Limits.range_widePushout_head_comp]; ext f
      simp only [Finset.mem_coe, Finset.mem_inf, U, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_iInter, Set.mem_range, Subtype.forall]
    have hcard_inf : (S.inf U).card =
        Nat.card (widePushout Z (fun i : S ↦ (q i.1).1) (fun i : S ↦ (q i.1).2) ⟶ Y) := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card,
        show Nat.card ↥(S.inf U) = Nat.card ↥((S.inf U : Finset (Z ⟶ Y)) : Set (Z ⟶ Y)) from rfl,
        hset, natCard_range_epi_comp]
    exact congrArg Nat.cast hcard_inf
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hS; simp [Nat.card_eq_fintype_card]

/-- **Finite epimorphic sieve inclusion–exclusion lemma**: equal incoming hom-cardinalities into
`A` and `B` imply equal counts of morphisms `Z ⟶ A` and `Z ⟶ B` avoiding a finite family of
epimorphisms `q i` whose nonempty subfamilies admit wide pushouts. -/
theorem natCard_hom_not_factors_eq {A B Z : C}
    (hcard : ∀ X : C, Nat.card (X ⟶ A) = Nat.card (X ⟶ B))
    {m : ℕ} (q : Fin m → Σ Q : C, Z ⟶ Q) (hepi : ∀ i, Epi (q i).2)
    (hpush : ∀ S : Finset (Fin m), S.Nonempty →
      HasWidePushout Z (fun i : S ↦ (q i.1).1) (fun i : S ↦ (q i.1).2)) :
    Nat.card { f : Z ⟶ A // ∀ i : Fin m, ¬ ∃ g : (q i).1 ⟶ A, (q i).2 ≫ g = f } =
      Nat.card { f : Z ⟶ B // ∀ i : Fin m, ¬ ∃ g : (q i).1 ⟶ B, (q i).2 ≫ g = f } := by
  apply Nat.cast_injective (R := ℤ)
  rw [natCard_hom_not_factors_eq_sum A q hepi hpush, natCard_hom_not_factors_eq_sum B q hepi hpush]
  refine Finset.sum_congr rfl fun S _ ↦ congrArg ((_ : ℤ) * ·) ?_
  split_ifs with hS <;> exact congrArg Nat.cast (hcard _)

/-- **Dawar–Jakl–Reggio pushout combinatoriality theorem** (epimorphic pushout version): a locally
finite category with a proper factorization system `(W₁, W₂)` and binary pushouts of epimorphisms
out of every object is combinatorial. -/
theorem isCombinatorial_of_isProperFactorization_of_hasPushout_epi
    {W₁ W₂ : _root_.CategoryTheory.MorphismProperty C}
    [MorphismProperty.IsProperFactorization W₁ W₂]
    (hpush_epi : ∀ ⦃X Q₁ Q₂ : C⦄ (e₁ : X ⟶ Q₁) (e₂ : X ⟶ Q₂) [Epi e₁] [Epi e₂],
      HasPushout e₁ e₂) : IsCombinatorial C where
  nonempty_iso_of_natCard_hom_eq {A B} hcard := by
    have := IsOrthogonalFactorization.isMultiplicative_left W₁ W₂
    have := IsOrthogonalFactorization.isMultiplicative_right W₁ W₂
    refine nonempty_iso_of_forall_natCard_subtype_eq W₂ (fun X ↦ W₂.id_mem X)
      (MorphismProperty.IsProperFactorization.le_monomorphisms (W₁ := W₁)) fun Z ↦ ?_
    classical
    cases nonempty_fintype (Z ⟶ A); cases nonempty_fintype (Z ⟶ B)
    let qOfHom {Y : C} (f : Z ⟶ Y) : MorphismProperty.QuotientPoset W₁ Z :=
      let d := factorizationData W₁ W₂ f
      MorphismProperty.QuotientPoset.mk d.i d.hi
    let P : Finset (MorphismProperty.QuotientPoset W₁ Z) :=
      ((Finset.univ.image (qOfHom (Y := A))) ∪
        (Finset.univ.image (qOfHom (Y := B)))).filter (· < ⊤)
    let eFin : Fin P.card ≃ P := P.equivFin.symm
    have hrep (i : Fin P.card) :
        ∃ (Q : C) (q : Z ⟶ Q) (hq : W₁ q), MorphismProperty.QuotientPoset.mk q hq = (eFin i).1 :=
      MorphismProperty.QuotientPoset.ind (fun Q q hq ↦ ⟨Q, q, hq, rfl⟩) (eFin i).1
    let qFam : Fin P.card → Σ Q : C, Z ⟶ Q :=
      fun i ↦ ⟨(hrep i).choose, (hrep i).choose_spec.choose⟩
    have hq_mem (i : Fin P.card) : W₁ (qFam i).2 := (hrep i).choose_spec.choose_spec.choose
    have hq_mk (i : Fin P.card) :
        MorphismProperty.QuotientPoset.mk (qFam i).2 (hq_mem i) = (eFin i).1 :=
      (hrep i).choose_spec.choose_spec.choose_spec
    have hq_epi (i : Fin P.card) : Epi (qFam i).2 :=
      MorphismProperty.IsProperFactorization.epi_of_mem_left (W₂ := W₂) (hq_mem i)
    have hq_not_iso (i : Fin P.card) : ¬ IsIso (qFam i).2 := by
      have hlt : (eFin i).1 < ⊤ := (Finset.mem_filter.mp (eFin i).2).2
      rwa [← hq_mk i, MorphismProperty.QuotientPoset.mk_lt_top_iff_of_le_epimorphisms
        (MorphismProperty.IsProperFactorization.le_epimorphisms (W₂ := W₂))] at hlt
    have hwide (S : Finset (Fin P.card)) (_ : S.Nonempty) :
        HasWidePushout Z (fun i : S ↦ (qFam i.1).1) (fun i : S ↦ (qFam i.1).2) := by
      let eS : Fin S.card ≃ S := S.equivFin.symm
      have : ∀ k : Fin S.card, Epi (qFam (eS k).1).2 := fun k ↦ hq_epi (eS k).1
      have := Limits.hasWidePushout_fin_of_hasPushout_epi
        (fun e₁ e₂ ↦ hpush_epi e₁ e₂) S.card (fun k ↦ (qFam (eS k).1).1)
        (fun k ↦ (qFam (eS k).1).2)
      exact hasWidePushout_of_equiv eS Z (fun i : S ↦ (qFam i.1).1) (fun i : S ↦ (qFam i.1).2)
    have hiff_not_fac {Y : C} (f : Z ⟶ Y)
        (hmem : qOfHom f ∈ (Finset.univ.image (qOfHom (Y := A))) ∪
          (Finset.univ.image (qOfHom (Y := B)))) :
        W₂ f ↔ ∀ i : Fin P.card, ¬ ∃ u : (qFam i).1 ⟶ Y, (qFam i).2 ≫ u = f := by
      refine ⟨fun hf i ⟨u, hu⟩ ↦ hq_not_iso i
        (IsOrthogonalFactorization.isIso_of_mem_left_of_mem_right (hq_mem i)
          (MorphismProperty.IsProperFactorization.of_comp_right (W₁ := W₁) (hu.symm ▸ hf))),
        fun hno ↦ ?_⟩
      by_contra hf_not
      let d := factorizationData W₁ W₂ f
      have hlt_top : qOfHom f < ⊤ :=
        (MorphismProperty.QuotientPoset.mk_lt_top_iff_of_le_epimorphisms
          (MorphismProperty.IsProperFactorization.le_epimorphisms (W₂ := W₂))).mpr
          fun hiso ↦ hf_not (d.mem_right_iff_isIso_i.mpr hiso)
      let i : Fin P.card := eFin.symm ⟨qOfHom f, Finset.mem_filter.mpr ⟨hmem, hlt_top⟩⟩
      have hmk_eq : MorphismProperty.QuotientPoset.mk (qFam i).2 (hq_mem i) =
          MorphismProperty.QuotientPoset.mk d.i d.hi :=
        (hq_mk i).trans (congrArg Subtype.val (eFin.apply_symm_apply _))
      obtain ⟨iso, hiso_comm⟩ := (MorphismProperty.QuotientPoset.mk_eq_mk_iff (W₂ := W₂)).mp hmk_eq
      exact hno i ⟨iso.hom ≫ d.p, by rw [← assoc, hiso_comm, d.fac]⟩
    have hA (f : Z ⟶ A) :=
      hiff_not_fac f (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ f)))
    have hB (g : Z ⟶ B) :=
      hiff_not_fac g (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ g)))
    rw [Nat.card_congr (Equiv.subtypeEquivRight hA), Nat.card_congr (Equiv.subtypeEquivRight hB)]
    exact natCard_hom_not_factors_eq hcard qFam hq_epi hwide

/-- **Dawar–Jakl–Reggio's theorem**: every locally finite category admitting binary pushouts and a
proper factorization system `(W₁, W₂)` is combinatorial. -/
theorem isCombinatorial_of_isProperFactorization_of_hasPushouts
    {W₁ W₂ : _root_.CategoryTheory.MorphismProperty C}
    [HasPushouts C] [MorphismProperty.IsProperFactorization W₁ W₂] : IsCombinatorial C :=
  isCombinatorial_of_isProperFactorization_of_hasPushout_epi (W₁ := W₁) (W₂ := W₂)
    fun _ _ _ _ _ _ _ ↦ inferInstance

/-- **Reggio's proper-quotient step lemma**: equal incoming hom-counts into `A` and `B` coupled with
unequal `W₂`-counts from `T` produce a proper `W₁`-morphism `e : T ⟶ T'` preserving the `W₂`-count
inequality. -/
theorem exists_mem_left_not_isIso_mem_right_natCard_ne
    {W₁ W₂ : _root_.CategoryTheory.MorphismProperty C}
    [MorphismProperty.IsProperFactorization W₁ W₂] {A B T : C}
    (hcard : ∀ X : C, Nat.card (X ⟶ A) = Nat.card (X ⟶ B))
    (hneq : Nat.card { m : T ⟶ A // W₂ m } ≠ Nat.card { m : T ⟶ B // W₂ m }) :
    ∃ (T' : C) (e : T ⟶ T'), W₁ e ∧ ¬ IsIso e ∧
      Nat.card { m : T' ⟶ A // W₂ m } ≠ Nat.card { m : T' ⟶ B // W₂ m } := by
  have := IsOrthogonalFactorization.respectsIso_left W₁ W₂
  have := IsOrthogonalFactorization.respectsIso_right W₁ W₂
  exact exists_left_not_isIso_right_natCard_ne (E := W₁) (M := W₂)
    (MorphismProperty.IsProperFactorization.le_epimorphisms (W₂ := W₂))
    (fun h ↦ (factorizationData W₁ W₂ h).Z)
    (fun h ↦ let d := factorizationData W₁ W₂ h; ⟨d.i, d.p, d.hi, d.hp, d.fac⟩)
    (fun {_ _ h R₁ R₂ e₁ m₁ e₂ m₂} he₁ hm₁ hfac₁ he₂ hm₂ hfac₂ ↦ by
      let d₁ : MapFactorizationData W₁ W₂ h := ⟨R₁, e₁, m₁, hfac₁, he₁, hm₁⟩
      let d₂ : MapFactorizationData W₁ W₂ h := ⟨R₂, e₂, m₂, hfac₂, he₂, hm₂⟩
      exact ⟨factorizationUniqueIso d₁ d₂,
        comp_factorizationUniqueIso_hom d₁ d₂,
        factorizationUniqueIso_inv_comp d₁ d₂⟩)
    (IsOrthogonalFactorization.isomorphisms_le_left W₁ W₂) hcard hneq

/-- **Reggio's theorem**: every locally finite category equipped with a proper factorization system
`(W₁, W₂)` whose left class `W₁` is quotient-well-founded (`IsQuotientWellFounded W₁`) is
combinatorial. -/
theorem isCombinatorial_of_isProperFactorization_of_isQuotientWellFounded
    {W₁ W₂ : _root_.CategoryTheory.MorphismProperty C}
    [MorphismProperty.IsProperFactorization W₁ W₂]
    [MorphismProperty.IsQuotientWellFounded W₁] : IsCombinatorial C where
  nonempty_iso_of_natCard_hom_eq {A B} hcard := by
    have := IsOrthogonalFactorization.isMultiplicative_left W₁ W₂
    have := IsOrthogonalFactorization.isMultiplicative_right W₁ W₂
    refine nonempty_iso_of_forall_natCard_subtype_eq W₂ (fun X ↦ W₂.id_mem X)
      (MorphismProperty.IsProperFactorization.le_monomorphisms (W₁ := W₁)) fun T₀ ↦ ?_
    by_contra hneq₀
    let S : Set (MorphismProperty.QuotientPoset W₁ T₀) :=
      { x | ∃ (Q : C) (q : T₀ ⟶ Q) (hq : W₁ q), MorphismProperty.QuotientPoset.mk q hq = x ∧
        Nat.card { m : Q ⟶ A // W₂ m } ≠ Nat.card { m : Q ⟶ B // W₂ m } }
    have htop : (⊤ : MorphismProperty.QuotientPoset W₁ T₀) ∈ S :=
      ⟨T₀, 𝟙 T₀, W₁.id_mem T₀, MorphismProperty.QuotientPoset.mk_id (W₁.id_mem T₀), hneq₀⟩
    obtain ⟨x₀, ⟨Q₀, q₀, hq₀, rfl, hneq_Q₀⟩, hmin⟩ :=
      (WellFounded.intro (MorphismProperty.IsQuotientWellFounded.wellFoundedLT T₀).1).has_min
        S ⟨⊤, htop⟩
    obtain ⟨T', e, he, hnotiso, hneq_T'⟩ :=
      exists_mem_left_not_isIso_mem_right_natCard_ne (W₁ := W₁) hcard hneq_Q₀
    have hq₁ : W₁ (q₀ ≫ e) := W₁.comp_mem q₀ e hq₀ he
    let x₁ := MorphismProperty.QuotientPoset.mk (q₀ ≫ e) hq₁
    have hle : x₁ ≤ MorphismProperty.QuotientPoset.mk q₀ hq₀ :=
      MorphismProperty.QuotientPoset.mk_le_mk_iff.mpr ⟨e, rfl⟩
    have hnotge : ¬ MorphismProperty.QuotientPoset.mk q₀ hq₀ ≤ x₁ := by
      rw [MorphismProperty.QuotientPoset.mk_le_mk_iff]; rintro ⟨u, hu⟩
      have : Epi q₀ := MorphismProperty.IsProperFactorization.epi_of_mem_left (W₂ := W₂) hq₀
      have heu : e ≫ u = 𝟙 Q₀ := (cancel_epi q₀).mp (by rw [← assoc, hu, comp_id])
      exact hnotiso (IsOrthogonalFactorization.isIso_of_mem_left_of_mem_right he
        (MorphismProperty.IsProperFactorization.of_comp_right (W₁ := W₁)
          (heu.symm ▸ W₂.id_mem Q₀)))
    exact hmin x₁ ⟨T', q₀ ≫ e, hq₁, rfl, hneq_T'⟩ (lt_of_le_not_ge hle hnotge)

end InclusionExclusionAndProperFactorization

/-! ### 4. Concrete Instantiations and Non-Vacuity Benchmarks -/

section Benchmarks

private abbrev fgHom {G H : FiniteGrp.{u}} (f : G ⟶ H) : G →* H := f.hom.hom

private lemma fgHom_ext {G H : FiniteGrp.{u}} {f g : G ⟶ H} (h : ∀ x : G, fgHom f x = fgHom g x) :
    f = g := ConcreteCategory.hom_ext _ _ h

private lemma fgHom_congr {G H : FiniteGrp.{u}} {f g : G ⟶ H} (h : f = g) (x : G) :
    fgHom f x = fgHom g x := congrArg (fun k : G ⟶ H ↦ fgHom k x) h

private lemma mono_iff_injective_finiteGrp {G H : FiniteGrp.{u}} (f : G ⟶ H) :
    Mono f ↔ Function.Injective (fgHom f) := by
  refine ⟨fun hm x y hxy ↦ ?_, fun hinj ↦ ⟨fun g₁ g₂ hcomp ↦ fgHom_ext fun k ↦
    hinj (fgHom_congr hcomp k)⟩⟩
  let z : G := x * y⁻¹; let Z : Subgroup G := Subgroup.zpowers z
  let ι : FiniteGrp.of Z ⟶ G := FiniteGrp.ofHom Z.subtype
  let trv : FiniteGrp.of Z ⟶ G := FiniteGrp.ofHom 1
  have hfz : fgHom f z = 1 := by dsimp [z]; rw [map_mul, map_inv, hxy, mul_inv_cancel]
  have hcomm : ι ≫ f = trv ≫ f := fgHom_ext fun ⟨g, hg⟩ ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    change fgHom f (z ^ k) = fgHom f 1; rw [map_zpow, hfz, one_zpow, map_one]
  exact mul_inv_eq_one.mp (fgHom_congr ((cancel_mono f).mp hcomm) ⟨z, Subgroup.mem_zpowers z⟩)

private lemma extremalEpi_of_surjective_finiteGrp {G H : FiniteGrp.{u}} {f : G ⟶ H}
    (hsurj : Function.Surjective (fgHom f)) : ExtremalEpi f where
  toEpi := ⟨fun g₁ g₂ hcomp ↦ fgHom_ext fun y ↦ by
    obtain ⟨x, rfl⟩ := hsurj y; exact fgHom_congr hcomp x⟩
  isIso {Z} p i fac _ := by
    have hi_inj : Function.Injective (fgHom i) := (mono_iff_injective_finiteGrp i).mp inferInstance
    have hi_surj : Function.Surjective (fgHom i) := fun y ↦ by
      obtain ⟨x, rfl⟩ := hsurj y; exact ⟨fgHom p x, fgHom_congr fac x⟩
    let eqv : Z ≃* H := MulEquiv.ofBijective (fgHom i) ⟨hi_inj, hi_surj⟩
    exact ⟨⟨FiniteGrp.ofHom eqv.symm.toMonoidHom, fgHom_ext eqv.symm_apply_apply,
      fgHom_ext eqv.apply_symm_apply⟩⟩

private noncomputable def imageFactorisationFiniteGrp {G H : FiniteGrp.{u}} (f : G ⟶ H) :
    ImageFactorisation f :=
  let R : Subgroup H := (fgHom f).range
  let F : MonoFactorisation f :=
    { I := FiniteGrp.of R, m := FiniteGrp.ofHom R.subtype
      m_mono := (mono_iff_injective_finiteGrp _).mpr Subtype.val_injective
      e := FiniteGrp.ofHom (fgHom f).rangeRestrict, fac := fgHom_ext fun _ ↦ rfl }
  have hex : ∀ (F' : MonoFactorisation f) (r : R), ∃ z : F'.I, fgHom F'.m z = r.1 :=
    fun F' r ↦ let ⟨x, hx⟩ := r.2; ⟨fgHom F'.e x, (fgHom_congr F'.fac x).trans hx⟩
  { F := F
    isImage :=
      { lift := fun F' ↦
          have hm' := (mono_iff_injective_finiteGrp F'.m).mp F'.m_mono
          FiniteGrp.ofHom
            { toFun := fun r ↦ (hex F' r).choose
              map_one' := hm' (by rw [(hex F' 1).choose_spec, Subgroup.coe_one, map_one])
              map_mul' := fun a b ↦ hm' (by
                rw [map_mul, (hex F' a).choose_spec, (hex F' b).choose_spec,
                  (hex F' (a * b)).choose_spec, Subgroup.coe_mul]) }
        lift_fac := fun F' ↦ fgHom_ext fun r ↦ (hex F' r).choose_spec } }

private lemma finite_subobject_finiteGrp (G : FiniteGrp.{u}) : Finite (Subobject G) := by
  refine Finite.of_injective
    (fun s : Subobject G ↦ let S : FiniteGrp.{u} := s; Set.range (fgHom (s.arrow : S ⟶ G)))
    fun s₁ s₂ hrange ↦ ?_
  let S₁ : FiniteGrp.{u} := s₁; let S₂ : FiniteGrp.{u} := s₂
  let a₁ : S₁ ⟶ G := s₁.arrow; let a₂ : S₂ ⟶ G := s₂.arrow
  change Set.range (fgHom a₁) = Set.range (fgHom a₂) at hrange
  have hle_of_sub {X₁ X₂ : FiniteGrp.{u}} (f₁ : X₁ ⟶ G) (f₂ : X₂ ⟶ G) [Mono f₂]
      (hsub : Set.range (fgHom f₁) ⊆ Set.range (fgHom f₂)) : ∃ φ : X₁ ⟶ X₂, φ ≫ f₂ = f₁ := by
    have hinj := (mono_iff_injective_finiteGrp f₂).mp inferInstance
    have hex (x : X₁) : ∃ y : X₂, fgHom f₂ y = fgHom f₁ x := hsub ⟨x, rfl⟩
    exact ⟨FiniteGrp.ofHom
      { toFun := fun x ↦ (hex x).choose
        map_one' := hinj (by rw [(hex 1).choose_spec, map_one, map_one])
        map_mul' := fun a b ↦ hinj (by
          rw [(hex (a * b)).choose_spec, map_mul, map_mul, (hex a).choose_spec,
            (hex b).choose_spec]) },
      fgHom_ext fun x ↦ (hex x).choose_spec⟩
  obtain ⟨φ, hφ⟩ := hle_of_sub a₁ a₂ hrange.le; obtain ⟨ψ, hψ⟩ := hle_of_sub a₂ a₁ hrange.ge
  exact le_antisymm (Subobject.le_of_comm φ hφ) (Subobject.le_of_comm ψ hψ)

/-- The category `FiniteGrp.{u}` of finite groups is combinatorial, proved as a non-abelian
instantiation of Pultr's subobject-finite combinatoriality theorem. -/
instance instIsCombinatorialFiniteGrp : IsCombinatorial FiniteGrp.{u} := by
  have : HasImages FiniteGrp.{u} := ⟨fun f ↦ ⟨⟨imageFactorisationFiniteGrp f⟩⟩⟩
  refine isCombinatorial_of_finite_subobject finite_subobject_finiteGrp fun _ _ h F hF ↦ ?_
  let Ifac := imageFactorisationFiniteGrp h
  have he₀ : ExtremalEpi Ifac.F.e :=
    extremalEpi_of_surjective_finiteGrp (fgHom h).rangeRestrict_surjective
  rw [← IsImage.e_isoExt_hom Ifac.isImage hF]
  exact RespectsIso.postcomp (MorphismProperty.extremalEpimorphisms FiniteGrp.{u})
    (IsImage.isoExt Ifac.isImage hF).hom Ifac.F.e he₀

/-- Non-vacuity benchmark on `Fin 2`: `Fin 2` is combinatorial both as a thin category and via
Reggio's quotient-well-founded proper factorization theorem on
`(isomorphisms (Fin 2), monomorphisms (Fin 2))`. -/
theorem isCombinatorial_fin2_via_reggio : IsCombinatorial (Fin 2) :=
  have := MorphismProperty.isProperFactorization_isomorphisms_monomorphisms_fin2
  isCombinatorial_of_isProperFactorization_of_isQuotientWellFounded
    (W₁ := isomorphisms (Fin 2))
    (W₂ := monomorphisms (Fin 2))

end Benchmarks

end PaperLib.CategoryTheory
