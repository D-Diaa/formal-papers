module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.ThickIdeal
public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.ThickSubcategory.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Basic
public import TauCeti.CategoryTheory.Quotient.Monoidal

import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Balmer Prime Tensor Ideals, Chromatic Support Towers, and Homotopy-Category Witnesses

Building on `PaperLib.AlgebraicTopology.HigherKTheoryChromatic.ThickSubcategory.Basic` and
`PaperLib.AlgebraicTopology.ChromaticHomotopy.ThickIdeal`, this module bridges
`ObjectProperty.IsThick` and `Triangulated.ThickSubcategory` to the canonical tensor-ideal,
radical-ideal, Balmer-spectrum, and chromatic-type API, proves sharp chromatic non-membership
criteria (`CategoryTheory.not_isChromaticType_of_isZero` and
`CategoryTheory.not_isChromaticType_obj₂_of_distTriang`), establishes product separation of Balmer
primes and chromatic types `0` and `1`, and provides an unconditional Künneth instantiation on the
homotopy category of cochain complexes of vector spaces over any field $k$ (specialized to
$\mathbb{Q}$).

## Main declarations

- `CategoryTheory.ObjectProperty.instIsTensorIdealIsZero`,
  `CategoryTheory.ObjectProperty.IsThickTensorIdeal.toIsThick`,
  `CategoryTheory.ObjectProperty.isPrimeThickIdeal_iff_not_mem_unit`,
  `CategoryTheory.BalmerSpectrum.toThickSubcategory`: bridges between thick subcategories and the
  canonical `ThickIdeal` API.
- `CategoryTheory.not_isChromaticType_of_isZero`,
  `CategoryTheory.not_isChromaticType_obj₂_of_distTriang`: sharp chromatic non-membership criteria.
- `CategoryTheory.BalmerSpectrum.prodFst`, `CategoryTheory.BalmerSpectrum.prodSnd`,
  `CategoryTheory.BalmerSpectrum.prodFst_ne_prodSnd`,
  `CategoryTheory.BalmerSpectrum.carrier_prodFst_inf_prodSnd`,
  `CategoryTheory.Triangulated.instIsRadicalTensorIdealIsZeroProd`,
  `CategoryTheory.Triangulated.not_isPrimeThickIdeal_isZero_prod`,
  `CategoryTheory.Triangulated.prodChromaticTower`,
  `CategoryTheory.Triangulated.isChromaticType_zero_prodChromaticTower`,
  `CategoryTheory.Triangulated.isChromaticType_one_prodChromaticTower`: product Balmer primes,
  radical-vs-prime separation, and 3-stage chromatic towers.
- `HomotopyCategory.isZero_quotient_obj_iff_acyclic`,
  `HomotopyCategory.instIsPrimeThickIdealIsZeroModuleCat`,
  `HomotopyCategory.ratProdFstBalmerSpectrum_ne_snd`,
  `HomotopyCategory.not_isPrimeThickIdeal_isZero_ratProd`,
  `HomotopyCategory.isChromaticType_zero_ratProd`,
  `HomotopyCategory.isChromaticType_one_ratProd`: unconditional $k$-linear / $\mathbb{Q}$-linear
  homotopy-category Künneth witnesses.
-/

public section

universe v u

namespace CategoryTheory

open Category Limits Preadditive ZeroObject Pretriangulated Triangulated MonoidalCategory

namespace ObjectProperty

section TensorIdealBridges

variable {C : Type u} [Category.{v} C]

/-- In a monoidal preadditive category, `Limits.IsZero` is a two-sided tensor ideal. -/
instance instIsTensorIdealIsZero [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] :
    ObjectProperty.IsTensorIdeal (IsZero (C := C)) where
  toIsLeftTensorIdeal := { prop_tensor := fun X _ _ hY ↦ (tensorLeft X).map_isZero hY }
  toIsRightTensorIdeal := { prop_tensor := fun _ Y hX _ ↦ (tensorRight Y).map_isZero hX }

variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

/-- Every thick tensor ideal (`ObjectProperty.IsThickTensorIdeal`) is a thick subcategory
(`ObjectProperty.IsThick`). -/
instance IsThickTensorIdeal.toIsThick {P : ObjectProperty C} [P.IsThickTensorIdeal] :
    P.IsThick where

/-- Unit-properness characterization of `ObjectProperty.IsPrimeThickIdeal`: a thick two-sided
tensor ideal `P` is prime iff `¬ P (𝟙_ C)` and `P (X ⊗ Y) → P X ∨ P Y` for all `X, Y : C`. -/
theorem isPrimeThickIdeal_iff_not_mem_unit (P : ObjectProperty C) :
    P.IsPrimeThickIdeal ↔
      P.IsThick ∧ P.IsTensorIdeal ∧ ¬ P (𝟙_ C) ∧ ∀ X Y : C, P (X ⊗ Y) → P X ∨ P Y :=
  ⟨fun h ↦ ⟨h.toIsThick, h.toIsTensorIdeal, IsPrimeThickIdeal.not_mem_unit P,
      fun _ _ hXY ↦ h.mem_or_mem_of_tensor hXY⟩,
    fun ⟨hThick, hIdeal, hUnit, hPrime⟩ ↦
      { toIsThickTensorIdeal :=
          { toIsTriangulated := hThick.toIsTriangulated
            toIsStableUnderRetracts := hThick.toIsStableUnderRetracts
            toIsTensorIdeal := hIdeal }
        exists_not_mem := ⟨𝟙_ C, hUnit⟩
        mem_or_mem_of_tensor := fun hXY ↦ hPrime _ _ hXY }⟩

end TensorIdealBridges

end ObjectProperty

section ChromaticFiltration

variable {C : Type u} [Category.{v} C]

/-- Any zero object `Z` never has finite chromatic type along a tower whose stages are
isomorphism-closed and contain zero. -/
theorem not_isChromaticType_of_isZero (T : ℕ → ObjectProperty C)
    [∀ k, (T k).IsClosedUnderIsomorphisms] [∀ k, (T k).ContainsZero]
    (n : ℕ) {Z : C} (hZ : IsZero Z) : ¬ IsChromaticType T n Z :=
  fun h ↦ h.2 ((T (n + 1)).prop_of_isZero hZ)

/-- In a distinguished triangle `T`, if `T.obj₁` and `T.obj₃` lie in `F (n + 1)`, then `T.obj₂`
cannot have chromatic type `n` (without requiring `Antitone F`). -/
theorem not_isChromaticType_obj₂_of_distTriang [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (F : ℕ → ObjectProperty C) {n : ℕ} [(F (n + 1)).IsClosedUnderIsomorphisms]
    [(F (n + 1)).IsTriangulatedClosed₂]
    {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : F (n + 1) T.obj₁) (h₃ : F (n + 1) T.obj₃) : ¬ IsChromaticType F n T.obj₂ :=
  fun h₂ ↦ h₂.2 ((F (n + 1)).ext_of_isTriangulatedClosed₂ T hT h₁ h₃)

end ChromaticFiltration

namespace BalmerSpectrum

section ToThickSubcategory

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [MonoidalCategory C]

/-- View a point of `BalmerSpectrum C` as a bundled `Triangulated.ThickSubcategory C`. -/
def toThickSubcategory (P : BalmerSpectrum C) : Triangulated.ThickSubcategory C :=
  ⟨P.carrier, inferInstance⟩

/-- The carrier of `P.toThickSubcategory` is `P.carrier`. -/
@[simp, grind =]
theorem carrier_toThickSubcategory (P : BalmerSpectrum C) :
    P.toThickSubcategory.carrier = P.carrier := (rfl)

end ToThickSubcategory

end BalmerSpectrum

private lemma isZero_prod_iff (D : Type u) [Category.{v} D] [Preadditive D] (X : D × D) :
    IsZero X ↔ IsZero X.1 ∧ IsZero X.2 :=
  ⟨fun h ↦ ⟨(CategoryTheory.Prod.fst D D).map_isZero h,
      (CategoryTheory.Prod.snd D D).map_isZero h⟩,
    fun ⟨h₁, h₂⟩ ↦ (IsZero.iff_id_eq_zero X).2
      (Prod.hom_ext (h₁.eq_of_src _ _) (h₂.eq_of_src _ _))⟩

namespace BalmerSpectrum

section ProductPrimes

variable (D : Type u) [Category.{v} D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [MonoidalCategory D]

/-- First-coordinate Balmer prime `{(X₁, X₂) : D × D | IsZero X₁}` on `D × D`. -/
noncomputable def prodFst [ObjectProperty.IsPrimeThickIdeal (IsZero (C := D))] :
    BalmerSpectrum (D × D) :=
  comap (CategoryTheory.Prod.fst D D) ⟨IsZero (C := D), inferInstance⟩

/-- Second-coordinate Balmer prime `{(X₁, X₂) : D × D | IsZero X₂}` on `D × D`. -/
noncomputable def prodSnd [ObjectProperty.IsPrimeThickIdeal (IsZero (C := D))] :
    BalmerSpectrum (D × D) :=
  comap (CategoryTheory.Prod.snd D D) ⟨IsZero (C := D), inferInstance⟩

/-- The carrier of `prodFst D` is the inverse image of `IsZero` along `Prod.fst D D`. -/
@[simp, grind =]
theorem carrier_prodFst [ObjectProperty.IsPrimeThickIdeal (IsZero (C := D))] :
    (prodFst D).carrier =
      ObjectProperty.inverseImage (IsZero (C := D)) (CategoryTheory.Prod.fst D D) := (rfl)

/-- The carrier of `prodSnd D` is the inverse image of `IsZero` along `Prod.snd D D`. -/
@[simp, grind =]
theorem carrier_prodSnd [ObjectProperty.IsPrimeThickIdeal (IsZero (C := D))] :
    (prodSnd D).carrier =
      ObjectProperty.inverseImage (IsZero (C := D)) (CategoryTheory.Prod.snd D D) := (rfl)

/-- The two coordinate Balmer primes `prodFst D` and `prodSnd D` on `D × D` are distinct. -/
theorem prodFst_ne_prodSnd [ObjectProperty.IsPrimeThickIdeal (IsZero (C := D))] :
    prodFst D ≠ prodSnd D :=
  fun h ↦ ObjectProperty.inverseImage_fst_ne_inverseImage_snd
    (IsZero (C := D)) (IsZero (C := D)) (congrArg BalmerSpectrum.carrier h)

/-- The intersection of `prodFst D` and `prodSnd D` equals `IsZero` on `D × D`. -/
theorem carrier_prodFst_inf_prodSnd [ObjectProperty.IsPrimeThickIdeal (IsZero (C := D))] :
    (prodFst D).carrier ⊓ (prodSnd D).carrier = IsZero (C := D × D) := by
  ext X
  rw [ObjectProperty.prop_inf_iff, carrier_prodFst, carrier_prodSnd]
  exact (isZero_prod_iff D X).symm

end ProductPrimes

end BalmerSpectrum

namespace Triangulated

section ProductSeparation

variable (D : Type u) [Category.{v} D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [MonoidalCategory D]

/-- On `D × D`, `IsZero (C := D × D)` is a radical thick tensor ideal. -/
instance instIsRadicalTensorIdealIsZeroProd [ObjectProperty.IsPrimeThickIdeal (IsZero (C := D))] :
    ObjectProperty.IsRadicalTensorIdeal (IsZero (C := D × D)) := by
  rw [← BalmerSpectrum.carrier_prodFst_inf_prodSnd D]; infer_instance

/-- On `D × D` (with `MonoidalPreadditive D` and `IsPrimeThickIdeal (IsZero (C := D))`), the
radical thick tensor ideal `IsZero (C := D × D)` is **not** a prime thick tensor ideal. -/
theorem not_isPrimeThickIdeal_isZero_prod [MonoidalPreadditive D]
    [ObjectProperty.IsPrimeThickIdeal (IsZero (C := D))] :
    ¬ ObjectProperty.IsPrimeThickIdeal (IsZero (C := D × D)) := by
  intro hP
  have h10 : IsZero (((𝟙_ D, (0 : D)) : D × D) ⊗ (0, 𝟙_ D)) :=
    (isZero_prod_iff D _).2 ⟨(tensorLeft (𝟙_ D)).map_isZero (isZero_zero D),
      (tensorRight (𝟙_ D)).map_isZero (isZero_zero D)⟩
  rcases hP.mem_or_mem_of_tensor h10 with hL | hR
  · exact ObjectProperty.IsPrimeThickIdeal.not_mem_unit (IsZero (C := D))
      ((isZero_prod_iff D _).1 hL).1
  · exact ObjectProperty.IsPrimeThickIdeal.not_mem_unit (IsZero (C := D))
      ((isZero_prod_iff D _).1 hR).2

/-- Canonical 3-stage chromatic thick filtration on `D × D`: `T 0 = ⊤`,
`T 1 = (BalmerSpectrum.prodFst D).carrier`, and `T (n + 2) = IsZero (C := D × D)`. -/
noncomputable def prodChromaticTower [ObjectProperty.IsPrimeThickIdeal (IsZero (C := D))] :
    ℕ → ObjectProperty (D × D)
  | 0 => ⊤
  | 1 => (BalmerSpectrum.prodFst D).carrier
  | _ + 2 => IsZero (C := D × D)

/-- Stage `0` of `prodChromaticTower D` is `⊤`. -/
@[simp, grind =]
theorem prodChromaticTower_zero [ObjectProperty.IsPrimeThickIdeal (IsZero (C := D))] :
    prodChromaticTower D 0 = ⊤ := (rfl)

/-- Stage `1` of `prodChromaticTower D` is `(BalmerSpectrum.prodFst D).carrier`. -/
@[simp, grind =]
theorem prodChromaticTower_one [ObjectProperty.IsPrimeThickIdeal (IsZero (C := D))] :
    prodChromaticTower D 1 = (BalmerSpectrum.prodFst D).carrier := (rfl)

/-- Every stage `n + 2` of `prodChromaticTower D` is `IsZero (C := D × D)`. -/
@[simp, grind =]
theorem prodChromaticTower_add_two [ObjectProperty.IsPrimeThickIdeal (IsZero (C := D))] (n : ℕ) :
    prodChromaticTower D (n + 2) = IsZero (C := D × D) := (rfl)

/-- Each stage of `prodChromaticTower D` is a thick subcategory of `D × D`. -/
instance instIsThickProdChromaticTower [ObjectProperty.IsPrimeThickIdeal (IsZero (C := D))]
    (n : ℕ) : (prodChromaticTower D n).IsThick := by
  match n with
  | 0 => rw [prodChromaticTower_zero]; infer_instance
  | 1 => rw [prodChromaticTower_one]; infer_instance
  | _ + 2 => rw [prodChromaticTower_add_two]; infer_instance

/-- `prodChromaticTower D` is an antitone descending sequence of thick subcategories. -/
theorem antitone_prodChromaticTower [ObjectProperty.IsPrimeThickIdeal (IsZero (C := D))] :
    Antitone (prodChromaticTower D) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  match n with
  | 0 => rw [prodChromaticTower_zero]; exact le_top
  | 1 => rw [prodChromaticTower_one, prodChromaticTower_add_two]
         exact ObjectProperty.isZero_le_of_isThick _
  | _ + 2 => rw [prodChromaticTower_add_two, prodChromaticTower_add_two]

/-- `(𝟙_ D, 0)` has chromatic type `0` along `prodChromaticTower D`. -/
theorem isChromaticType_zero_prodChromaticTower
    [ObjectProperty.IsPrimeThickIdeal (IsZero (C := D))] :
    IsChromaticType (prodChromaticTower D) 0 (𝟙_ D, (0 : D)) := by
  rw [isChromaticType_iff, prodChromaticTower_zero, prodChromaticTower_one,
    BalmerSpectrum.carrier_prodFst]
  exact ⟨trivial, ObjectProperty.IsPrimeThickIdeal.not_mem_unit (IsZero (C := D))⟩

/-- `(0, 𝟙_ D)` has chromatic type `1` along `prodChromaticTower D`. -/
theorem isChromaticType_one_prodChromaticTower
    [ObjectProperty.IsPrimeThickIdeal (IsZero (C := D))] :
    IsChromaticType (prodChromaticTower D) 1 ((0 : D), 𝟙_ D) := by
  rw [isChromaticType_iff, prodChromaticTower_one,
    show (1 + 1 : ℕ) = 0 + 2 from rfl, prodChromaticTower_add_two,
    BalmerSpectrum.carrier_prodFst]
  exact ⟨isZero_zero D, fun hZ ↦
    ObjectProperty.IsPrimeThickIdeal.not_mem_unit (IsZero (C := D))
      ((isZero_prod_iff D _).1 hZ).2⟩

end ProductSeparation

end Triangulated

end CategoryTheory

section ConcreteFieldHomotopyWitness

open CategoryTheory CategoryTheory.Limits ZeroObject MonoidalCategory HomologicalComplex

namespace HomotopyCategory

section Field

variable {k : Type u} [Field k]

private instance instMonoidalPreadditiveCochainComplexModuleCat :
    MonoidalPreadditive (CochainComplex (ModuleCat.{u} k) ℤ) where
  whiskerLeft_zero := mapBifunctorMap_zero_right (curriedTensor _) _ _ _ _
  zero_whiskerRight := mapBifunctorMap_zero_left (curriedTensor _) _ _ _ _
  whiskerLeft_add _ _ := by
    apply Hom.ext; funext j; apply mapBifunctor.hom_ext; intro _ _ _; simp [Preadditive.add_comp]
  add_whiskerRight _ _ := by
    apply Hom.ext; funext j; apply mapBifunctor.hom_ext; intro _ _ _; simp [Preadditive.add_comp]

/-- Chain homotopy of `k`-linear cochain complexes is stable under monoidal whiskering. -/
noncomputable instance instIsMonoidalHomotopicModuleCat :
    (homotopic (ModuleCat.{u} k) (ComplexShape.up ℤ)).IsMonoidal where
  whiskerLeft X _ _ _ _ :=
    fun ⟨h⟩ ↦ ⟨mapBifunctorMapHomotopy₂ (𝟙 X) h (curriedTensor _) _⟩
  whiskerRight Z := fun ⟨h⟩ ↦ ⟨mapBifunctorMapHomotopy₁ h (𝟙 Z) (curriedTensor _) _⟩

private instance instMonoidalPreadditiveQuotientHomotopicModuleCat :
    MonoidalPreadditive
      (CategoryTheory.Quotient (homotopic (ModuleCat.{u} k) (ComplexShape.up ℤ))) where
  whiskerLeft_zero := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩
    change (CategoryTheory.Quotient.functor _).obj X ◁
      (0 : (CategoryTheory.Quotient.functor _).obj Y ⟶
        (CategoryTheory.Quotient.functor _).obj Z) = 0
    rw [← (CategoryTheory.Quotient.functor _).map_zero, CategoryTheory.Quotient.whiskerLeft_map,
      MonoidalPreadditive.whiskerLeft_zero, Functor.map_zero]
  zero_whiskerRight := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩
    change (0 : (CategoryTheory.Quotient.functor _).obj Y ⟶
        (CategoryTheory.Quotient.functor _).obj Z) ▷
      (CategoryTheory.Quotient.functor _).obj X = 0
    rw [← (CategoryTheory.Quotient.functor _).map_zero, CategoryTheory.Quotient.map_whiskerRight,
      MonoidalPreadditive.zero_whiskerRight, Functor.map_zero]
  whiskerLeft_add := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩ f g
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective g
    change (CategoryTheory.Quotient.functor _).obj X ◁ (_ + _) =
      (CategoryTheory.Quotient.functor _).obj X ◁ _ +
        (CategoryTheory.Quotient.functor _).obj X ◁ _
    rw [← Functor.map_add, CategoryTheory.Quotient.whiskerLeft_map,
      MonoidalPreadditive.whiskerLeft_add, Functor.map_add,
      CategoryTheory.Quotient.whiskerLeft_map, CategoryTheory.Quotient.whiskerLeft_map]
  add_whiskerRight := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩ f g
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective g
    change (_ + _) ▷ (CategoryTheory.Quotient.functor _).obj X =
      _ ▷ (CategoryTheory.Quotient.functor _).obj X +
        _ ▷ (CategoryTheory.Quotient.functor _).obj X
    rw [← Functor.map_add, CategoryTheory.Quotient.map_whiskerRight,
      MonoidalPreadditive.add_whiskerRight, Functor.map_add,
      CategoryTheory.Quotient.map_whiskerRight, CategoryTheory.Quotient.map_whiskerRight]

/-- Monoidal category structure on `HomotopyCategory (ModuleCat k) (ComplexShape.up ℤ)`. -/
noncomputable instance instMonoidalCategoryModuleCat :
    MonoidalCategory (HomotopyCategory (ModuleCat.{u} k) (ComplexShape.up ℤ)) :=
  inferInstanceAs
    (MonoidalCategory (CategoryTheory.Quotient (homotopic (ModuleCat.{u} k) (ComplexShape.up ℤ))))

/-- `MonoidalPreadditive` structure on `HomotopyCategory (ModuleCat k) (ComplexShape.up ℤ)`. -/
noncomputable instance instMonoidalPreadditiveModuleCat :
    MonoidalPreadditive (HomotopyCategory (ModuleCat.{u} k) (ComplexShape.up ℤ)) :=
  inferInstanceAs
    (MonoidalPreadditive
      (CategoryTheory.Quotient (homotopic (ModuleCat.{u} k) (ComplexShape.up ℤ))))

/-- The homotopy quotient functor on `k`-linear cochain complexes is strong monoidal. -/
noncomputable instance instMonoidalQuotientModuleCat :
    (quotient (ModuleCat.{u} k) (ComplexShape.up ℤ)).Monoidal :=
  inferInstanceAs
    ((CategoryTheory.Quotient.functor
      (homotopic (ModuleCat.{u} k) (ComplexShape.up ℤ))).Monoidal)

/-- Over a field `k`, a cochain complex becomes zero in the homotopy category iff it is acyclic. -/
theorem isZero_quotient_obj_iff_acyclic (K : CochainComplex (ModuleCat.{u} k) ℤ) :
    IsZero ((quotient (ModuleCat.{u} k) (ComplexShape.up ℤ)).obj K) ↔ K.Acyclic := by
  refine ⟨fun hZ n ↦ (HomologicalComplex.exactAt_iff_isZero_homology K n).2
    (((homologyFunctor _ _ n).map_isZero hZ).of_iso ((homologyFunctorFactors _ _ n).app K).symm),
    fun hK ↦ (isZero_quotient_obj_iff K).2 ?_⟩
  obtain ⟨L, hL, ⟨e⟩⟩ := K.exists_homotopyEquiv_d_eq_zero
  have hLX (i : ℤ) : IsZero (L.X i) :=
    ((hK i).isZero_homology.of_iso (e.toHomologyIso i).symm).of_iso
      (L.XIsoHomologyOfDEqZero i (hL _ _) (hL _ _))
  exact ⟨e.homotopyHomInvId.symm.trans (Homotopy.ofEq (by
    ext i; simp [(hLX i).eq_zero_of_tgt (e.hom.f i)]))⟩

private lemma not_acyclic_tensorUnit_moduleCat :
    ¬ (HomologicalComplex.tensorUnit (ModuleCat.{u} k) (ComplexShape.up ℤ)).Acyclic := by
  intro hK
  let U := (single (ModuleCat.{u} k) (ComplexShape.up ℤ) 0).obj (𝟙_ (ModuleCat.{u} k))
  have h0 : IsZero (U.homology 0) :=
    (HomologicalComplex.exactAt_iff_isZero_homology U 0).1 (hK 0)
  have hd₁ : U.d (ComplexShape.prev (ComplexShape.up ℤ) 0) 0 = 0 :=
    (isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} k)) _ (by
      intro h; have hr : (ComplexShape.up ℤ).Rel (-1 : ℤ) 0 := by simp
      have hc := (ComplexShape.up ℤ).prev_eq' hr; omega)).eq_of_src _ _
  have hd₂ : U.d 0 (ComplexShape.next (ComplexShape.up ℤ) 0) = 0 :=
    (isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} k)) _ (by
      intro h; have hr : (ComplexShape.up ℤ).Rel 0 (1 : ℤ) := by simp
      have hc := (ComplexShape.up ℤ).next_eq' hr; omega)).eq_of_tgt _ _
  have hU₀ : IsZero (U.X 0) := h0.of_iso (U.XIsoHomologyOfDEqZero 0 hd₁ hd₂)
  have he : IsZero (𝟙_ (ModuleCat.{u} k)) :=
    hU₀.of_iso (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} k))).symm
  have hmap := ModuleCat.hom_ext_iff.1 (he.eq_of_src (𝟙 (ModuleCat.of k k)) 0)
  exact one_ne_zero (LinearMap.congr_fun hmap (1 : k))

/-- Over any field `k`, `Limits.IsZero` in `HomotopyCategory (ModuleCat k) (ComplexShape.up ℤ)` is
a prime thick tensor ideal, proved via Künneth (`HomologicalComplex.homologyKunneth`) and
pure-tensor separation (`TauCeti.tmul_ne_zero`). -/
instance instIsPrimeThickIdealIsZeroModuleCat :
    ObjectProperty.IsPrimeThickIdeal
      (IsZero (C := HomotopyCategory (ModuleCat.{u} k) (ComplexShape.up ℤ))) where
  toIsThickTensorIdeal := {}
  exists_not_mem := ⟨𝟙_ _, fun hZ ↦
    not_acyclic_tensorUnit_moduleCat ((isZero_quotient_obj_iff_acyclic _).1
      (hZ.of_iso (Functor.Monoidal.εIso (quotient (ModuleCat.{u} k) (ComplexShape.up ℤ)))))⟩
  mem_or_mem_of_tensor {X Y} hXY := by
    by_contra! hnot
    obtain ⟨hX, hY⟩ := hnot
    obtain ⟨K, rfl⟩ := X.quotient_obj_surjective
    obtain ⟨L, rfl⟩ := Y.quotient_obj_surjective
    rw [isZero_quotient_obj_iff_acyclic] at hX hY
    have hKL : (K ⊗ L).Acyclic := (isZero_quotient_obj_iff_acyclic (K ⊗ L)).1
      (hXY.of_iso (Functor.Monoidal.μIso (quotient (ModuleCat.{u} k) (ComplexShape.up ℤ)) K L))
    simp only [HomologicalComplex.Acyclic, not_forall,
      HomologicalComplex.exactAt_iff_isZero_homology] at hX hY
    obtain ⟨p, hp⟩ := hX
    obtain ⟨q, hq⟩ := hY
    have hp_elem : ∃ x : K.homology p, x ≠ 0 := by
      by_contra! hall
      exact hp ((IsZero.iff_id_eq_zero _).2 (ModuleCat.hom_ext (LinearMap.ext fun z ↦ hall z)))
    have hq_elem : ∃ y : L.homology q, y ≠ 0 := by
      by_contra! hall
      exact hq ((IsZero.iff_id_eq_zero _).2 (ModuleCat.hom_ext (LinearMap.ext fun z ↦ hall z)))
    obtain ⟨x, hx⟩ := hp_elem
    obtain ⟨y, hy⟩ := hq_elem
    let ι := GradedObject.Monoidal.ιTensorObj
      (fun i ↦ K.homology i) (fun j ↦ L.homology j) p q (p + q) rfl
    let π : GradedObject.Monoidal.tensorObj
        (fun i ↦ K.homology i) (fun j ↦ L.homology j) (p + q) ⟶
          (K.homology p ⊗ L.homology q) :=
      GradedObject.Monoidal.tensorObjDesc fun i j _ ↦
        if h : i = p ∧ j = q then eqToHom (by rw [h.1, h.2]) else 0
    have hπ : ι ≫ π = 𝟙 (K.homology p ⊗ L.homology q) := by simp [ι, π]
    have hZpq : IsZero ((K.tensorObj L).homology (p + q)) :=
      (HomologicalComplex.exactAt_iff_isZero_homology _ (p + q)).1 (hKL (p + q))
    have hZmid : IsZero (GradedObject.Monoidal.tensorObj
        (fun i ↦ K.homology i) (fun j ↦ L.homology j) (p + q)) :=
      hZpq.of_iso (asIso (homologyKunneth K L (p + q)))
    have hZsrc : IsZero (K.homology p ⊗ L.homology q) := by
      rw [IsZero.iff_id_eq_zero, ← hπ, hZmid.eq_of_tgt ι 0, zero_comp]
    have hxy : TensorProduct.tmul k x y ≠ 0 := TauCeti.tmul_ne_zero hx hy
    have hzero_id := ModuleCat.hom_ext_iff.1 (hZsrc.eq_of_src (𝟙 _) 0)
    exact hxy (LinearMap.congr_fun hzero_id (TensorProduct.tmul k x y))

end Field

section RatInstantiation

/-- Concrete unconditional instantiation over `ℚ`: the two coordinate Balmer primes on the product
triangulated category `K(Mod_ℚ) × K(Mod_ℚ)` are distinct. -/
theorem ratProdFstBalmerSpectrum_ne_snd :
    CategoryTheory.BalmerSpectrum.prodFst
        (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) ≠
      CategoryTheory.BalmerSpectrum.prodSnd
        (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) :=
  CategoryTheory.BalmerSpectrum.prodFst_ne_prodSnd _

/-- Concrete unconditional non-vacuity witness over `ℚ`: on `K(Mod_ℚ) × K(Mod_ℚ)`,
`IsZero` is a radical thick tensor ideal that is not prime. -/
theorem not_isPrimeThickIdeal_isZero_ratProd :
    ¬ ObjectProperty.IsPrimeThickIdeal
        (IsZero (C := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) ×
          HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ))) :=
  CategoryTheory.Triangulated.not_isPrimeThickIdeal_isZero_prod _

/-- Concrete unconditional witness of chromatic type `0` on `K(Mod_ℚ) × K(Mod_ℚ)`. -/
theorem isChromaticType_zero_ratProd :
    CategoryTheory.IsChromaticType
      (CategoryTheory.Triangulated.prodChromaticTower
        (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)))
      0 (𝟙_ (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)),
        (0 : HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ))) :=
  CategoryTheory.Triangulated.isChromaticType_zero_prodChromaticTower _

/-- Concrete unconditional witness of chromatic type `1` on `K(Mod_ℚ) × K(Mod_ℚ)`. -/
theorem isChromaticType_one_ratProd :
    CategoryTheory.IsChromaticType
      (CategoryTheory.Triangulated.prodChromaticTower
        (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)))
      1 ((0 : HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)),
        𝟙_ (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ))) :=
  CategoryTheory.Triangulated.isChromaticType_one_prodChromaticTower _

end RatInstantiation

end HomotopyCategory

end ConcreteFieldHomotopyWitness

end
