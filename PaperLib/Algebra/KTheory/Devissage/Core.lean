module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian

/-!
# Serre Quotient Categories and Subcategory Filtrations

For an abelian category `C` and a Serre class `P : ObjectProperty C` (`[P.IsSerreClass]`), this
module establishes the shared categorical localization and filtration foundations used across
Quillen's dévissage and localization theorems (Quillen 1973, §5; Srinivas 1996, Ch. 4; Weibel
2013, Ch. II, §6 and Ch. V, §§4–6):

* `SerreQuotient P`: the Gabriel–Serre quotient category `C / P` localized at `P.isoModSerre`,
  equipped with `Category`, `Preadditive`, and `Abelian` instances.
* `serreQuotientFunctor P : C ⥤ SerreQuotient P`: the exact additive localization functor, with
  `isConflationExact_serreQuotientFunctor`, `serreQuotientFunctor_isZero_iff`, and induced
  homomorphism `serreQuotientK0Map P : AbelianK0 C →+ AbelianK0 (SerreQuotient P)`.
* `HasFiniteSubcatFiltration P X`: inductive predicate characterizing objects `X : C` admitting a
  finite filtration whose graded pieces satisfy `P`, closed under zero objects, `P`-objects,
  isomorphisms, binary biproducts, and short exact extensions.
-/

public section

noncomputable section

namespace PaperLib.Algebra.KTheory

open CategoryTheory CategoryTheory.Limits ZeroObject

universe w w' v u

section SerreQuotientAndFiltration

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **Gabriel–Serre quotient category** `C / P` of an abelian category `C` with respect to a Serre
class `P : ObjectProperty C`, constructed as `P.isoModSerre.Localization`. -/
@[expose] def SerreQuotient (P : ObjectProperty C) [P.IsSerreClass] : Type u :=
  P.isoModSerre.Localization

/-- Category instance on `SerreQuotient P`. -/
instance instCategorySerreQuotient (P : ObjectProperty C) [P.IsSerreClass] :
    Category (SerreQuotient P) :=
  inferInstanceAs (Category P.isoModSerre.Localization)

/-- Preadditive structure on `SerreQuotient P` via calculus of left and right fractions. -/
instance instPreadditiveSerreQuotient (P : ObjectProperty C) [P.IsSerreClass] :
    Preadditive (SerreQuotient P) :=
  inferInstanceAs (Preadditive P.isoModSerre.Localization)

/-- Canonical localization functor `Q_P : C ⥤ SerreQuotient P`. -/
@[expose] def serreQuotientFunctor (P : ObjectProperty C) [P.IsSerreClass] : C ⥤ SerreQuotient P :=
  P.isoModSerre.Q

/-- Additivity of `serreQuotientFunctor P`. -/
instance instAdditiveSerreQuotientFunctor (P : ObjectProperty C) [P.IsSerreClass] :
    (serreQuotientFunctor P).Additive :=
  inferInstanceAs P.isoModSerre.Q.Additive

/-- Universal localization property of `serreQuotientFunctor P` with respect to `P.isoModSerre`. -/
instance instIsLocalizationSerreQuotientFunctor (P : ObjectProperty C) [P.IsSerreClass] :
    (serreQuotientFunctor P).IsLocalization P.isoModSerre :=
  inferInstanceAs (P.isoModSerre.Q.IsLocalization P.isoModSerre)

/-- Abelian category structure on `SerreQuotient P`. -/
instance instAbelianSerreQuotient (P : ObjectProperty C) [P.IsSerreClass] :
    Abelian (SerreQuotient P) :=
  ObjectProperty.SerreClassLocalization.abelian (serreQuotientFunctor P) P

/-- `serreQuotientFunctor P` preserves finite limits. -/
instance instPreservesFiniteLimitsSerreQuotientFunctor (P : ObjectProperty C) [P.IsSerreClass] :
    PreservesFiniteLimits (serreQuotientFunctor P) :=
  ObjectProperty.SerreClassLocalization.preservesFiniteLimits (serreQuotientFunctor P) P

/-- `serreQuotientFunctor P` preserves finite colimits. -/
instance instPreservesFiniteColimitsSerreQuotientFunctor (P : ObjectProperty C) [P.IsSerreClass] :
    PreservesFiniteColimits (serreQuotientFunctor P) :=
  ObjectProperty.SerreClassLocalization.preservesFiniteColimits (serreQuotientFunctor P) P

/-- `serreQuotientFunctor P` is conflation-exact between canonical abelian exact structures. -/
theorem isConflationExact_serreQuotientFunctor (P : ObjectProperty C) [P.IsSerreClass] :
    (TauCeti.ExactStructure.abelian C).IsConflationExact
      (TauCeti.ExactStructure.abelian (SerreQuotient P)) (serreQuotientFunctor P) :=
  TauCeti.ExactStructure.isConflationExact_abelian (serreQuotientFunctor P)

/-- An object `X : C` becomes isomorphic to zero in `SerreQuotient P` if and only if `P X` holds. -/
theorem serreQuotientFunctor_isZero_iff (P : ObjectProperty C) [P.IsSerreClass] (X : C) :
    IsZero ((serreQuotientFunctor P).obj X) ↔ P X :=
  ObjectProperty.SerreClassLocalization.isZero_obj_iff (serreQuotientFunctor P) P X

/-- A morphism `f : X ⟶ Y` in `C` becomes an isomorphism in `SerreQuotient P` if and only if
`P.isoModSerre f` holds (both `kernel f` and `cokernel f` lie in `P`). -/
theorem serreQuotientFunctor_isIso_iff (P : ObjectProperty C) [P.IsSerreClass]
    {X Y : C} (f : X ⟶ Y) :
    IsIso ((serreQuotientFunctor P).map f) ↔ P.isoModSerre f :=
  ObjectProperty.SerreClassLocalization.isIso_map_iff (serreQuotientFunctor P) P f

/-- Induced Grothendieck group homomorphism `(Q_P)_* : K₀(C) →+ K₀(C / P)` along the exact Serre
quotient functor when `C` and `SerreQuotient P` are essentially small. -/
@[expose] def serreQuotientK0Map (P : ObjectProperty C) [P.IsSerreClass]
    [EssentiallySmall.{w} C] [EssentiallySmall.{w'} (SerreQuotient P)] :
    TauCeti.AbelianK0.{w} C →+ TauCeti.AbelianK0.{w'} (SerreQuotient P) :=
  TauCeti.AbelianK0.map (serreQuotientFunctor P)

/-- Evaluating `serreQuotientK0Map P` on a generator `AbelianK0.of X`. -/
@[simp]
theorem serreQuotientK0Map_of (P : ObjectProperty C) [P.IsSerreClass]
    [EssentiallySmall.{w} C] [EssentiallySmall.{w'} (SerreQuotient P)] (X : C) :
    serreQuotientK0Map P (TauCeti.AbelianK0.of X) =
      TauCeti.AbelianK0.of ((serreQuotientFunctor P).obj X) :=
  TauCeti.AbelianK0.map_of (serreQuotientFunctor P) X

/-- Every object `X` belonging to the Serre class `P` has vanishing class in `K₀(C / P)`. -/
theorem serreQuotientK0Map_of_eq_zero_of_prop (P : ObjectProperty C) [P.IsSerreClass]
    [EssentiallySmall.{w} C] [EssentiallySmall.{w'} (SerreQuotient P)]
    {X : C} (hX : P X) :
    serreQuotientK0Map P (TauCeti.AbelianK0.of X) = 0 := by
  rw [serreQuotientK0Map_of]
  have hz : IsZero ((serreQuotientFunctor P).obj X) :=
    (serreQuotientFunctor_isZero_iff P X).mpr hX
  rw [TauCeti.AbelianK0.of_congr hz.isoZero]
  refine (TauCeti.AbelianK0.toExactK0 (SerreQuotient P)).injective ?_
  rw [map_zero, TauCeti.AbelianK0.toExactK0_of]
  exact TauCeti.ExactK0.of_zero (E := TauCeti.ExactStructure.abelian (SerreQuotient P))

/-- Inductive predicate stating that `X : C` admits a finite filtration whose successive
subquotients satisfy `P : ObjectProperty C` (generated from zero objects and `P`-objects by
isomorphisms and short exact extensions). -/
inductive HasFiniteSubcatFiltration (P : ObjectProperty C) : C → Prop
  | of_isZero {X : C} (hX : IsZero X) : HasFiniteSubcatFiltration P X
  | of_prop {X : C} (hX : P X) : HasFiniteSubcatFiltration P X
  | of_iso {X Y : C} (e : X ≅ Y) (hX : HasFiniteSubcatFiltration P X) :
      HasFiniteSubcatFiltration P Y
  | of_shortExact {S : ShortComplex C} (hS : S.ShortExact)
      (h₁ : HasFiniteSubcatFiltration P S.X₁)
      (h₃ : HasFiniteSubcatFiltration P S.X₃) :
      HasFiniteSubcatFiltration P S.X₂

namespace HasFiniteSubcatFiltration

/-- The canonical zero object `0 : C` admits a finite `P`-filtration for every `P`. -/
theorem zero (P : ObjectProperty C) : HasFiniteSubcatFiltration P (0 : C) :=
  of_isZero (Limits.isZero_zero C)

/-- Isomorphic objects admit finite `P`-filtrations together. -/
theorem iff_of_iso {P : ObjectProperty C} {X Y : C} (e : X ≅ Y) :
    HasFiniteSubcatFiltration P X ↔ HasFiniteSubcatFiltration P Y :=
  ⟨of_iso e, of_iso e.symm⟩

/-- Finite `P`-filtrations are closed under binary biproducts `X ⊞ Y`. -/
theorem biprod {P : ObjectProperty C} {X Y : C}
    (hX : HasFiniteSubcatFiltration P X) (hY : HasFiniteSubcatFiltration P Y) :
    HasFiniteSubcatFiltration P (X ⊞ Y) := by
  have hsplit : (TauCeti.biprodShortComplex X Y).ShortExact :=
    (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact
  exact of_shortExact hsplit hX hY

/-- Monotonicity of `HasFiniteSubcatFiltration` in the object property `P ≤ Q`. -/
theorem mono {P Q : ObjectProperty C} (hPQ : P ≤ Q) {X : C}
    (hX : HasFiniteSubcatFiltration P X) : HasFiniteSubcatFiltration Q X := by
  induction hX with
  | of_isZero hz => exact of_isZero hz
  | of_prop hp => exact of_prop (hPQ _ hp)
  | of_iso e _ ih => exact of_iso e ih
  | of_shortExact hS _ _ ih₁ ih₃ => exact of_shortExact hS ih₁ ih₃

/-- When `P` is a Serre class, every object admitting a finite `P`-filtration already satisfies
`P`. -/
theorem prop_of_isSerreClass {P : ObjectProperty C} [P.IsSerreClass] {X : C}
    (hX : HasFiniteSubcatFiltration P X) : P X := by
  induction hX with
  | of_isZero hz => exact P.prop_of_isZero hz
  | of_prop hp => exact hp
  | of_iso e _ ih => exact P.prop_of_iso e ih
  | of_shortExact hS _ _ ih₁ ih₃ => exact (P.prop_iff_of_shortExact hS).mpr ⟨ih₁, ih₃⟩

/-- When `P` is a Serre class, every object admitting a finite `P`-filtration maps to a zero object
in `SerreQuotient P`. -/
theorem isZero_serreQuotient_of_isSerreClass {P : ObjectProperty C} [P.IsSerreClass] {X : C}
    (hX : HasFiniteSubcatFiltration P X) :
    IsZero ((serreQuotientFunctor P).obj X) :=
  (serreQuotientFunctor_isZero_iff P X).mpr (prop_of_isSerreClass hX)

end HasFiniteSubcatFiltration

end SerreQuotientAndFiltration

end PaperLib.Algebra.KTheory
