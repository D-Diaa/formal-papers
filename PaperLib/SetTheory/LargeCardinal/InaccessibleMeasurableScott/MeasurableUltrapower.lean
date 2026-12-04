module

public import PaperLib.SetTheory.FineStructureDeterminacy.LargeCardinals
public import PaperLib.SetTheory.Combinatorics.SquarePrinciple.Mahlo

import PaperLib.SetTheory.Cardinal.ClubFilter
import PaperLib.SetTheory.Cardinal.LargeCardinalHierarchy
import PaperLib.SetTheory.Cardinal.WeakPower
import PaperLib.SetTheory.IteratedProperForcing.ClassUltrapower
import PaperLib.SetTheory.Ultrafilter.NormalUltrafilter
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.ZFC.Cardinal
import Mathlib.SetTheory.ZFC.Rank

/-!
# Inaccessible Cardinals, Measurable Cardinals, Normal Measures, Scott Ultrapowers, and Rowbottom's
Partition Theorem

Develops (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) the foundational
theory of inaccessible cardinals, measurable cardinals, normal measures, inaccessible rank models,
the transfinite iterated Mahlo hierarchy, Scott's ultrapower elementary embedding and
non-constructibility theorem, and Rowbottom's full `< κ`-color Ramsey and Silver–Rowbottom family
partition theorems:

1. **Weakly and strongly inaccessible cardinals**: `IsWeaklyInaccessibleCardinal` and
   `IsStronglyInaccessibleCardinal`, together with their characterizations, implications,
   Grothendieck-universe non-vacuity witnesses (`Cardinal.univ.{u, v}`), and sharpness negations at
   `0`, `ℵ₀`, successor cardinals, and `ℵ₁`.
2. **Measurable cardinals and normal measures**: `IsMeasurableCardinal` and `IsNormalMeasure`,
   the exact equivalence `isNormalMeasure_iff_fodor_regressive` between diagonal-intersection
   closure and Fodor's regressive-constant property for nonprincipal `κ`-complete ultrafilters on
   `κ.ord.ToType`, Hanf–Tarski's theorem `measurableCardinal_isStronglyInaccessible`, existence of
   a normal measure (`exists_normalMeasure_of_isMeasurableCardinal`), and principal/cofinite
   sharpness counterexamples.
3. **Inaccessible rank models (`V_ κ.ord`)**: `vonNeumann_ord_rankModel_of_isStronglyInaccessible`
   and `measurableCardinal_vonNeumann_ord_rankModel`, proving that for every strongly inaccessible
   (in particular, measurable) cardinal `κ`, the cumulative stage `V_ κ.ord` is transitive,
   contains `ZFSet.omega`, is closed under unordered pairs, powersets, and definable set-indexed
   unions `(ZFSet.image f I).sUnion`, and has cardinality `κ`.
4. **Iterated Mahlo hierarchy and stationary reflection**: `IsMahloCardinal`, `mahloStage`,
   `IsAlphaMahloCardinal`, and `IsKappaMahloCardinal`. Proves directly that every normal measure
   reflects stationary sets (`normalMeasure_reflects_stationary`), deduces measure-one
   concentration on `mahloStage κ α` for every `α < κ.ord` and on `κ`-Mahlo cardinals below `κ`,
   and concludes that every measurable cardinal is Mahlo, `κ`-Mahlo, and hyper-Mahlo.
5. **Scott's ultrapower and `V ≠ L`**: `normalMeasure_scottUltrapower_hasCriticalPoint`,
   `isMeasurableCardinal_iff_exists_criticalPoint`, and Scott's theorem
   `measurableCardinal_constructibleClass_ne_univ` showing that measurable cardinals contradict
   `ZFSet.constructibleClass = Set.univ`.
6. **Rowbottom and Silver–Rowbottom `< κ`-color partition theorems**:
   `normalMeasure_rowbottom_ramseyPartition` proving `κ → (U)^n_{<κ}` for every finite exponent
   `n : ℕ` and color type `γ` with `#γ < κ` by induction via `κ`-completeness and diagonal
   intersections, together with the simultaneous countable-family corollary
   `normalMeasure_rowbottom_allExponents`, the finite-subset form
   `normalMeasure_rowbottom_finsetPartition` (`[κ]^{<ω} → (U)^{<ω}_{<κ}`), the simultaneous
   `< κ`-family theorem `normalMeasure_rowbottom_familyPartition`, and the countable-image
   corollary `normalMeasure_rowbottom_bounded_countableImage`.

## Main declarations

- `SetTheory.WadgeMeasurablePcfGen.IsWeaklyInaccessibleCardinal`,
  `SetTheory.WadgeMeasurablePcfGen.IsStronglyInaccessibleCardinal`,
  `SetTheory.WadgeMeasurablePcfGen.IsMeasurableCardinal`,
  `SetTheory.WadgeMeasurablePcfGen.IsNormalMeasure`
- `SetTheory.WadgeMeasurablePcfGen.isNormalMeasure_iff_fodor_regressive`,
  `SetTheory.WadgeMeasurablePcfGen.measurableCardinal_isStronglyInaccessible`,
  `SetTheory.WadgeMeasurablePcfGen.exists_normalMeasure_of_isMeasurableCardinal`
- `SetTheory.WadgeMeasurablePcfGen.vonNeumann_ord_rankModel_of_isStronglyInaccessible`,
  `SetTheory.WadgeMeasurablePcfGen.measurableCardinal_vonNeumann_ord_rankModel`
- `SetTheory.WadgeMeasurablePcfGen.IsMahloCardinal`,
  `SetTheory.WadgeMeasurablePcfGen.IsAlphaMahloCardinal`,
  `SetTheory.WadgeMeasurablePcfGen.mahloStage`,
  `SetTheory.WadgeMeasurablePcfGen.IsKappaMahloCardinal`,
  `SetTheory.WadgeMeasurablePcfGen.normalMeasure_reflects_stationary`,
  `SetTheory.WadgeMeasurablePcfGen.measurableCardinal_isMahlo`,
  `SetTheory.WadgeMeasurablePcfGen.measurableCardinal_isKappaMahlo`
- `SetTheory.WadgeMeasurablePcfGen.normalMeasure_scottUltrapower_hasCriticalPoint`,
  `SetTheory.WadgeMeasurablePcfGen.isMeasurableCardinal_iff_exists_criticalPoint`,
  `SetTheory.WadgeMeasurablePcfGen.measurableCardinal_constructibleClass_ne_univ`
- `SetTheory.WadgeMeasurablePcfGen.normalMeasure_rowbottom_ramseyPartition`,
  `SetTheory.WadgeMeasurablePcfGen.normalMeasure_rowbottom_allExponents`,
  `SetTheory.WadgeMeasurablePcfGen.normalMeasure_rowbottom_finsetPartition`,
  `SetTheory.WadgeMeasurablePcfGen.normalMeasure_rowbottom_familyPartition`,
  `SetTheory.WadgeMeasurablePcfGen.normalMeasure_rowbottom_bounded_countableImage`
-/

public section

namespace SetTheory.WadgeMeasurablePcfGen

open Cardinal Ordinal Filter Set
open scoped ZFSet

universe u v

/-! ### Weakly and strongly inaccessible cardinals -/

/-- A cardinal `κ` is weakly inaccessible if it is uncountable, regular, and a limit cardinal. -/
def IsWeaklyInaccessibleCardinal (κ : Cardinal.{u}) : Prop :=
  κ.IsWeaklyInaccessible

/-- Characterization of weak inaccessibility as uncountable, regular, and limit. -/
@[simp]
theorem isWeaklyInaccessibleCardinal_iff {κ : Cardinal.{u}} :
    IsWeaklyInaccessibleCardinal κ ↔ ℵ₀ < κ ∧ κ.IsRegular ∧ Order.IsSuccLimit κ :=
  Cardinal.isWeaklyInaccessible_iff

/-- A weakly inaccessible cardinal is strictly greater than `ℵ₀`. -/
theorem IsWeaklyInaccessibleCardinal.aleph0_lt {κ : Cardinal.{u}}
    (hκ : IsWeaklyInaccessibleCardinal κ) : ℵ₀ < κ :=
  (isWeaklyInaccessibleCardinal_iff.mp hκ).1

/-- A weakly inaccessible cardinal is regular. -/
theorem IsWeaklyInaccessibleCardinal.isRegular {κ : Cardinal.{u}}
    (hκ : IsWeaklyInaccessibleCardinal κ) : κ.IsRegular :=
  (isWeaklyInaccessibleCardinal_iff.mp hκ).2.1

/-- A weakly inaccessible cardinal is a limit cardinal. -/
theorem IsWeaklyInaccessibleCardinal.isSuccLimit {κ : Cardinal.{u}}
    (hκ : IsWeaklyInaccessibleCardinal κ) : Order.IsSuccLimit κ :=
  (isWeaklyInaccessibleCardinal_iff.mp hκ).2.2

/-- A cardinal `κ` is strongly inaccessible if it is uncountable, regular, and a strong limit. -/
def IsStronglyInaccessibleCardinal (κ : Cardinal.{u}) : Prop :=
  κ.IsInaccessible

/-- Definitional characterization of strong inaccessibility. -/
theorem isStronglyInaccessibleCardinal_def (κ : Cardinal.{u}) :
    IsStronglyInaccessibleCardinal κ = κ.IsInaccessible := by
  rw [IsStronglyInaccessibleCardinal]

/-- Characterization of strong inaccessibility as uncountable, regular, and strong limit. -/
@[simp]
theorem isStronglyInaccessibleCardinal_iff {κ : Cardinal.{u}} :
    IsStronglyInaccessibleCardinal κ ↔ ℵ₀ < κ ∧ κ.IsRegular ∧ κ.IsStrongLimit :=
  Cardinal.isInaccessible_def

/-- Strong inaccessibility is equivalent to weak inaccessibility plus strong-limit closure. -/
theorem isStronglyInaccessibleCardinal_iff_weakly_and_strongLimit {κ : Cardinal.{u}} :
    IsStronglyInaccessibleCardinal κ ↔
      IsWeaklyInaccessibleCardinal κ ∧ κ.IsStrongLimit :=
  Cardinal.isInaccessible_iff_isWeaklyInaccessible_and_isStrongLimit

/-- Every strongly inaccessible cardinal is weakly inaccessible. -/
theorem IsStronglyInaccessibleCardinal.isWeaklyInaccessibleCardinal {κ : Cardinal.{u}}
    (hκ : IsStronglyInaccessibleCardinal κ) : IsWeaklyInaccessibleCardinal κ :=
  Cardinal.IsInaccessible.isWeaklyInaccessible hκ

/-- Every strongly inaccessible cardinal is uncountable. -/
theorem IsStronglyInaccessibleCardinal.aleph0_lt {κ : Cardinal.{u}}
    (hκ : IsStronglyInaccessibleCardinal κ) : ℵ₀ < κ :=
  Cardinal.IsInaccessible.aleph0_lt hκ

/-- Every strongly inaccessible cardinal is regular. -/
theorem IsStronglyInaccessibleCardinal.isRegular {κ : Cardinal.{u}}
    (hκ : IsStronglyInaccessibleCardinal κ) : κ.IsRegular :=
  Cardinal.IsInaccessible.isRegular hκ

/-- Every strongly inaccessible cardinal is a strong limit cardinal. -/
theorem IsStronglyInaccessibleCardinal.isStrongLimit {κ : Cardinal.{u}}
    (hκ : IsStronglyInaccessibleCardinal κ) : κ.IsStrongLimit :=
  Cardinal.IsInaccessible.isStrongLimit hκ

/-- Strong-limit exponentiation bound below a strongly inaccessible cardinal. -/
theorem IsStronglyInaccessibleCardinal.two_power_lt {κ μ : Cardinal.{u}}
    (hκ : IsStronglyInaccessibleCardinal κ) (hμ : μ < κ) : (2 : Cardinal.{u}) ^ μ < κ :=
  hκ.isStrongLimit.isStrongPrelimit hμ

/-- Concrete non-vacuity witness: the universe cardinal `Cardinal.univ.{u, v}` is strongly
inaccessible. -/
theorem isStronglyInaccessibleCardinal_univ :
    IsStronglyInaccessibleCardinal Cardinal.univ.{u, v} :=
  Cardinal.IsInaccessible.univ

/-- Concrete non-vacuity witness: `Cardinal.univ.{u, v}` is weakly inaccessible. -/
theorem isWeaklyInaccessibleCardinal_univ :
    IsWeaklyInaccessibleCardinal Cardinal.univ.{u, v} :=
  Cardinal.IsWeaklyInaccessible.univ

/-- Sharpness witness: `0` is not weakly inaccessible. -/
theorem not_isWeaklyInaccessibleCardinal_zero :
    ¬ IsWeaklyInaccessibleCardinal (0 : Cardinal.{u}) :=
  Cardinal.not_isWeaklyInaccessible_zero

/-- Sharpness witness: `ℵ₀` is not weakly inaccessible. -/
theorem not_isWeaklyInaccessibleCardinal_aleph0 :
    ¬ IsWeaklyInaccessibleCardinal (ℵ₀ : Cardinal.{u}) :=
  Cardinal.not_isWeaklyInaccessible_aleph0

/-- Sharpness witness: no successor cardinal is weakly inaccessible. -/
theorem not_isWeaklyInaccessibleCardinal_succ (μ : Cardinal.{u}) :
    ¬ IsWeaklyInaccessibleCardinal (Order.succ μ) :=
  Cardinal.not_isWeaklyInaccessible_succ μ

/-- Sharpness witness: `0` is not strongly inaccessible. -/
theorem not_isStronglyInaccessibleCardinal_zero :
    ¬ IsStronglyInaccessibleCardinal (0 : Cardinal.{u}) := fun h ↦
  not_isWeaklyInaccessibleCardinal_zero h.isWeaklyInaccessibleCardinal

/-- Sharpness witness: `ℵ₀` is not strongly inaccessible. -/
theorem not_isStronglyInaccessibleCardinal_aleph0 :
    ¬ IsStronglyInaccessibleCardinal (ℵ₀ : Cardinal.{u}) := fun h ↦
  not_isWeaklyInaccessibleCardinal_aleph0 h.isWeaklyInaccessibleCardinal

/-- Sharpness witness: no successor cardinal is strongly inaccessible. -/
theorem not_isStronglyInaccessibleCardinal_succ (μ : Cardinal.{u}) :
    ¬ IsStronglyInaccessibleCardinal (Order.succ μ) := fun h ↦
  not_isWeaklyInaccessibleCardinal_succ μ h.isWeaklyInaccessibleCardinal

/-- Sharpness witness: `ℵ₁` is not strongly inaccessible. -/
theorem not_isStronglyInaccessibleCardinal_aleph_one :
    ¬ IsStronglyInaccessibleCardinal (ℵ₁ : Cardinal.{u}) := by
  rw [← Cardinal.succ_aleph0]
  exact not_isStronglyInaccessibleCardinal_succ ℵ₀

/-! ### Measurable cardinals and normal measures -/

/-- A cardinal `κ` is measurable if `ℵ₀ < κ` and `κ.ord.ToType` carries a nonprincipal
`κ`-complete ultrafilter. -/
def IsMeasurableCardinal (κ : Cardinal.{u}) : Prop :=
  κ.IsMeasurable

/-- Definitional equation for `IsMeasurableCardinal`. -/
theorem isMeasurableCardinal_def (κ : Cardinal.{u}) :
    IsMeasurableCardinal κ = κ.IsMeasurable := by
  rw [IsMeasurableCardinal]

/-- Characterization of measurable cardinals via nonprincipal `κ`-complete ultrafilters on
`κ.ord.ToType`. -/
@[simp]
theorem isMeasurableCardinal_iff {κ : Cardinal.{u}} :
    IsMeasurableCardinal κ ↔
      ℵ₀ < κ ∧ ∃ U : Ultrafilter κ.ord.ToType,
        (U : Filter κ.ord.ToType).IsKappaComplete κ ∧
          (U : Filter κ.ord.ToType).IsNonprincipal :=
  Cardinal.isMeasurable_iff

/-- A measurable cardinal is uncountable. -/
theorem IsMeasurableCardinal.aleph0_lt {κ : Cardinal.{u}} (hκ : IsMeasurableCardinal κ) :
    ℵ₀ < κ :=
  Cardinal.IsMeasurable.aleph0_lt hκ

/-- A measurable cardinal is regular. -/
theorem IsMeasurableCardinal.isRegular {κ : Cardinal.{u}} (hκ : IsMeasurableCardinal κ) :
    κ.IsRegular :=
  Cardinal.IsMeasurable.isRegular hκ

/-- A measurable cardinal is a strong limit cardinal. -/
theorem IsMeasurableCardinal.isStrongLimit {κ : Cardinal.{u}} (hκ : IsMeasurableCardinal κ) :
    κ.IsStrongLimit :=
  Cardinal.IsMeasurable.isStrongLimit hκ

/-- Hanf–Tarski theorem: every measurable cardinal is strongly inaccessible. -/
theorem measurableCardinal_isStronglyInaccessible {κ : Cardinal.{u}}
    (hκ : IsMeasurableCardinal κ) : IsStronglyInaccessibleCardinal κ :=
  Cardinal.IsMeasurable.isInaccessible hκ

/-- Every measurable cardinal is weakly inaccessible. -/
theorem measurableCardinal_isWeaklyInaccessible {κ : Cardinal.{u}}
    (hκ : IsMeasurableCardinal κ) : IsWeaklyInaccessibleCardinal κ :=
  (measurableCardinal_isStronglyInaccessible hκ).isWeaklyInaccessibleCardinal

/-- Sharpness witness: `0` is not measurable. -/
theorem not_isMeasurableCardinal_zero : ¬ IsMeasurableCardinal (0 : Cardinal.{u}) :=
  Cardinal.not_isMeasurable_zero

/-- Sharpness witness: `ℵ₀` is not measurable. -/
theorem not_isMeasurableCardinal_aleph0 : ¬ IsMeasurableCardinal (ℵ₀ : Cardinal.{u}) :=
  Cardinal.not_isMeasurable_aleph0

/-- Sharpness witness: no successor cardinal is measurable. -/
theorem not_isMeasurableCardinal_succ (μ : Cardinal.{u}) :
    ¬ IsMeasurableCardinal (Order.succ μ) :=
  Cardinal.not_isMeasurable_succ μ

/-- Sharpness witness: `ℵ₁` is not measurable. -/
theorem not_isMeasurableCardinal_aleph_one : ¬ IsMeasurableCardinal (ℵ₁ : Cardinal.{u}) :=
  Cardinal.not_isMeasurable_aleph_one

/-- An ultrafilter `U` on `κ.ord.ToType` is a normal measure on `κ` if it is nonprincipal,
`κ`-complete, and closed under diagonal intersections. -/
def IsNormalMeasure (κ : Cardinal.{u}) (U : Ultrafilter κ.ord.ToType) : Prop :=
  (U : Filter κ.ord.ToType).IsNormal ∧
    (U : Filter κ.ord.ToType).IsKappaComplete κ ∧
      (U : Filter κ.ord.ToType).IsNonprincipal

/-- Characterization of normal measures via explicit diagonal intersections, `< κ`-intersections,
and nonprincipality. -/
theorem isNormalMeasure_iff {κ : Cardinal.{u}} {U : Ultrafilter κ.ord.ToType} :
    IsNormalMeasure κ U ↔
      (∀ f : κ.ord.ToType → Set κ.ord.ToType, (∀ b, f b ∈ U) →
        {a : κ.ord.ToType | ∀ b < a, a ∈ f b} ∈ U) ∧
      (U : Filter κ.ord.ToType).IsKappaComplete κ ∧
      (U : Filter κ.ord.ToType).IsNonprincipal := by
  constructor
  · rintro ⟨hnorm, hcomp, hnp⟩
    refine ⟨fun f hf ↦ ?_, hcomp, hnp⟩
    simpa [Set.diagInter_def] using hnorm.diagInter_mem hf
  · rintro ⟨hdiag, hcomp, hnp⟩
    refine ⟨?_, hcomp, hnp⟩
    rw [Filter.isNormal_iff]
    refine ⟨inferInstance, fun f hf ↦ ?_⟩
    simpa [Set.diagInter_def] using hdiag f hf

/-- Exact equivalence between diagonal-intersection normality (`IsNormalMeasure`) and Fodor's
regressive-constant property for a nonprincipal `κ`-complete ultrafilter `U` on `κ.ord.ToType`. -/
theorem isNormalMeasure_iff_fodor_regressive {κ : Cardinal.{u}} {U : Ultrafilter κ.ord.ToType} :
    IsNormalMeasure κ U ↔
      (∀ S ∈ U, ∀ g : κ.ord.ToType → κ.ord.ToType, (∀ x ∈ S, g x < x) →
        ∃ y : κ.ord.ToType, {x ∈ S | g x = y} ∈ U) ∧
      (U : Filter κ.ord.ToType).IsKappaComplete κ ∧
      (U : Filter κ.ord.ToType).IsNonprincipal := by
  constructor
  · rintro ⟨hnorm, hcomp, hnp⟩
    refine ⟨fun S hS g hg ↦ ?_, hcomp, hnp⟩
    exact Ultrafilter.exists_mem_of_isNormal hnorm hS hg
  · rintro ⟨hfod, hcomp, hnp⟩
    refine ⟨?_, hcomp, hnp⟩
    rw [Ultrafilter.isNormal_iff]
    intro S hS g hg
    exact hfod S hS g hg

/-- Diagonal-intersection closure of a normal measure. -/
theorem IsNormalMeasure.diagInter_mem {κ : Cardinal.{u}} {U : Ultrafilter κ.ord.ToType}
    (hU : IsNormalMeasure κ U) {f : κ.ord.ToType → Set κ.ord.ToType} (hf : ∀ b, f b ∈ U) :
    {a : κ.ord.ToType | ∀ b < a, a ∈ f b} ∈ U :=
  (isNormalMeasure_iff.mp hU).1 f hf

/-- Fodor's pressing-down property for a normal measure: every regressive function on a `U`-large
set is constant on a `U`-large subset. -/
theorem IsNormalMeasure.exists_const_of_regressive {κ : Cardinal.{u}}
    {U : Ultrafilter κ.ord.ToType} (hU : IsNormalMeasure κ U) {S : Set κ.ord.ToType} (hS : S ∈ U)
    {g : κ.ord.ToType → κ.ord.ToType} (hg : ∀ x ∈ S, g x < x) :
    ∃ y : κ.ord.ToType, {x ∈ S | g x = y} ∈ U :=
  (isNormalMeasure_iff_fodor_regressive.mp hU).1 S hS g hg

/-- `κ`-completeness of a normal measure. -/
theorem IsNormalMeasure.isKappaComplete {κ : Cardinal.{u}} {U : Ultrafilter κ.ord.ToType}
    (hU : IsNormalMeasure κ U) : (U : Filter κ.ord.ToType).IsKappaComplete κ :=
  hU.2.1

/-- Nonprincipality of a normal measure. -/
theorem IsNormalMeasure.isNonprincipal {κ : Cardinal.{u}} {U : Ultrafilter κ.ord.ToType}
    (hU : IsNormalMeasure κ U) : (U : Filter κ.ord.ToType).IsNonprincipal :=
  hU.2.2

/-- A normal measure is closed under `< κ`-indexed intersections. -/
theorem IsNormalMeasure.iInter_mem {κ : Cardinal.{u}} {U : Ultrafilter κ.ord.ToType}
    (hU : IsNormalMeasure κ U) {ι : Type u} (hι : #ι < κ) {f : ι → Set κ.ord.ToType}
    (hf : ∀ i, f i ∈ U) : (⋂ i, f i) ∈ U :=
  Filter.isKappaComplete_iff.mp hU.isKappaComplete hι f hf

/-- Partition property of a normal measure: if `< κ` sets cover `κ.ord.ToType`, one lies in `U`. -/
theorem IsNormalMeasure.exists_mem_of_iUnion_eq_univ {κ : Cardinal.{u}}
    {U : Ultrafilter κ.ord.ToType} (hU : IsNormalMeasure κ U) {ι : Type u} (hι : #ι < κ)
    {f : ι → Set κ.ord.ToType} (hcov : (⋃ i, f i) = Set.univ) : ∃ i, f i ∈ U :=
  Filter.IsKappaComplete.exists_mem_of_iUnion_eq_univ hU.isKappaComplete hι hcov

/-- Any cardinal carrying a normal measure is measurable. -/
theorem IsNormalMeasure.isMeasurableCardinal {κ : Cardinal.{u}} {U : Ultrafilter κ.ord.ToType}
    (hU : IsNormalMeasure κ U) : IsMeasurableCardinal κ :=
  PaperLib.Ultrafilter.isMeasurable_of_isNormal_of_isKappaComplete hU.1 hU.2.1 hU.2.2

/-- Any cardinal carrying a normal measure is uncountable. -/
theorem IsNormalMeasure.aleph0_lt {κ : Cardinal.{u}} {U : Ultrafilter κ.ord.ToType}
    (hU : IsNormalMeasure κ U) : ℵ₀ < κ :=
  hU.isMeasurableCardinal.aleph0_lt

/-- Any cardinal carrying a normal measure is strongly inaccessible. -/
theorem IsNormalMeasure.isStronglyInaccessibleCardinal {κ : Cardinal.{u}}
    {U : Ultrafilter κ.ord.ToType} (hU : IsNormalMeasure κ U) :
    IsStronglyInaccessibleCardinal κ :=
  measurableCardinal_isStronglyInaccessible hU.isMeasurableCardinal

/-- Every subset of `κ.ord.ToType` of cardinality `< κ` has complement in a normal measure `U`. -/
theorem IsNormalMeasure.compl_mem_of_card_lt {κ : Cardinal.{u}} {U : Ultrafilter κ.ord.ToType}
    (hU : IsNormalMeasure κ U) {S : Set κ.ord.ToType} (hS : #S < κ) : Sᶜ ∈ U :=
  Filter.IsKappaComplete.compl_mem_of_card_lt hU.isKappaComplete hU.isNonprincipal hS

private theorem IsNormalMeasure.isUniform_aux {κ : Cardinal.{u}} {U : Ultrafilter κ.ord.ToType}
    (hU : IsNormalMeasure κ U) : PaperLib.Filter.IsUniform (U : Filter κ.ord.ToType) := by
  have hcard : #(κ.ord.ToType) = κ := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  exact PaperLib.Filter.IsKappaComplete.isUniform
    (hcard.symm ▸ hU.isKappaComplete) hU.isNonprincipal

/-- Every tail `Set.Ioi a` belongs to a normal measure `U`. -/
theorem IsNormalMeasure.Ioi_mem {κ : Cardinal.{u}} {U : Ultrafilter κ.ord.ToType}
    (hU : IsNormalMeasure κ U) (a : κ.ord.ToType) : Set.Ioi a ∈ U :=
  PaperLib.Filter.IsUniform.Ioi_mem_ord_toType hU.aleph0_lt.le hU.isUniform_aux a

/-- Every club subset of `κ.ord.ToType` belongs to a normal measure `U`. -/
theorem IsNormalMeasure.isClub_mem {κ : Cardinal.{u}} {U : Ultrafilter κ.ord.ToType}
    (hU : IsNormalMeasure κ U) {C : Set κ.ord.ToType} (hC : IsClub C) : C ∈ U :=
  PaperLib.Ultrafilter.isClub_mem_of_isNormal_of_isUniform hU.1 hU.isUniform_aux hU.2.2 hC

/-- Every set in a normal measure `U` is stationary in `κ.ord.ToType`. -/
theorem IsNormalMeasure.isStationary_of_mem {κ : Cardinal.{u}} {U : Ultrafilter κ.ord.ToType}
    (hU : IsNormalMeasure κ U) {A : Set κ.ord.ToType} (hA : A ∈ U) : IsStationary A :=
  PaperLib.Ultrafilter.isStationary_of_mem_of_isNormal_of_isUniform hU.1 hU.isUniform_aux hU.2.2 hA

/-- Existence of a normal measure on every measurable cardinal (via the least incompressible
function `[id]_U`). -/
theorem exists_normalMeasure_of_isMeasurableCardinal {κ : Cardinal.{u}}
    (hκ : IsMeasurableCardinal κ) : ∃ U : Ultrafilter κ.ord.ToType, IsNormalMeasure κ U :=
  PaperLib.Cardinal.IsMeasurable.exists_isNormal_ultrafilter hκ

/-- A cardinal is measurable if and only if it carries a normal measure. -/
theorem isMeasurableCardinal_iff_exists_normalMeasure {κ : Cardinal.{u}} :
    IsMeasurableCardinal κ ↔ ∃ U : Ultrafilter κ.ord.ToType, IsNormalMeasure κ U :=
  ⟨exists_normalMeasure_of_isMeasurableCardinal, fun ⟨_, hU⟩ ↦ hU.isMeasurableCardinal⟩

/-- Sharpness counterexample: no principal ultrafilter `pure x` is a normal measure. -/
theorem not_isNormalMeasure_pure {κ : Cardinal.{u}} (x : κ.ord.ToType) :
    ¬ IsNormalMeasure κ (pure x) := fun hU ↦
  Filter.not_isNonprincipal_pure x hU.isNonprincipal

/-- Sharpness counterexample: no ultrafilter on `ℵ₀.ord.ToType` is a normal measure (in
particular, nonprincipal ultrafilters extending the cofinite filter on `ω` fail normality). -/
theorem not_isNormalMeasure_aleph0 (U : Ultrafilter (ℵ₀ : Cardinal.{u}).ord.ToType) :
    ¬ IsNormalMeasure (ℵ₀ : Cardinal.{u}) U := fun hU ↦
  not_isMeasurableCardinal_aleph0 hU.isMeasurableCardinal

/-- Sharpness counterexample: the cofinite filter on `ULift ℕ` is not `ℵ₁`-complete. -/
theorem not_isKappaComplete_cofinite_aleph_one :
    ¬ (Filter.cofinite : Filter (ULift.{u} ℕ)).IsKappaComplete (ℵ₁ : Cardinal.{u}) :=
  Filter.not_isKappaComplete_cofinite_aleph_one

/-! ### Inaccessible rank models (`V_ κ.ord`) -/

/-- For every strongly inaccessible cardinal `κ`, the cumulative von Neumann rank `V_ κ.ord` is a
transitive ZFC rank model containing `ZFSet.omega`, closed under unordered pairs, powersets, and
definable set-indexed unions `(ZFSet.image f I).sUnion`, and of cardinality `κ`. -/
theorem vonNeumann_ord_rankModel_of_isStronglyInaccessible {κ : Cardinal.{u}}
    (hκ : IsStronglyInaccessibleCardinal κ) :
    (V_ κ.ord).IsTransitive ∧
      ZFSet.omega.{u} ∈ V_ κ.ord ∧
      (∀ ⦃x y : ZFSet.{u}⦄, x ∈ V_ κ.ord → y ∈ V_ κ.ord → ({x, y} : ZFSet.{u}) ∈ V_ κ.ord) ∧
      (∀ ⦃x : ZFSet.{u}⦄, x ∈ V_ κ.ord → ZFSet.powerset x ∈ V_ κ.ord) ∧
      (∀ ⦃I : ZFSet.{u}⦄, I ∈ V_ κ.ord →
        ∀ (f : ZFSet.{u} → ZFSet.{u}) [ZFSet.Definable₁ f],
          (∀ i ∈ I, f i ∈ V_ κ.ord) → (ZFSet.image f I).sUnion ∈ V_ κ.ord) ∧
      (V_ κ.ord).card = κ := by
  have hκ' : κ.IsInaccessible := hκ
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ'.aleph0_lt.le
  refine ⟨ZFSet.isTransitive_vonNeumann κ.ord, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ZFSet.mem_vonNeumann]
    have hω : Ordinal.omega0 < κ.ord :=
      Cardinal.ord_aleph0 ▸ Cardinal.ord_strictMono hκ'.aleph0_lt
    simpa using hω
  · intro x y hx hy
    rw [ZFSet.mem_vonNeumann, ZFSet.rank_pair]
    exact max_lt (hlim.succ_lt (ZFSet.mem_vonNeumann.mp hx))
      (hlim.succ_lt (ZFSet.mem_vonNeumann.mp hy))
  · intro x hx
    rw [ZFSet.mem_vonNeumann, ZFSet.rank_powerset]
    exact hlim.succ_lt (ZFSet.mem_vonNeumann.mp hx)
  · intro I hI f _ hf
    have hI_card : I.card < κ := by
      calc
        I.card ≤ (V_ I.rank).card := ZFSet.card_mono (ZFSet.subset_vonNeumann_self I)
        _ = Cardinal.preBeth I.rank := ZFSet.card_vonNeumann I.rank
        _ < Cardinal.preBeth κ.ord := Cardinal.preBeth_strictMono (ZFSet.mem_vonNeumann.mp hI)
        _ = κ := hκ'.preBeth_ord
    have him_eq :
        ZFSet.image f I = ZFSet.range (fun i : Shrink.{u} I ↦ f ((equivShrink I).symm i).1) := by
      ext z
      simp only [ZFSet.mem_image, ZFSet.mem_range]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨equivShrink I ⟨a, ha⟩, by simp⟩
      · rintro ⟨i, rfl⟩
        exact ⟨((equivShrink I).symm i).1, ((equivShrink I).symm i).2, rfl⟩
    have hrank_im : (ZFSet.image f I).rank < κ.ord := by
      rw [him_eq, ZFSet.rank_range]
      refine Ordinal.iSup_lt_of_lt_cof ?_ fun i ↦
        hlim.succ_lt (ZFSet.mem_vonNeumann.mp (hf _ ((equivShrink I).symm i).2))
      simpa [ZFSet.card, hκ'.isRegular.cof_ord] using hI_card
    exact ZFSet.mem_vonNeumann.mpr ((ZFSet.rank_sUnion_le _).trans_lt hrank_im)
  · rw [ZFSet.card_vonNeumann, hκ'.preBeth_ord]

/-- For every measurable cardinal `κ`, the cumulative von Neumann rank `V_ κ.ord` is a transitive
ZFC rank model containing `ZFSet.omega`, closed under unordered pairs, powersets, and definable
set-indexed unions `(ZFSet.image f I).sUnion`, and of cardinality `κ`. -/
theorem measurableCardinal_vonNeumann_ord_rankModel {κ : Cardinal.{u}}
    (hκ : IsMeasurableCardinal κ) :
    (V_ κ.ord).IsTransitive ∧
      ZFSet.omega.{u} ∈ V_ κ.ord ∧
      (∀ ⦃x y : ZFSet.{u}⦄, x ∈ V_ κ.ord → y ∈ V_ κ.ord → ({x, y} : ZFSet.{u}) ∈ V_ κ.ord) ∧
      (∀ ⦃x : ZFSet.{u}⦄, x ∈ V_ κ.ord → ZFSet.powerset x ∈ V_ κ.ord) ∧
      (∀ ⦃I : ZFSet.{u}⦄, I ∈ V_ κ.ord →
        ∀ (f : ZFSet.{u} → ZFSet.{u}) [ZFSet.Definable₁ f],
          (∀ i ∈ I, f i ∈ V_ κ.ord) → (ZFSet.image f I).sUnion ∈ V_ κ.ord) ∧
      (V_ κ.ord).card = κ :=
  vonNeumann_ord_rankModel_of_isStronglyInaccessible (measurableCardinal_isStronglyInaccessible hκ)

/-! ### Iterated Mahlo hierarchy and stationary reflection -/

/-- A cardinal `κ` is Mahlo if it is strongly inaccessible and the regular cardinals below `κ`
form a stationary subset of `κ.ord.ToType`. -/
def IsMahloCardinal (κ : Cardinal.{u}) : Prop :=
  PaperLib.Cardinal.IsMahlo κ

/-- Definitional equation for `IsMahloCardinal`. -/
theorem isMahloCardinal_def (κ : Cardinal.{u}) :
    IsMahloCardinal κ = PaperLib.Cardinal.IsMahlo κ := by
  rw [IsMahloCardinal]

/-- Characterization of Mahlo cardinals. -/
@[simp]
theorem isMahloCardinal_iff {κ : Cardinal.{u}} :
    IsMahloCardinal κ ↔
      κ.IsStrongLimit ∧ ℵ₀ < κ ∧ κ.IsRegular ∧
        IsStationary {x : κ.ord.ToType |
          PaperLib.Ordinal.IsRegularInitial ((Ordinal.ToType.mk (o := κ.ord)).symm x).1} := by
  rw [IsMahloCardinal, PaperLib.Cardinal.isMahlo_iff, PaperLib.Cardinal.isWeaklyMahlo_iff]

/-- Every Mahlo cardinal is strongly inaccessible. -/
theorem IsMahloCardinal.isStronglyInaccessibleCardinal {κ : Cardinal.{u}}
    (hκ : IsMahloCardinal κ) : IsStronglyInaccessibleCardinal κ :=
  PaperLib.Cardinal.IsMahlo.isInaccessible hκ

/-- Sharpness witnesses: `0`, `ℵ₀`, and `ℵ₁` are not Mahlo cardinals. -/
theorem not_isMahloCardinal_zero : ¬ IsMahloCardinal (0 : Cardinal.{u}) :=
  PaperLib.Cardinal.not_isMahlo_zero

/-- Sharpness witness: `ℵ₀` is not a Mahlo cardinal. -/
theorem not_isMahloCardinal_aleph0 : ¬ IsMahloCardinal (ℵ₀ : Cardinal.{u}) :=
  PaperLib.Cardinal.not_isMahlo_aleph0

/-- Sharpness witness: `ℵ₁` is not a Mahlo cardinal. -/
theorem not_isMahloCardinal_aleph_one : ¬ IsMahloCardinal (ℵ₁ : Cardinal.{u}) :=
  PaperLib.Cardinal.not_isMahlo_aleph_one

/-- Transfinite iterated Mahlo hierarchy:
- `IsAlphaMahloCardinal 0 κ` is strong inaccessibility;
- `IsAlphaMahloCardinal (α + 1) κ` requires `κ` to be strongly inaccessible and the `α`-Mahlo
  cardinals below `κ` to be stationary in `κ.ord.ToType`;
- for limit ordinals `α`, `IsAlphaMahloCardinal α κ` requires `κ` to be strongly inaccessible and
  `β`-Mahlo for every `β < α`. -/
def IsAlphaMahloCardinal (α : Ordinal.{u}) (κ : Cardinal.{u}) : Prop :=
  Ordinal.limitRecOn (motive := fun _ : Ordinal.{u} ↦ Cardinal.{u} → Prop) α
    IsStronglyInaccessibleCardinal
    (fun _ prev κ ↦
      IsStronglyInaccessibleCardinal κ ∧
        IsStationary {x : κ.ord.ToType |
          let ξ := ((Ordinal.ToType.mk (o := κ.ord)).symm x).1
          ξ = ξ.card.ord ∧ prev ξ.card})
    (fun _ _ ih κ ↦
      IsStronglyInaccessibleCardinal κ ∧ ∀ β (hβ : β < _), ih β hβ κ)
    κ

/-- The stage-`α` Mahlo set inside `κ.ord.ToType`, consisting of initial ordinals `ξ < κ.ord`
whose cardinality is `α`-Mahlo. -/
def mahloStage (κ : Cardinal.{u}) (α : Ordinal.{u}) : Set κ.ord.ToType :=
  {x : κ.ord.ToType |
    let ξ := ((Ordinal.ToType.mk (o := κ.ord)).symm x).1
    ξ = ξ.card.ord ∧ IsAlphaMahloCardinal α ξ.card}

/-- Definitional characterization of membership in `mahloStage κ α`. -/
@[simp]
theorem mem_mahloStage_iff {κ : Cardinal.{u}} {α : Ordinal.{u}} {x : κ.ord.ToType} :
    x ∈ mahloStage κ α ↔
      let ξ := ((Ordinal.ToType.mk (o := κ.ord)).symm x).1
      ξ = ξ.card.ord ∧ IsAlphaMahloCardinal α ξ.card :=
  Iff.rfl

/-- Stage `0` of the iterated Mahlo hierarchy coincides with strong inaccessibility. -/
@[simp]
theorem isAlphaMahloCardinal_zero_iff {κ : Cardinal.{u}} :
    IsAlphaMahloCardinal 0 κ ↔ IsStronglyInaccessibleCardinal κ := by
  change Ordinal.limitRecOn (motive := fun _ : Ordinal.{u} ↦ Cardinal.{u} → Prop) 0 _ _ _ κ ↔ _
  rw [Ordinal.limitRecOn_zero]

/-- Successor step (`α + 1`) of the iterated Mahlo hierarchy. -/
@[simp]
theorem isAlphaMahloCardinal_add_one_iff {α : Ordinal.{u}} {κ : Cardinal.{u}} :
    IsAlphaMahloCardinal (α + 1) κ ↔
      IsStronglyInaccessibleCardinal κ ∧ IsStationary (mahloStage κ α) := by
  change Ordinal.limitRecOn (motive := fun _ : Ordinal.{u} ↦ Cardinal.{u} → Prop)
    (α + 1) _ _ _ κ ↔ _
  rw [Ordinal.limitRecOn_add_one]
  rfl

/-- `Order.succ` step of the iterated Mahlo hierarchy. -/
theorem isAlphaMahloCardinal_succ_iff {α : Ordinal.{u}} {κ : Cardinal.{u}} :
    IsAlphaMahloCardinal (Order.succ α) κ ↔
      IsStronglyInaccessibleCardinal κ ∧ IsStationary (mahloStage κ α) := by
  rw [Order.succ_eq_add_one, isAlphaMahloCardinal_add_one_iff]

/-- Limit step of the iterated Mahlo hierarchy. -/
theorem isAlphaMahloCardinal_limit_iff {α : Ordinal.{u}} (hα : Order.IsSuccLimit α)
    {κ : Cardinal.{u}} :
    IsAlphaMahloCardinal α κ ↔
      IsStronglyInaccessibleCardinal κ ∧ ∀ β < α, IsAlphaMahloCardinal β κ := by
  change Ordinal.limitRecOn (motive := fun _ : Ordinal.{u} ↦ Cardinal.{u} → Prop) α _ _ _ κ ↔ _
  rw [Ordinal.limitRecOn_limit _ _ _ _ hα]
  rfl

/-- Every `α`-Mahlo cardinal is strongly inaccessible. -/
theorem IsAlphaMahloCardinal.isStronglyInaccessibleCardinal {α : Ordinal.{u}} {κ : Cardinal.{u}}
    (h : IsAlphaMahloCardinal α κ) : IsStronglyInaccessibleCardinal κ := by
  induction α using Ordinal.limitRecOn with
  | zero => exact isAlphaMahloCardinal_zero_iff.mp h
  | add_one α _ => exact (isAlphaMahloCardinal_add_one_iff.mp h).1
  | limit α hα _ => exact (isAlphaMahloCardinal_limit_iff hα).mp h |>.1

/-- Monotonicity of the iterated Mahlo hierarchy in the ordinal index: if `β ≤ α`, then every
`α`-Mahlo cardinal is `β`-Mahlo. -/
theorem IsAlphaMahloCardinal.mono_ord {α β : Ordinal.{u}} {κ : Cardinal.{u}}
    (hβα : β ≤ α) (h : IsAlphaMahloCardinal α κ) : IsAlphaMahloCardinal β κ := by
  revert β κ
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro β κ hβα h
    have h0 : β = 0 := le_antisymm hβα zero_le
    simpa [h0] using h
  | add_one α ih =>
    intro β κ hβα h
    rcases eq_or_lt_of_le hβα with rfl | hlt
    · exact h
    · have hle : β ≤ α := Order.le_of_lt_succ (Order.succ_eq_add_one α ▸ hlt)
      have hα : IsAlphaMahloCardinal α κ := by
        have hstep : ∀ (γ : Ordinal.{u}) (μ : Cardinal.{u}),
            IsAlphaMahloCardinal (γ + 1) μ → IsAlphaMahloCardinal γ μ := by
          intro γ
          induction γ using Ordinal.limitRecOn with
          | zero =>
            intro μ hμ
            exact isAlphaMahloCardinal_zero_iff.mpr (isAlphaMahloCardinal_add_one_iff.mp hμ).1
          | add_one γ ihγ =>
            intro μ hμ
            obtain ⟨hinacc, hstat⟩ := isAlphaMahloCardinal_add_one_iff.mp hμ
            refine isAlphaMahloCardinal_add_one_iff.mpr ⟨hinacc, hstat.mono fun x hx ↦ ?_⟩
            exact ⟨hx.1, ihγ _ hx.2⟩
          | limit γ hγ ihγ =>
            intro μ hμ
            obtain ⟨hinacc, hstat⟩ := isAlphaMahloCardinal_add_one_iff.mp hμ
            refine (isAlphaMahloCardinal_limit_iff hγ).mpr ⟨hinacc, fun δ hδ ↦ ?_⟩
            have hsucc : IsAlphaMahloCardinal (δ + 1) μ := by
              refine isAlphaMahloCardinal_add_one_iff.mpr ⟨hinacc, hstat.mono fun x hx ↦ ?_⟩
              exact ⟨hx.1, ((isAlphaMahloCardinal_limit_iff hγ).mp hx.2).2 δ hδ⟩
            exact ihγ δ hδ μ hsucc
        exact hstep α κ h
      exact ih hle hα
  | limit α hα _ =>
    intro β κ hβα h
    rcases eq_or_lt_of_le hβα with rfl | hlt
    · exact h
    · exact ((isAlphaMahloCardinal_limit_iff hα).mp h).2 β hlt

/-- Antitonicity of `mahloStage κ α` in the ordinal index `α`. -/
theorem mahloStage_anti {κ : Cardinal.{u}} {α β : Ordinal.{u}} (hβα : β ≤ α) :
    mahloStage κ α ⊆ mahloStage κ β := fun _ hx ↦
  ⟨hx.1, hx.2.mono_ord hβα⟩

/-- Stage `1` of the iterated Mahlo hierarchy coincides with `IsMahloCardinal`. -/
theorem isMahloCardinal_iff_isAlphaMahloCardinal_one {κ : Cardinal.{u}} :
    IsMahloCardinal κ ↔ IsAlphaMahloCardinal 1 κ := by
  have h1 : (1 : Ordinal.{u}) = 0 + 1 := by simp
  rw [h1, isAlphaMahloCardinal_add_one_iff]
  constructor
  · intro hM
    refine ⟨hM.isStronglyInaccessibleCardinal, ?_⟩
    refine (PaperLib.Cardinal.IsMahlo.isStationary_isInaccessible hM).mono fun x hx ↦ ?_
    exact ⟨hx.1, isAlphaMahloCardinal_zero_iff.mpr hx.2⟩
  · rintro ⟨hinacc, hstat⟩
    rw [isMahloCardinal_iff]
    refine ⟨hinacc.isStrongLimit, hinacc.aleph0_lt, hinacc.isRegular, ?_⟩
    refine hstat.mono fun x hx ↦ ?_
    change PaperLib.Ordinal.IsRegularInitial ((Ordinal.ToType.mk (o := κ.ord)).symm x).1
    rw [PaperLib.Ordinal.isRegularInitial_iff]
    exact ⟨hx.1, (isAlphaMahloCardinal_zero_iff.mp hx.2).isRegular⟩

/-- A cardinal `κ` is `κ`-Mahlo if it is `α`-Mahlo for every ordinal `α < κ.ord` (equivalently,
`IsAlphaMahloCardinal κ.ord κ`). -/
def IsKappaMahloCardinal (κ : Cardinal.{u}) : Prop :=
  IsAlphaMahloCardinal κ.ord κ

/-- Characterization of `κ`-Mahlo cardinals via all stages `< κ.ord`. -/
theorem isKappaMahloCardinal_iff {κ : Cardinal.{u}} :
    IsKappaMahloCardinal κ ↔
      IsStronglyInaccessibleCardinal κ ∧ ∀ α < κ.ord, IsAlphaMahloCardinal α κ := by
  constructor
  · intro h
    have hinacc := h.isStronglyInaccessibleCardinal
    have hlim : Order.IsSuccLimit κ.ord :=
      Cardinal.isSuccLimit_ord hinacc.aleph0_lt.le
    exact (isAlphaMahloCardinal_limit_iff hlim).mp h
  · rintro ⟨hinacc, hall⟩
    have hlim : Order.IsSuccLimit κ.ord :=
      Cardinal.isSuccLimit_ord hinacc.aleph0_lt.le
    exact (isAlphaMahloCardinal_limit_iff hlim).mpr ⟨hinacc, hall⟩

/-- Every `κ`-Mahlo cardinal is Mahlo. -/
theorem IsKappaMahloCardinal.isMahloCardinal {κ : Cardinal.{u}} (hκ : IsKappaMahloCardinal κ) :
    IsMahloCardinal κ := by
  rw [isMahloCardinal_iff_isAlphaMahloCardinal_one]
  have h1 : (1 : Ordinal.{u}) < κ.ord := by
    have hω : ℵ₀ < κ := hκ.isStronglyInaccessibleCardinal.aleph0_lt
    have h1ω : (1 : Ordinal.{u}) < Ordinal.omega0 := by
      simp
    exact h1ω.trans (by simpa [Cardinal.ord_aleph0] using Cardinal.ord_lt_ord.mpr hω)
  exact hκ.mono_ord h1.le

/-- Every `κ`-Mahlo cardinal is strongly inaccessible. -/
theorem IsKappaMahloCardinal.isStronglyInaccessibleCardinal {κ : Cardinal.{u}}
    (hκ : IsKappaMahloCardinal κ) : IsStronglyInaccessibleCardinal κ :=
  IsAlphaMahloCardinal.isStronglyInaccessibleCardinal hκ

private noncomputable def ordVal {κ : Cardinal.{u}} (x : κ.ord.ToType) : Ordinal.{u} :=
  ((Ordinal.ToType.mk (o := κ.ord)).symm x).1

private theorem ordVal_lt {κ : Cardinal.{u}} (x : κ.ord.ToType) : ordVal x < κ.ord :=
  ((Ordinal.ToType.mk (o := κ.ord)).symm x).2

private theorem ordVal_lt_iff {κ : Cardinal.{u}} {x y : κ.ord.ToType} :
    ordVal x < ordVal y ↔ x < y := by
  change ((Ordinal.ToType.mk (o := κ.ord)).symm x).1 <
    ((Ordinal.ToType.mk (o := κ.ord)).symm y).1 ↔ x < y
  exact (Ordinal.ToType.mk (o := κ.ord)).symm.lt_iff_lt

private theorem ordVal_le_iff {κ : Cardinal.{u}} {x y : κ.ord.ToType} :
    ordVal x ≤ ordVal y ↔ x ≤ y := by
  change ((Ordinal.ToType.mk (o := κ.ord)).symm x).1 ≤
    ((Ordinal.ToType.mk (o := κ.ord)).symm y).1 ↔ x ≤ y
  exact (Ordinal.ToType.mk (o := κ.ord)).symm.le_iff_le

private theorem ordVal_inj {κ : Cardinal.{u}} {x y : κ.ord.ToType} (h : ordVal x = ordVal y) :
    x = y := by
  have hsub : (Ordinal.ToType.mk (o := κ.ord)).symm x =
      (Ordinal.ToType.mk (o := κ.ord)).symm y := Subtype.ext h
  exact (Ordinal.ToType.mk (o := κ.ord)).symm.injective hsub

private noncomputable def toKappaEmb {κ : Cardinal.{u}} (x : κ.ord.ToType) :
    (ordVal x).ToType ↪o κ.ord.ToType :=
  OrderEmbedding.ofStrictMono
    (fun y ↦ Ordinal.ToType.mk (o := κ.ord)
      ⟨((Ordinal.ToType.mk (o := ordVal x)).symm y).1,
        (Set.mem_Iio.mp ((Ordinal.ToType.mk (o := ordVal x)).symm y).2).trans (ordVal_lt x)⟩)
    (fun a b hab ↦ by
      have h1 : ((Ordinal.ToType.mk (o := ordVal x)).symm a).1 <
          ((Ordinal.ToType.mk (o := ordVal x)).symm b).1 :=
        (Ordinal.ToType.mk (o := ordVal x)).symm.lt_iff_lt.mpr hab
      exact (Ordinal.ToType.mk (o := κ.ord)).lt_iff_lt.mpr h1)

private theorem ordVal_toKappaEmb {κ : Cardinal.{u}} (x : κ.ord.ToType)
    (y : (ordVal x).ToType) :
    ordVal (toKappaEmb x y) = ((Ordinal.ToType.mk (o := ordVal x)).symm y).1 := by
  change ((Ordinal.ToType.mk (o := κ.ord)).symm
    (Ordinal.ToType.mk (o := κ.ord)
      ⟨((Ordinal.ToType.mk (o := ordVal x)).symm y).1, _⟩)).1 = _
  simp

private theorem toKappaEmb_lt {κ : Cardinal.{u}} (x : κ.ord.ToType)
    (y : (ordVal x).ToType) : toKappaEmb x y < x := by
  rw [← ordVal_lt_iff, ordVal_toKappaEmb]
  exact ((Ordinal.ToType.mk (o := ordVal x)).symm y).2

private theorem exists_toKappaEmb_eq_of_lt {κ : Cardinal.{u}} {x z : κ.ord.ToType}
    (hz : z < x) : ∃ y : (ordVal x).ToType, toKappaEmb x y = z := by
  have hlt : ordVal z < ordVal x := ordVal_lt_iff.mpr hz
  refine ⟨Ordinal.ToType.mk (o := ordVal x) ⟨ordVal z, hlt⟩, ?_⟩
  apply ordVal_inj
  simp [ordVal_toKappaEmb]

private theorem mk_Iio_lt_of_ord_toType {κ : Cardinal.{u}} (x : κ.ord.ToType) :
    #(Set.Iio x) < κ := by
  have heq : #(Set.Iio x) = (ordVal x).card := by
    have e : Set.Iio x ≃ (ordVal x).ToType :=
      { toFun := fun z ↦ Ordinal.ToType.mk (o := ordVal x) ⟨ordVal z.1, ordVal_lt_iff.mpr z.2⟩
        invFun := fun y ↦ ⟨toKappaEmb x y, toKappaEmb_lt x y⟩
        left_inv := fun z ↦ by
          apply Subtype.ext
          apply ordVal_inj
          simp [ordVal_toKappaEmb]
        right_inv := fun y ↦ by
          apply (Ordinal.ToType.mk (o := ordVal x)).symm.injective
          apply Subtype.ext
          simp [ordVal_toKappaEmb] }
    rw [Cardinal.mk_congr e, Cardinal.mk_toType]
  rw [heq]
  exact Cardinal.lt_ord.mp (ordVal_lt x)

/-- Stationary reflection for a normal measure: for every `A ∈ U`, the set of strongly
inaccessible `λ < κ` such that `A ∩ λ` is stationary in `λ.ToType` belongs to `U`. -/
theorem normalMeasure_reflects_stationary {κ : Cardinal.{u}} {U : Ultrafilter κ.ord.ToType}
    (hU : IsNormalMeasure κ U) {A : Set κ.ord.ToType} (hA : A ∈ U) :
    {x : κ.ord.ToType |
      let ξ := ((Ordinal.ToType.mk (o := κ.ord)).symm x).1
      ξ = ξ.card.ord ∧ IsStronglyInaccessibleCardinal ξ.card ∧
        IsStationary {y : ξ.ToType |
          Ordinal.ToType.mk (o := κ.ord)
            ⟨((Ordinal.ToType.mk (o := ξ)).symm y).1,
              (Set.mem_Iio.mp ((Ordinal.ToType.mk (o := ξ)).symm y).2).trans
                (Set.mem_Iio.mp ((Ordinal.ToType.mk (o := κ.ord)).symm x).2)⟩ ∈ A}} ∈ U := by
  classical
  have hinaccMem :
      {x : κ.ord.ToType |
        let ξ := ordVal x
        ξ = ξ.card.ord ∧ IsStronglyInaccessibleCardinal ξ.card} ∈ U := by
    have hM := Ultrafilter.isMahlo_mem_of_isNormal U hU.1 hU.2.1 hU.2.2
    exact U.sets_of_superset hM fun x hx ↦ ⟨hx.1, PaperLib.Cardinal.IsMahlo.isInaccessible hx.2⟩
  let S : Set κ.ord.ToType :=
    {x : κ.ord.ToType |
      ordVal x = (ordVal x).card.ord ∧ IsStronglyInaccessibleCardinal (ordVal x).card ∧
        IsStationary (toKappaEmb x ⁻¹' A)}
  change S ∈ U
  by_contra hSnot
  have hScompl : Sᶜ ∈ U := (Ultrafilter.compl_mem_iff_notMem.mpr hSnot)
  let R : Set κ.ord.ToType :=
    {x : κ.ord.ToType |
      ordVal x = (ordVal x).card.ord ∧ IsStronglyInaccessibleCardinal (ordVal x).card ∧
        ¬ IsStationary (toKappaEmb x ⁻¹' A)}
  have hR : R ∈ U := by
    have hsub : {x : κ.ord.ToType |
        ordVal x = (ordVal x).card.ord ∧ IsStronglyInaccessibleCardinal (ordVal x).card} ∩
        Sᶜ ⊆ R := by
      intro x ⟨⟨heq, hin⟩, hnot⟩
      exact ⟨heq, hin, fun hst ↦ hnot ⟨heq, hin, hst⟩⟩
    exact U.sets_of_superset (U.inter_mem hinaccMem hScompl) hsub
  have hexClub : ∀ x : R,
      ∃ D : Set (ordVal x.1).ToType, IsClub D ∧ Disjoint (toKappaEmb x.1 ⁻¹' A) D := by
    intro x
    exact not_isStationary_iff.mp x.2.2.2
  choose clubOf hclubOf hdisjOf using hexClub
  let C_of : κ.ord.ToType → Set κ.ord.ToType := fun x ↦
    if hx : x ∈ R then toKappaEmb x '' clubOf ⟨x, hx⟩ else ∅
  let C : Set κ.ord.ToType :=
    {γ : κ.ord.ToType | {x : κ.ord.ToType | γ < x ∧ γ ∈ C_of x} ∈ U}
  have hdisj : Disjoint C A := by
    rw [Set.disjoint_left]
    intro γ hγC hγA
    have hmem : R ∩ {x : κ.ord.ToType | γ < x ∧ γ ∈ C_of x} ∈ U := U.inter_mem hR hγC
    obtain ⟨x, hxR, _, hγCx⟩ := U.nonempty_of_mem hmem
    have hγIm : γ ∈ toKappaEmb x '' clubOf ⟨x, hxR⟩ := by
      simpa [C_of, hxR] using hγCx
    obtain ⟨y, hyClub, hyEq⟩ := hγIm
    have hyPre : y ∈ toKappaEmb x ⁻¹' A := by
      change toKappaEmb x y ∈ A
      rwa [hyEq]
    exact Set.disjoint_left.mp (hdisjOf ⟨x, hxR⟩) hyPre hyClub
  have hCof : IsCofinal C := by
    intro α
    have hRα : R ∩ Set.Ioi α ∈ U := U.inter_mem hR (hU.Ioi_mem α)
    have hpick : ∀ x : κ.ord.ToType, x ∈ R ∩ Set.Ioi α →
        ∃ γ : κ.ord.ToType, α ≤ γ ∧ γ < x ∧ γ ∈ C_of x := by
      intro x ⟨hxR, hxα⟩
      obtain ⟨yα, hyα⟩ := exists_toKappaEmb_eq_of_lt hxα
      obtain ⟨y, hyClub, hyge⟩ := (hclubOf ⟨x, hxR⟩).isCofinal yα
      refine ⟨toKappaEmb x y, ?_, toKappaEmb_lt x y, ?_⟩
      · rw [← hyα]
        exact (toKappaEmb x).monotone hyge
      · simpa [C_of, hxR] using Set.mem_image_of_mem (toKappaEmb x) hyClub
    let g : κ.ord.ToType → κ.ord.ToType := fun x ↦
      if hx : x ∈ R ∩ Set.Ioi α then (hpick x hx).choose else x
    have hg_eq : ∀ x (hx : x ∈ R ∩ Set.Ioi α), g x = (hpick x hx).choose := fun x hx ↦ by
      dsimp only [g]
      split_ifs
      rfl
    have hgreg : ∀ x ∈ R ∩ Set.Ioi α, g x < x := by
      intro x hx
      rw [hg_eq x hx]
      exact (hpick x hx).choose_spec.2.1
    obtain ⟨γ, hγU⟩ := hU.exists_const_of_regressive hRα hgreg
    obtain ⟨x₀, hx₀Rα, hx₀eq⟩ := U.nonempty_of_mem hγU
    have hαγ : α ≤ γ := by
      rw [← hx₀eq, hg_eq x₀ hx₀Rα]
      exact (hpick x₀ hx₀Rα).choose_spec.1
    have hγC : γ ∈ C := by
      refine U.sets_of_superset hγU ?_
      intro x ⟨hxRα, hgx⟩
      have hspec := (hpick x hxRα).choose_spec
      have hgx' : (hpick x hxRα).choose = γ := by rwa [← hg_eq x hxRα]
      rw [hgx'] at hspec
      exact ⟨hspec.2.1, hspec.2.2⟩
    exact ⟨γ, hγC, hαγ⟩
  have hClosed : DirSupClosed C := by
    intro t htC htne _ x hx
    by_cases hxt : x ∈ t
    · exact htC hxt
    · have htsub : t ⊆ Set.Iio x := fun γ hγt ↦
        lt_of_le_of_ne (hx.1 hγt) (fun h ↦ hxt (h ▸ hγt))
      have htcard : #t < κ :=
        (Cardinal.mk_le_mk_of_subset htsub).trans_lt (mk_Iio_lt_of_ord_toType x)
      have hinter : (⋂ γ : t, {z : κ.ord.ToType | γ.1 < z ∧ γ.1 ∈ C_of z}) ∈ U :=
        hU.iInter_mem htcard (fun γ ↦ htC γ.2)
      have hE : (R ∩ Set.Ioi x) ∩ (⋂ γ : t, {z : κ.ord.ToType | γ.1 < z ∧ γ.1 ∈ C_of z}) ∈ U :=
        U.inter_mem (U.inter_mem hR (hU.Ioi_mem x)) hinter
      refine U.sets_of_superset hE ?_
      intro z ⟨⟨hzR, hxz⟩, hzt⟩
      refine ⟨hxz, ?_⟩
      obtain ⟨yx, hyx⟩ := exists_toKappaEmb_eq_of_lt hxz
      let t' : Set (ordVal z).ToType := toKappaEmb z ⁻¹' t
      have ht'sub : t' ⊆ clubOf ⟨z, hzR⟩ := by
        intro y hy
        have hmem : z ∈ {w : κ.ord.ToType | toKappaEmb z y < w ∧ toKappaEmb z y ∈ C_of w} :=
          Set.mem_iInter.mp hzt ⟨toKappaEmb z y, hy⟩
        have him : toKappaEmb z y ∈ toKappaEmb z '' clubOf ⟨z, hzR⟩ := by
          simpa [C_of, hzR] using hmem.2
        obtain ⟨y', hy'Club, hy'eq⟩ := him
        rwa [← (toKappaEmb z).injective hy'eq]
      have ht'ne : t'.Nonempty := by
        obtain ⟨γ₀, hγ₀t⟩ := htne
        have hγ₀z : γ₀ < z := (htsub hγ₀t).trans hxz
        obtain ⟨y₀, hy₀⟩ := exists_toKappaEmb_eq_of_lt hγ₀z
        exact ⟨y₀, by change toKappaEmb z y₀ ∈ t; rwa [hy₀]⟩
      have hyxLUB : IsLUB t' yx := by
        constructor
        · intro y hy
          rw [← (toKappaEmb z).le_iff_le, hyx]
          exact hx.1 hy
        · intro u hu
          rw [← (toKappaEmb z).le_iff_le, hyx]
          apply hx.2
          intro γ hγt
          have hγz : γ < z := (htsub hγt).trans hxz
          obtain ⟨y, hy⟩ := exists_toKappaEmb_eq_of_lt hγz
          rw [← hy]
          exact (toKappaEmb z).monotone (hu (by change toKappaEmb z y ∈ t; rwa [hy]))
      have hyxClub : yx ∈ clubOf ⟨z, hzR⟩ :=
        (hclubOf ⟨z, hzR⟩).isLUB_mem ht'sub ht'ne hyxLUB
      have hxim : x ∈ toKappaEmb z '' clubOf ⟨z, hzR⟩ := ⟨yx, hyxClub, hyx⟩
      simpa [C_of, hzR] using hxim
  have hClub : IsClub C := ⟨hClosed, hCof⟩
  have hCU : C ∈ U := hU.isClub_mem hClub
  obtain ⟨γ, hγC, hγA⟩ := U.nonempty_of_mem (U.inter_mem hCU hA)
  exact Set.disjoint_left.mp hdisj hγC hγA

/-- Measure-one reflection of strong inaccessibility for every normal measure. -/
theorem normalMeasure_stronglyInaccessible_mem {κ : Cardinal.{u}}
    {U : Ultrafilter κ.ord.ToType} (hU : IsNormalMeasure κ U) :
    mahloStage κ 0 ∈ U := by
  have hM := Ultrafilter.isMahlo_mem_of_isNormal U hU.1 hU.2.1 hU.2.2
  refine U.sets_of_superset hM fun x hx ↦ ?_
  exact ⟨hx.1, isAlphaMahloCardinal_zero_iff.mpr (PaperLib.Cardinal.IsMahlo.isInaccessible hx.2)⟩

/-- Measure-one reflection of Mahlo cardinals for every normal measure. -/
theorem normalMeasure_mahlo_mem {κ : Cardinal.{u}} {U : Ultrafilter κ.ord.ToType}
    (hU : IsNormalMeasure κ U) :
    {x : κ.ord.ToType |
      let ξ := ((Ordinal.ToType.mk (o := κ.ord)).symm x).1
      ξ = ξ.card.ord ∧ IsMahloCardinal ξ.card} ∈ U :=
  Ultrafilter.isMahlo_mem_of_isNormal U hU.1 hU.2.1 hU.2.2

private theorem isStationary_ord_cast {ξ η : Ordinal.{u}} (h : ξ = η)
    {S : Set ξ.ToType} {T : Set η.ToType}
    (hST : ∀ (y : ξ.ToType) (z : η.ToType),
      ((Ordinal.ToType.mk (o := ξ)).symm y).1 = ((Ordinal.ToType.mk (o := η)).symm z).1 →
      (y ∈ S ↔ z ∈ T))
    (hS : IsStationary S) : IsStationary T := by
  subst h
  convert hS using 1
  ext y
  exact (hST y y rfl).symm

/-- Measure-one concentration on every iterated Mahlo stage `mahloStage κ α` for `α < κ.ord`. -/
theorem normalMeasure_mahloStage_mem {κ : Cardinal.{u}} {U : Ultrafilter κ.ord.ToType}
    (hU : IsNormalMeasure κ U) : ∀ α < κ.ord, mahloStage κ α ∈ U := by
  intro α
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro _
    exact normalMeasure_stronglyInaccessible_mem hU
  | add_one α ih =>
    intro hαsucc
    have hα : α < κ.ord := (Order.lt_succ α).trans (Order.succ_eq_add_one α ▸ hαsucc)
    have hstage : mahloStage κ α ∈ U := ih hα
    have hrefl := normalMeasure_reflects_stationary hU hstage
    refine U.sets_of_superset hrefl ?_
    intro x ⟨hord, hinacc, hstat⟩
    refine ⟨hord, isAlphaMahloCardinal_add_one_iff.mpr ⟨hinacc, ?_⟩⟩
    refine isStationary_ord_cast hord (fun y z hyz ↦ ?_) hstat
    simp only [Set.mem_ofPred_eq, mem_mahloStage_iff]
    have hk_val :
        ((Ordinal.ToType.mk (o := κ.ord)).symm
          (Ordinal.ToType.mk (o := κ.ord)
            ⟨((Ordinal.ToType.mk (o := ((Ordinal.ToType.mk (o := κ.ord)).symm x).1)).symm y).1,
              (Set.mem_Iio.mp
                ((Ordinal.ToType.mk
                  (o := ((Ordinal.ToType.mk (o := κ.ord)).symm x).1)).symm y).2).trans
                (Set.mem_Iio.mp ((Ordinal.ToType.mk (o := κ.ord)).symm x).2)⟩)).1 =
          ((Ordinal.ToType.mk (o := ((Ordinal.ToType.mk (o := κ.ord)).symm x).1)).symm y).1 := by
      simp
    rw [hk_val, hyz]
  | limit α hα ih =>
    intro hαlt
    have hbase : mahloStage κ 0 ∈ U := normalMeasure_stronglyInaccessible_mem hU
    have hcard : #(α.ToType) < κ := by
      rw [Cardinal.mk_toType]
      exact Cardinal.lt_ord.mp hαlt
    have hinter : (⋂ y : α.ToType, mahloStage κ ((Ordinal.ToType.mk (o := α)).symm y).1) ∈ U :=
      hU.iInter_mem hcard fun y ↦
        ih ((Ordinal.ToType.mk (o := α)).symm y).1
          ((Ordinal.ToType.mk (o := α)).symm y).2
          ((Set.mem_Iio.mp ((Ordinal.ToType.mk (o := α)).symm y).2).trans hαlt)
    refine U.sets_of_superset (U.inter_mem hbase hinter) ?_
    intro x ⟨hx0, hxall⟩
    refine ⟨hx0.1, (isAlphaMahloCardinal_limit_iff hα).mpr
      ⟨isAlphaMahloCardinal_zero_iff.mp hx0.2, fun β hβ ↦ ?_⟩⟩
    have hy := Set.mem_iInter.mp hxall (Ordinal.ToType.mk (o := α) ⟨β, hβ⟩)
    simpa [mem_mahloStage_iff] using hy.2

/-- Every measurable cardinal is Mahlo. -/
theorem measurableCardinal_isMahlo {κ : Cardinal.{u}} (hκ : IsMeasurableCardinal κ) :
    IsMahloCardinal κ :=
  Cardinal.IsMeasurable.isMahlo hκ

/-- Every measurable cardinal is `α`-Mahlo for every `α ≤ κ.ord`. -/
theorem measurableCardinal_isAlphaMahlo {κ : Cardinal.{u}} (hκ : IsMeasurableCardinal κ)
    {α : Ordinal.{u}} (hα : α ≤ κ.ord) : IsAlphaMahloCardinal α κ := by
  obtain ⟨U, hU⟩ := exists_normalMeasure_of_isMeasurableCardinal hκ
  have hlt : ∀ β < κ.ord, IsAlphaMahloCardinal β κ := by
    intro β hβ
    have hstep : IsAlphaMahloCardinal (Order.succ β) κ := by
      rw [isAlphaMahloCardinal_succ_iff]
      exact ⟨measurableCardinal_isStronglyInaccessible hκ,
        hU.isStationary_of_mem (normalMeasure_mahloStage_mem hU β hβ)⟩
    exact hstep.mono_ord (Order.le_succ β)
  rcases eq_or_lt_of_le hα with rfl | hαlt
  · have hlim : Order.IsSuccLimit κ.ord :=
      Cardinal.isSuccLimit_ord hκ.aleph0_lt.le
    exact (isAlphaMahloCardinal_limit_iff hlim).mpr
      ⟨measurableCardinal_isStronglyInaccessible hκ, hlt⟩
  · exact hlt α hαlt

/-- Every measurable cardinal is `κ`-Mahlo. -/
theorem measurableCardinal_isKappaMahlo {κ : Cardinal.{u}} (hκ : IsMeasurableCardinal κ) :
    IsKappaMahloCardinal κ :=
  measurableCardinal_isAlphaMahlo hκ le_rfl

/-- Diagonal reflection: for every normal measure `U` on `κ`, the set of `λ`-Mahlo cardinals
`λ < κ` belongs to `U`. -/
theorem normalMeasure_kappaMahlo_mem {κ : Cardinal.{u}} {U : Ultrafilter κ.ord.ToType}
    (hU : IsNormalMeasure κ U) :
    {x : κ.ord.ToType |
      let ξ := ((Ordinal.ToType.mk (o := κ.ord)).symm x).1
      ξ = ξ.card.ord ∧ IsKappaMahloCardinal ξ.card} ∈ U := by
  have hbase : mahloStage κ 0 ∈ U := normalMeasure_stronglyInaccessible_mem hU
  have hdiag : {x : κ.ord.ToType | ∀ b < x, x ∈ mahloStage κ (ordVal b)} ∈ U :=
    hU.diagInter_mem fun b ↦ normalMeasure_mahloStage_mem hU (ordVal b) (ordVal_lt b)
  refine U.sets_of_superset (U.inter_mem hbase hdiag) ?_
  intro x ⟨hx0, hxdiag⟩
  refine ⟨hx0.1, isKappaMahloCardinal_iff.mpr
    ⟨isAlphaMahloCardinal_zero_iff.mp hx0.2, fun α hα ↦ ?_⟩⟩
  have hαξ : α < ordVal x := by
    change α < ((Ordinal.ToType.mk (o := κ.ord)).symm x).1
    rw [hx0.1]
    exact hα
  let b : κ.ord.ToType := Ordinal.ToType.mk (o := κ.ord) ⟨α, hαξ.trans (ordVal_lt x)⟩
  have hbx : b < x := by
    rw [← ordVal_lt_iff]
    simpa [ordVal, b] using hαξ
  have hxb : x ∈ mahloStage κ (ordVal b) := hxdiag b hbx
  have hordb : ordVal b = α := by simp [ordVal, b]
  rw [hordb, mem_mahloStage_iff] at hxb
  exact hxb.2

/-- Hyper-Mahlo reflection: for every measurable cardinal `κ`, the set of `λ`-Mahlo cardinals
below `κ` is stationary in `κ.ord.ToType`. -/
theorem measurableCardinal_isStationary_kappaMahlo {κ : Cardinal.{u}}
    (hκ : IsMeasurableCardinal κ) :
    IsStationary {x : κ.ord.ToType |
      let ξ := ((Ordinal.ToType.mk (o := κ.ord)).symm x).1
      ξ = ξ.card.ord ∧ IsKappaMahloCardinal ξ.card} := by
  obtain ⟨U, hU⟩ := exists_normalMeasure_of_isMeasurableCardinal hκ
  exact hU.isStationary_of_mem (normalMeasure_kappaMahlo_mem hU)

/-! ### Scott's ultrapower elementary embedding and `V ≠ L` -/

/-- Scott's ultrapower theorem: every normal measure `U` on `κ.ord.ToType` induces a transitive
inner model `M : ZFClass.{u}` and an elementary embedding `j : V → M` with critical point `κ.ord`
that recovers `U` via `X ∈ U ↔ κ.ord.toZFSet ∈ j (ofOrdinalSub κ.ord X)`. -/
theorem normalMeasure_scottUltrapower_hasCriticalPoint {κ : Cardinal.{u}}
    {U : Ultrafilter κ.ord.ToType} (hU : IsNormalMeasure κ U) :
    ∃ (M : ZFClass.{u}) (j : ZFSet.{u} → ZFSet.{u}),
      ZFClass.HasCriticalPoint M j κ.ord ∧
        ∀ X : Set κ.ord.ToType, X ∈ U ↔ κ.ord.toZFSet ∈ j (ZFSet.ofOrdinalSub κ.ord X) := by
  have hwf : WellFounded (Ultrafilter.ultMem U) :=
    Ultrafilter.wellFounded_ultMem U hU.aleph0_lt hU.isKappaComplete
  refine ⟨Ultrafilter.ultModel U hwf, Ultrafilter.ultEmbed U hwf, ?_, ?_⟩
  · exact Ultrafilter.hasCriticalPoint_ultEmbed_of_isNormal U hU.1 hU.2.1 hU.2.2 hwf
  · intro X
    exact Ultrafilter.mem_iff_ord_toZFSet_mem_ultEmbed_of_isNormal U hU.1 hU.2.1 hU.2.2 hwf X

/-- Scott's characterization of measurable cardinals: `κ` is measurable if and only if `κ.ord` is
the critical point of an elementary embedding `j : V → M` into a transitive class `M`. -/
theorem isMeasurableCardinal_iff_exists_criticalPoint {κ : Cardinal.{u}} :
    IsMeasurableCardinal κ ↔
      ∃ (M : ZFClass.{u}) (j : ZFSet.{u} → ZFSet.{u}),
        ZFClass.HasCriticalPoint M j κ.ord := by
  constructor
  · intro hκ
    obtain ⟨U, hU⟩ := exists_normalMeasure_of_isMeasurableCardinal hκ
    obtain ⟨M, j, hcrit, _⟩ := normalMeasure_scottUltrapower_hasCriticalPoint hU
    exact ⟨M, j, hcrit⟩
  · rintro ⟨M, j, hcrit⟩
    have hm : κ.ord.card.IsMeasurable := hcrit.isMeasurable_card
    simpa [IsMeasurableCardinal, Cardinal.card_ord] using hm

/-- Scott's theorem (`V ≠ L` from a measurable cardinal): the existence of a measurable cardinal
implies that Gödel's constructible class is not the entire universe. -/
theorem measurableCardinal_constructibleClass_ne_univ {κ : Cardinal.{u}}
    (hκ : IsMeasurableCardinal κ) : ZFSet.constructibleClass.{u} ≠ Set.univ := fun hVL ↦
  Cardinal.IsMeasurable.constructibleClass_ne_univ hκ hVL

/-- Equivalent form of Scott's theorem: under `V = L`, no cardinal is measurable. -/
theorem not_isMeasurableCardinal_of_constructibleClass_eq_univ
    (hVL : ZFSet.constructibleClass.{u} = Set.univ) (κ : Cardinal.{u}) :
    ¬ IsMeasurableCardinal κ := fun hκ ↦
  measurableCardinal_constructibleClass_ne_univ hκ hVL

/-! ### Rowbottom's `< κ`-color Ramsey partition theorem -/

private theorem exists_strictMono_fin_of_aleph0_lt {κ : Cardinal.{u}} (hω : ℵ₀ < κ) (n : ℕ) :
    ∃ t : Fin n → κ.ord.ToType, StrictMono t := by
  have hlt : ∀ k : ℕ, (k : Ordinal.{u}) < κ.ord := fun k ↦
    (Ordinal.natCast_lt_omega0 k).trans
      (by simpa [Cardinal.ord_aleph0] using Cardinal.ord_lt_ord.mpr hω)
  refine ⟨fun i ↦ Ordinal.ToType.mk (o := κ.ord) ⟨(i.1 : Ordinal.{u}), hlt i.1⟩, ?_⟩
  intro i j hij
  exact (Ordinal.ToType.mk (o := κ.ord)).lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr (Nat.cast_lt.mpr hij))

private theorem strictMono_fin_cons {α : Type*} [Preorder α] {n : ℕ} {a : α} {s : Fin n → α}
    (hs : StrictMono s) (ha : ∀ i : Fin n, a < s i) : StrictMono (Fin.cons a s) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact absurd hij (lt_irrefl 0)
    | succ j' => simpa using ha j'
  | succ i' =>
    cases j using Fin.cases with
    | zero => exact absurd hij (not_lt_of_ge (Fin.zero_le _))
    | succ j' =>
      have hij' : i' < j' := Fin.succ_lt_succ_iff.mp hij
      simpa using hs hij'

/-- Rowbottom's `< κ`-color Ramsey partition theorem (`κ → (U)^n_{<κ}`): for any normal measure
`U` on `κ.ord.ToType`, any finite exponent `n : ℕ`, any color type `γ : Type u` with `#γ < κ`,
and any coloring `c` of strictly increasing `n`-tuples in `κ.ord.ToType`, there exist a `U`-large
homogeneous set `H ∈ U` and a color `val : γ` such that `c t = val` for every strictly increasing
`n`-tuple `t` in `H`. -/
theorem normalMeasure_rowbottom_ramseyPartition {κ : Cardinal.{u}}
    {U : Ultrafilter κ.ord.ToType} (hU : IsNormalMeasure κ U) (n : ℕ) {γ : Type u}
    (hγ : #γ < κ) (c : {t : Fin n → κ.ord.ToType // StrictMono t} → γ) :
    ∃ (H : Set κ.ord.ToType) (val : γ), H ∈ U ∧
      ∀ t : {t : Fin n → κ.ord.ToType // StrictMono t},
        (∀ i : Fin n, t.1 i ∈ H) → c t = val := by
  classical
  induction n with
  | zero =>
    let t₀ : {t : Fin 0 → κ.ord.ToType // StrictMono t} :=
      ⟨Fin.elim0, fun i ↦ i.elim0⟩
    refine ⟨Set.univ, c t₀, Filter.univ_mem, fun t _ ↦ ?_⟩
    have hteq : t = t₀ := by
      ext i
      exact i.elim0
    rw [hteq]
  | succ n ih =>
    obtain ⟨t₀, ht₀⟩ := exists_strictMono_fin_of_aleph0_lt hU.aleph0_lt (n + 1)
    let g₀ : γ := c ⟨t₀, ht₀⟩
    let cSub : κ.ord.ToType → {s : Fin n → κ.ord.ToType // StrictMono s} → γ :=
      fun a s ↦
        if h : ∀ i : Fin n, a < s.1 i then
          c ⟨Fin.cons a s.1, strictMono_fin_cons s.2 h⟩
        else
          g₀
    have hstep : ∀ a : κ.ord.ToType,
        ∃ (Ha : Set κ.ord.ToType) (vala : γ), Ha ∈ U ∧
          ∀ s : {s : Fin n → κ.ord.ToType // StrictMono s},
            (∀ i : Fin n, s.1 i ∈ Ha) → cSub a s = vala :=
      fun a ↦ ih (cSub a)
    choose H_of val_of hH_of hhom_of using hstep
    have hcov : (⋃ v : γ, {a : κ.ord.ToType | val_of a = v}) = Set.univ := by
      ext a
      simp
    obtain ⟨val, hvalU⟩ := hU.exists_mem_of_iUnion_eq_univ hγ hcov
    let H : Set κ.ord.ToType :=
      {a : κ.ord.ToType | val_of a = val} ∩ {a : κ.ord.ToType | ∀ b < a, a ∈ H_of b}
    have hHU : H ∈ U := U.inter_mem hvalU (hU.diagInter_mem hH_of)
    refine ⟨H, val, hHU, fun t htH ↦ ?_⟩
    let a : κ.ord.ToType := t.1 0
    let s : {s : Fin n → κ.ord.ToType // StrictMono s} :=
      ⟨fun i ↦ t.1 i.succ, fun _ _ hij ↦ t.2 (Fin.succ_lt_succ_iff.mpr hij)⟩
    have ha_lt : ∀ i : Fin n, a < s.1 i := fun i ↦ t.2 (Fin.succ_pos i)
    have hsH : ∀ i : Fin n, s.1 i ∈ H_of a := fun i ↦
      (htH i.succ).2 a (ha_lt i)
    have hval_a : val_of a = val := (htH 0).1
    have hc_eq : cSub a s = c t := by
      dsimp only [cSub]
      split_ifs
      congr 1
      ext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    calc
      c t = cSub a s := hc_eq.symm
      _ = val_of a := hhom_of a s hsH
      _ = val := hval_a

/-- Simultaneous countable-family Rowbottom partition theorem: a single `U`-large set `H ∈ U`
simultaneously homogenizes a family of `< κ`-colorings across all finite exponents `n : ℕ`. -/
theorem normalMeasure_rowbottom_allExponents {κ : Cardinal.{u}}
    {U : Ultrafilter κ.ord.ToType} (hU : IsNormalMeasure κ U) {γ : Type u} (hγ : #γ < κ)
    (c : (n : ℕ) → {t : Fin n → κ.ord.ToType // StrictMono t} → γ) :
    ∃ (H : Set κ.ord.ToType) (vals : ℕ → γ), H ∈ U ∧
      ∀ (n : ℕ) (t : {t : Fin n → κ.ord.ToType // StrictMono t}),
        (∀ i : Fin n, t.1 i ∈ H) → c n t = vals n := by
  have hall : ∀ n : ℕ, ∃ (Hn : Set κ.ord.ToType) (valn : γ), Hn ∈ U ∧
      ∀ t : {t : Fin n → κ.ord.ToType // StrictMono t},
        (∀ i : Fin n, t.1 i ∈ Hn) → c n t = valn :=
    fun n ↦ normalMeasure_rowbottom_ramseyPartition hU n hγ (c n)
  choose H_of vals hH_of hhom_of using hall
  have hnat : #(ULift.{u} ℕ) < κ := by
    simpa [Cardinal.mk_uLift, Cardinal.mk_nat] using hU.aleph0_lt
  let H : Set κ.ord.ToType := ⋂ n : ULift.{u} ℕ, H_of n.down
  have hHU : H ∈ U := hU.iInter_mem hnat fun n ↦ hH_of n.down
  refine ⟨H, vals, hHU, fun n t htH ↦ hhom_of n t fun i ↦ ?_⟩
  exact Set.mem_iInter.mp (htH i) (ULift.up n)

/-- Finite-subset Rowbottom partition theorem (`[κ]^{<ω} → (U)^{<ω}_{<κ}`): for every coloring of
all finite subsets of `κ.ord.ToType` in `< κ` colors, there exist a `U`-large set `H ∈ U` and a
color sequence `vals : ℕ → γ` such that every finite subset `F ⊆ H` has color `vals F.card`. -/
theorem normalMeasure_rowbottom_finsetPartition {κ : Cardinal.{u}}
    {U : Ultrafilter κ.ord.ToType} (hU : IsNormalMeasure κ U) {γ : Type u} (hγ : #γ < κ)
    (c : Finset κ.ord.ToType → γ) :
    ∃ (H : Set κ.ord.ToType) (vals : ℕ → γ), H ∈ U ∧
      ∀ F : Finset κ.ord.ToType, (∀ x ∈ F, x ∈ H) → c F = vals F.card := by
  classical
  let cTuple : (n : ℕ) → {t : Fin n → κ.ord.ToType // StrictMono t} → γ :=
    fun _ t ↦ c (Finset.univ.image t.1)
  obtain ⟨H, vals, hHU, hhom⟩ := normalMeasure_rowbottom_allExponents hU hγ cTuple
  refine ⟨H, vals, hHU, fun F hFH ↦ ?_⟩
  let e : Fin F.card ↪o κ.ord.ToType := F.orderEmbOfFin rfl
  let t : {t : Fin F.card → κ.ord.ToType // StrictMono t} := ⟨e, e.strictMono⟩
  have hImg : Finset.univ.image t.1 = F := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem F rfl i
    · intro hxF
      have hxRange : x ∈ Set.range (F.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact hxF
      exact hxRange
  have htH : ∀ i : Fin F.card, t.1 i ∈ H := fun i ↦
    hFH (t.1 i) (Finset.orderEmbOfFin_mem F rfl i)
  have hct : cTuple F.card t = vals F.card := hhom F.card t htH
  simpa [cTuple, hImg] using hct

/-- Silver–Rowbottom `< κ`-family partition theorem: for any normal measure `U` on `κ.ord.ToType`,
any index type `ι : Type u` with `#ι < κ`, any color type `γ : Type u` with `#γ < κ`, and any
family of finite-subset colorings `c : ι → Finset κ.ord.ToType → γ`, there exist a single `U`-large
set `H ∈ U` and color sequences `vals : ι → ℕ → γ` such that `c i F = vals i F.card` for every
`i : ι` and every finite subset `F ⊆ H`. -/
theorem normalMeasure_rowbottom_familyPartition {κ : Cardinal.{u}}
    {U : Ultrafilter κ.ord.ToType} (hU : IsNormalMeasure κ U) {ι γ : Type u}
    (hι : #ι < κ) (hγ : #γ < κ) (c : ι → Finset κ.ord.ToType → γ) :
    ∃ (H : Set κ.ord.ToType) (vals : ι → ℕ → γ), H ∈ U ∧
      ∀ (i : ι) (F : Finset κ.ord.ToType), (∀ x ∈ F, x ∈ H) → c i F = vals i F.card := by
  have hfun : #(ι → γ) < κ := by
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
    calc
      #γ ^ #ι ≤ ((2 : Cardinal.{u}) ^ #γ) ^ #ι :=
        Cardinal.power_le_power_right (Cardinal.cantor #γ).le
      _ = (2 : Cardinal.{u}) ^ (#γ * #ι) := by rw [← Cardinal.power_mul]
      _ < κ := hU.isStronglyInaccessibleCardinal.two_power_lt
        (Cardinal.mul_lt_of_lt hU.aleph0_lt.le hγ hι)
  obtain ⟨H, vals', hHU, hhom⟩ :=
    normalMeasure_rowbottom_finsetPartition hU hfun (fun F i ↦ c i F)
  refine ⟨H, fun i n ↦ vals' n i, hHU, fun i F hFH ↦ ?_⟩
  exact congrFun (hhom F hFH) i

/-- Silver–Rowbottom countable-image theorem: for any normal measure `U` on `κ.ord.ToType` and any
`< κ`-indexed family of `< κ`-valued colorings `c : ι → Finset κ.ord.ToType → γ`, there exists a
`U`-large set `H ∈ U` such that for every `i : ι`, the image of `[H]^{<ω}` under `c i` has
cardinality `≤ ℵ₀`. -/
theorem normalMeasure_rowbottom_bounded_countableImage {κ : Cardinal.{u}}
    {U : Ultrafilter κ.ord.ToType} (hU : IsNormalMeasure κ U) {ι γ : Type u}
    (hι : #ι < κ) (hγ : #γ < κ) (c : ι → Finset κ.ord.ToType → γ) :
    ∃ H : Set κ.ord.ToType, H ∈ U ∧
      ∀ i : ι, #(c i '' {F : Finset κ.ord.ToType | ∀ x ∈ F, x ∈ H}) ≤ ℵ₀ := by
  obtain ⟨H, vals, hHU, hhom⟩ := normalMeasure_rowbottom_familyPartition hU hι hγ c
  refine ⟨H, hHU, fun i ↦ ?_⟩
  have hsub :
      c i '' {F : Finset κ.ord.ToType | ∀ x ∈ F, x ∈ H} ⊆
        Set.range (fun n : ULift.{u} ℕ ↦ vals i n.down) := by
    rintro _ ⟨F, hFH, rfl⟩
    exact ⟨ULift.up F.card, (hhom i F hFH).symm⟩
  calc
    #(c i '' {F : Finset κ.ord.ToType | ∀ x ∈ F, x ∈ H})
      ≤ #(Set.range (fun n : ULift.{u} ℕ ↦ vals i n.down)) :=
        Cardinal.mk_le_mk_of_subset hsub
    _ ≤ #(ULift.{u} ℕ) := Cardinal.mk_range_le
    _ = ℵ₀ := by simp

end SetTheory.WadgeMeasurablePcfGen
