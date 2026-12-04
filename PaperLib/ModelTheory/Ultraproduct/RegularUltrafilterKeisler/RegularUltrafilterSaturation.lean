module

public import PaperLib.ModelTheory.Ultraproduct.CountablyIncompleteSaturation.AlephOneSaturation
public import PaperLib.Order.Filter.GoodUltrafilter.Basic

import PaperLib.ModelTheory.Saturation.Defs
import PaperLib.ModelTheory.Saturation.GoodUltraproduct
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Syntax
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Regular Ultrafilters and Chang--Keisler Saturation

This module builds on the canonical `PaperLib.Ultrafilter.IsRegular` predicate from
`PaperLib.ModelTheory.Ultraproduct.CountablyIncompleteSaturation.AlephOneSaturation`, proving
the Chang--Keisler existence of $\kappa$-regular ultrafilters on every infinite cardinal, the
Chang--Keisler ultrapower cardinality lower bound $2^\kappa \le |M^{\mathcal{U}}|$, and
Chang--Keisler $\aleph_1$-saturation for countably incomplete and regular ultraproducts and
ultrapowers over countable languages together with sharpness on principal ultrafilters.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.ModelTheory.GrothendieckKeislerVaught.exists_isRegularUltrafilter_finset`,
  `PaperLib.ModelTheory.GrothendieckKeislerVaught.isRegularUltrafilter_existsOn_everyInfiniteCard`,
  `PaperLib.ModelTheory.GrothendieckKeislerVaught.exists_isRegularUltrafilter_of_card_eq`,
  `PaperLib.ModelTheory.GrothendieckKeislerVaught.isRegular_isSeqCountablyIncomplete`:
  existence of $\kappa$-regular ultrafilters (`PaperLib.Ultrafilter.IsRegular`) on every infinite
  cardinal and on every index type of cardinality $\kappa$, plus the sequential
  countable-incompleteness bridge.
- `PaperLib.ModelTheory.GrothendieckKeislerVaught.two_pow_lift_le_card_ultrapower_of_isRegular`,
  `PaperLib.ModelTheory.GrothendieckKeislerVaught.two_pow_le_card_ultrapower_of_isRegular`:
  the Chang--Keisler ultrapower cardinality lower bound $2^\kappa \le |M^{\mathcal{U}}|$.
- `PaperLib.ModelTheory.GrothendieckKeislerVaught.countablyIncomplete_alephOneSaturated_ultraprod`,
  `PaperLib.ModelTheory.GrothendieckKeislerVaught.countablyIncomplete_alephOneSaturated_ultrapower`,
  `PaperLib.ModelTheory.GrothendieckKeislerVaught.isRegular_alephOneSaturated_ultraprod`,
  `PaperLib.ModelTheory.GrothendieckKeislerVaught.exists_nontrivial_alephOneSaturated_ultrapower`,
  `PaperLib.ModelTheory.GrothendieckKeislerVaught.not_alephOneSaturated_ultrapower_pure`,
  `PaperLib.ModelTheory.GrothendieckKeislerVaught.not_alephOneSaturated_ultraprod_pure`, and
`PaperLib.ModelTheory.GrothendieckKeislerVaught.isCountablyIncomplete_iff_isSeqCountablyIncomplete`:
  Chang--Keisler $\aleph_1$-saturation for countably incomplete and $\kappa$-regular ultraproducts
  over countable languages, plus non-saturation sharpness on principal ultrafilters `pure 0`.
-/

public section

open Cardinal Filter FirstOrder FirstOrder.Language Set

namespace PaperLib.ModelTheory.GrothendieckKeislerVaught

universe u v u₁ u₂

/-! ### 1. Chang--Keisler Regular Ultrafilters and Cardinality Bounds -/

section RegularUltrafilters

/-- On `Finset X` for any type `X`, there exists an `#X`-regular ultrafilter. -/
theorem exists_isRegularUltrafilter_finset (X : Type u) :
    ∃ U : Ultrafilter (Finset X), PaperLib.Ultrafilter.IsRegular U #X := by
  classical
  let A : X → Set (Finset X) := fun x ↦ {F : Finset X | x ∈ F}
  have hFIP : Ultrafilter.HasFiniteIntersectionProperty (Set.range A) :=
    Ultrafilter.hasFiniteIntersectionProperty_range fun s ↦
      ⟨s, Set.mem_iInter₂.mpr fun _ hx ↦ hx⟩
  obtain ⟨U, hU⟩ := hFIP.exists_ultrafilter
  refine ⟨U, PaperLib.Ultrafilter.isRegular_iff.mpr
    ⟨X, rfl, A, fun x ↦ hU (A x) (Set.mem_range_self x), fun F ↦ F.finite_toSet⟩⟩

/-- **Chang--Keisler Existence of Regular Ultrafilters**: for every infinite cardinal `κ`, there
exists an index type `I` of cardinality `κ` and a `κ`-regular ultrafilter `U` on `I`. -/
theorem isRegularUltrafilter_existsOn_everyInfiniteCard (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    ∃ (I : Type u) (_ : #I = κ) (U : Ultrafilter I), PaperLib.Ultrafilter.IsRegular U κ := by
  have hinf : Infinite κ.ord.ToType :=
    Cardinal.infinite_iff.mpr (hκ.trans_eq (Cardinal.mk_ord_toType κ).symm)
  obtain ⟨U, hreg⟩ := exists_isRegularUltrafilter_finset κ.ord.ToType
  have hcard : #(Finset κ.ord.ToType) = κ := by
    rw [Cardinal.mk_finset_of_infinite, Cardinal.mk_ord_toType]
  rw [Cardinal.mk_ord_toType] at hreg
  exact ⟨Finset κ.ord.ToType, hcard, U, hreg⟩

/-- Every type `I` of infinite cardinality `κ` supports a `κ`-regular ultrafilter. -/
theorem exists_isRegularUltrafilter_of_card_eq {I : Type u} {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hI : #I = κ) :
    ∃ U : Ultrafilter I, PaperLib.Ultrafilter.IsRegular U κ := by
  obtain ⟨I₀, hI₀, U₀, hreg⟩ := isRegularUltrafilter_existsOn_everyInfiniteCard κ hκ
  have heq : #I₀ = #I := hI₀.trans hI.symm
  obtain ⟨e⟩ := Cardinal.eq.mp heq
  exact ⟨U₀.map e, (PaperLib.Ultrafilter.isRegular_map_equiv_iff e U₀ κ).mpr hreg⟩

/-- Every `κ`-regular ultrafilter with `ℵ₀ ≤ κ` is sequentially countably incomplete. -/
theorem isRegular_isSeqCountablyIncomplete {I : Type u} {U : Ultrafilter I}
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hreg : PaperLib.Ultrafilter.IsRegular U κ) :
    PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter I) :=
  Ultrafilter.isCountablyIncomplete_iff_exists_seq_iInter_eq_empty.mp
    (hreg.isCountablyIncomplete hκ)

/-- **Chang--Keisler Regular Ultrapower Cardinality Bound (Universe-Polymorphic Form)**: if `M`
is infinite and `U` is `κ`-regular, then `2 ^ lift κ ≤ #((U : Filter I).Product fun _ : I ↦ M)`.
-/
theorem two_pow_lift_le_card_ultrapower_of_isRegular {I : Type u} {U : Ultrafilter I}
    {κ : Cardinal.{u}} (hreg : PaperLib.Ultrafilter.IsRegular U κ) (M : Type v) [Infinite M] :
    (2 : Cardinal.{max u v}) ^ (Cardinal.lift.{v} κ) ≤
      #((U : Filter I).Product fun _ : I ↦ M) := by
  classical
  obtain ⟨α, hα, E, hE_mem, hE_fin⟩ := PaperLib.Ultrafilter.isRegular_iff.mp hreg
  have hemb : ∀ i : I, Nonempty (Set {a : α // i ∈ E a} ↪ M) := fun i ↦ by
    have hfin_sub : Finite {a : α // i ∈ E a} := (hE_fin i).to_subtype
    have hlt : Cardinal.lift.{v} #(Set {a : α // i ∈ E a}) ≤ Cardinal.lift.{u} #M := by
      have h1 : (#(Set {a : α // i ∈ E a}) : Cardinal.{u}) < ℵ₀ :=
        Cardinal.lt_aleph0_iff_finite.mpr inferInstance
      have h1' : Cardinal.lift.{v} #(Set {a : α // i ∈ E a}) <
          (ℵ₀ : Cardinal.{max u v}) := by
        simpa using Cardinal.lift_lt.mpr h1
      have h2 : (ℵ₀ : Cardinal.{max u v}) ≤ Cardinal.lift.{u} #M := by
        simp [Cardinal.aleph0_le_mk M]
      exact (h1'.trans_le h2).le
    exact Cardinal.lift_mk_le'.mp hlt
  let e : ∀ i : I, Set {a : α // i ∈ E a} ↪ M := fun i ↦ Classical.choice (hemb i)
  let Φ : Set α → FirstOrder.Language.Ultrapower U M := fun T ↦
    ((fun i : I ↦ e i {x : {a : α // i ∈ E a} | x.1 ∈ T} : I → M) :
      FirstOrder.Language.Ultrapower U M)
  have hΦ_inj : Function.Injective Φ := by
    intro T₁ T₂ hT
    by_contra hne
    have hdiff : (∃ a : α, a ∈ T₁ ∧ a ∉ T₂) ∨ (∃ a : α, a ∈ T₂ ∧ a ∉ T₁) := by
      by_contra hnone
      apply hne
      ext a
      constructor
      · intro h1
        by_contra h2
        exact hnone (Or.inl ⟨a, h1, h2⟩)
      · intro h2
        by_contra h1
        exact hnone (Or.inr ⟨a, h2, h1⟩)
    have h_ev : ∀ᶠ i in (U : Filter I),
        e i {x | x.1 ∈ T₁} = e i {x | x.1 ∈ T₂} := Filter.Germ.coe_eq.mp hT
    rcases hdiff with ⟨a₀, h1, h2⟩ | ⟨a₀, h2, h1⟩
    · have hinter : (E a₀ ∩ {i : I | e i {x | x.1 ∈ T₁} = e i {x | x.1 ∈ T₂}}) ∈
          (U : Filter I) := Filter.inter_mem (hE_mem a₀) h_ev
      obtain ⟨i, hiS, hieq⟩ := U.nonempty_of_mem hinter
      have hset : {x : {a : α // i ∈ E a} | x.1 ∈ T₁} =
          {x : {a : α // i ∈ E a} | x.1 ∈ T₂} := (e i).injective hieq
      have hx1 : (⟨a₀, hiS⟩ : {a : α // i ∈ E a}) ∈
          {x : {a : α // i ∈ E a} | x.1 ∈ T₁} := h1
      rw [hset] at hx1
      exact h2 hx1
    · have hinter : (E a₀ ∩ {i : I | e i {x | x.1 ∈ T₁} = e i {x | x.1 ∈ T₂}}) ∈
          (U : Filter I) := Filter.inter_mem (hE_mem a₀) h_ev
      obtain ⟨i, hiS, hieq⟩ := U.nonempty_of_mem hinter
      have hset : {x : {a : α // i ∈ E a} | x.1 ∈ T₁} =
          {x : {a : α // i ∈ E a} | x.1 ∈ T₂} := (e i).injective hieq
      have hx2 : (⟨a₀, hiS⟩ : {a : α // i ∈ E a}) ∈
          {x : {a : α // i ∈ E a} | x.1 ∈ T₂} := h2
      rw [← hset] at hx2
      exact h1 hx2
  have h_le : Cardinal.lift.{v} #(Set α) ≤ #((U : Filter I).Product fun _ : I ↦ M) := by
    have hinj' : Function.Injective (fun x : ULift.{v} (Set α) ↦ Φ x.down) :=
      hΦ_inj.comp ULift.down_injective
    simpa [Cardinal.mk_uLift] using Cardinal.mk_le_of_injective hinj'
  rw [Cardinal.mk_set, hα, Cardinal.lift_power, Cardinal.lift_ofNat] at h_le
  exact h_le

/-- **Chang--Keisler Regular Ultrapower Cardinality Bound**: if `M : Type u` is infinite and `U`
on `I : Type u` is `κ`-regular, then `2 ^ κ ≤ #((U : Filter I).Product fun _ : I ↦ M)`. -/
theorem two_pow_le_card_ultrapower_of_isRegular {I : Type u} {U : Ultrafilter I}
    {κ : Cardinal.{u}} (hreg : PaperLib.Ultrafilter.IsRegular U κ) (M : Type u) [Infinite M] :
    (2 : Cardinal.{u}) ^ κ ≤ #((U : Filter I).Product fun _ : I ↦ M) := by
  simpa using two_pow_lift_le_card_ultrapower_of_isRegular hreg M

end RegularUltrafilters

/-! ### 2. Chang--Keisler $\aleph_1$-Saturation and Principal-Ultrafilter Sharpness -/

section CountablyIncompleteSaturation

/-- For an ultrafilter `U`, countable incompleteness (`Filter.IsCountablyIncomplete`) is equivalent
to sequential countable incompleteness (`PaperLib.Filter.IsSeqCountablyIncomplete`). -/
theorem isCountablyIncomplete_iff_isSeqCountablyIncomplete {I : Type u} (U : Ultrafilter I) :
    U.toFilter.IsCountablyIncomplete ↔ PaperLib.Filter.IsSeqCountablyIncomplete (U : Filter I) :=
  Ultrafilter.isCountablyIncomplete_iff_exists_seq_iInter_eq_empty

/-- **Chang--Keisler $\aleph_1$-Saturation Theorem**: every ultraproduct of nonempty structures over
a countable language along a countably incomplete ultrafilter is $\aleph_1$-saturated. -/
theorem countablyIncomplete_alephOneSaturated_ultraprod
    {L : Language.{u₁, u₂}} [Countable L.Symbols] {I : Type u} {U : Ultrafilter I}
    (hU : U.toFilter.IsCountablyIncomplete) (M : I → Type v)
    [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)] :
    L.IsLambdaSaturated ((U : Filter I).Product M) (ℵ_ 1) :=
  FirstOrder.Language.Ultraproduct.isLambdaSaturated_aleph_one_of_isCountablyIncomplete hU M

/-- **Chang--Keisler $\aleph_1$-Saturation for Ultrapowers**: every ultrapower over a countable
language along a countably incomplete ultrafilter is $\aleph_1$-saturated. -/
theorem countablyIncomplete_alephOneSaturated_ultrapower
    {L : Language.{u₁, u₂}} [Countable L.Symbols] {I : Type u} {U : Ultrafilter I}
    (hU : U.toFilter.IsCountablyIncomplete) (M : Type v) [L.Structure M] :
    L.IsLambdaSaturated (FirstOrder.Language.Ultrapower U M) (ℵ_ 1) :=
  Ultrafilter.isLambdaSaturated_ultrapower_aleph_one_of_isCountablyIncomplete hU M

/-- Every ultraproduct of nonempty structures over a countable language along a `κ`-regular
ultrafilter (`κ ≥ ℵ₀`) is $\aleph_1$-saturated. -/
theorem isRegular_alephOneSaturated_ultraprod
    {L : Language.{u₁, u₂}} [Countable L.Symbols] {I : Type u} {U : Ultrafilter I}
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hreg : PaperLib.Ultrafilter.IsRegular U κ) (M : I → Type v)
    [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)] :
    L.IsLambdaSaturated ((U : Filter I).Product M) (ℵ_ 1) :=
  countablyIncomplete_alephOneSaturated_ultraprod (hreg.isCountablyIncomplete hκ) M

/-- Positive witness for Chang--Keisler $\aleph_1$-saturation: over `Language.empty`, the ultrapower
of `ℕ` along `Filter.hyperfilter ℕ` is $\aleph_1$-saturated. -/
theorem exists_nontrivial_alephOneSaturated_ultrapower :
    ∃ (L : Language.{0, 0}) (_ : Countable L.Symbols) (I : Type) (U : Ultrafilter I)
      (M : Type) (_ : Infinite M) (_ : L.Structure M),
      L.IsLambdaSaturated (FirstOrder.Language.Ultrapower U M) (ℵ_ 1) := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  exact ⟨Language.empty, inferInstance, ℕ, Filter.hyperfilter ℕ, ℕ, inferInstance,
    Language.emptyStructure,
    countablyIncomplete_alephOneSaturated_ultrapower
      (Ultrafilter.isCountablyIncomplete_of_le_cofinite Filter.hyperfilter_le_cofinite) ℕ⟩

/-- Sharpness witness for Chang--Keisler $\aleph_1$-saturation: for the principal ultrafilter
`pure 0` on `ℕ`, the ultrapower of `ℕ` over `Language.constantsOn ℕ` fails to be
$\aleph_1$-saturated. -/
theorem not_alephOneSaturated_ultrapower_pure :
    ¬ (Language.constantsOn ℕ).IsLambdaSaturated
        (FirstOrder.Language.Ultrapower (pure 0 : Ultrafilter ℕ) ℕ) (ℵ_ 1) :=
  fun h ↦ Ultrafilter.not_isLambdaSaturated_ultrapower_pure_constantsOn_nat_aleph0
    (h.mono Cardinal.aleph0_lt_aleph_one.le)

/-- Non-saturation sharpness witness for ultraproducts along `pure 0` over `Language.constantsOn ℕ`.
-/
theorem not_alephOneSaturated_ultraprod_pure :
    ¬ (Language.constantsOn ℕ).IsLambdaSaturated
        (((pure 0 : Ultrafilter ℕ) : Filter ℕ).Product (fun _ : ℕ ↦ ℕ)) (ℵ_ 1) :=
  not_alephOneSaturated_ultrapower_pure

end CountablyIncompleteSaturation

end PaperLib.ModelTheory.GrothendieckKeislerVaught
