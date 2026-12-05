module

public import PaperLib.SetTheory.Cardinal.WeakPower
public import PaperLib.SetTheory.Ultrafilter.NormalUltrafilter

import PaperLib.SetTheory.Ordinal.PartitionCalculus
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# Polarized Partition Relations, Almost-Disjoint Families, and Finite Stepping-Up

This module develops the polarized partition calculus for ordinals, cardinals, filters, and
stationary subsets under standard Lean axioms:

1. **Polarized partition relations**: `Ordinal.PolarizedPartitionArrow α β γ δ χ`
   ($\binom{\alpha}{\beta} \longrightarrow \binom{\gamma}{\delta}^{1,1}_\chi$), bounded-color
   variants `Ordinal.PolarizedPartitionArrowLt`, cardinal specializations
   `Cardinal.PolarizedPartitionArrow` / `Cardinal.PolarizedPartitionArrowLt`, filter-target arrows
   `Ordinal.PolarizedFilterArrow` / `Ordinal.PolarizedFilterArrowLt`, and stationary-target arrows
   `Cardinal.PolarizedStationaryArrow` / `Cardinal.PolarizedStationaryArrowLt`.
2. **Almost-disjoint functions and negative polarized relations**: `Function.AreAlmostDisjoint`,
   `Ordinal.not_polarizedPartitionArrow_two_of_areAlmostDisjoint`, and the
   $(\aleph_2, \aleph_1, \aleph_0)$ countable-coincidence specialization.
3. **Baumgartner's finite stepping-up theorem** (Baumgartner 1989): for regular $\kappa$ and
   $\aleph_0 \le \chi < \kappa$, $\binom{\kappa^+}{\kappa} \longrightarrow
   \binom{2}{\kappa}^{1,1}_\chi$ implies $\binom{\kappa^+}{\kappa} \longrightarrow
   \binom{m}{\kappa}^{1,1}_\chi$ for every $m \in \mathbb{N}$
   (`Cardinal.polarizedPartitionArrow_nat_of_two`).
4. **Inaccessible polarized partition theorems and ultrafilter arrows**: unconditional relations at
   weakly and strongly inaccessible cardinals (`Cardinal.IsWeaklyInaccessible`,
   `Cardinal.IsInaccessible`) and filter/stationary arrows for $\kappa$-complete and normal uniform
   ultrafilters (`Ultrafilter.polarizedFilterArrow_succ`,
   `Ultrafilter.polarizedStationaryArrow_succ`).

## Main declarations

- `Ordinal.PolarizedPartitionArrow`, `Ordinal.PolarizedPartitionArrowLt`,
  `Ordinal.polarizedPartitionArrow_iff_wellOrder`, `Ordinal.polarizedPartitionArrow_iff_le`,
  `Ordinal.polarizedPartitionArrow_iff_image2`, `Ordinal.typeLT_eq_ord_iff_mk_eq`,
  `Ordinal.polarizedPartitionArrow_omega0_nat`, `Ordinal.not_polarizedPartitionArrow_omega0_aleph0`.
- `Cardinal.PolarizedPartitionArrow`, `Cardinal.PolarizedPartitionArrowLt`,
  `Ordinal.PolarizedFilterArrow`, `Ordinal.PolarizedFilterArrowLt`,
  `Cardinal.PolarizedStationaryArrow`, `Cardinal.PolarizedStationaryArrowLt`.
- `Function.AreAlmostDisjoint`, `Ordinal.not_polarizedPartitionArrow_two_of_areAlmostDisjoint`,
  `Cardinal.not_polarizedPartitionArrow_aleph_two_aleph_one_of_coincidence_le_aleph0`.
- `Cardinal.polarizedPartitionArrow_nat_of_two`, `Cardinal.polarizedPartitionArrowLt_nat_of_two`,
  `Cardinal.polarizedPartitionArrow_aleph_two_aleph_one_nat_of_two`.
- `Cardinal.IsWeaklyInaccessible.polarizedPartitionArrowLt_two`,
  `Cardinal.IsInaccessible.polarizedPartitionArrowLt_of_lt`,
  `Cardinal.polarizedPartitionArrowLt_of_isInaccessible_of_two`,
  `Ultrafilter.polarizedFilterArrow_succ`, `Ultrafilter.polarizedStationaryArrow_succ`,
  `Cardinal.IsMeasurable.polarizedStationaryArrowLt_succ`.
-/

@[expose] public section

open Function Set
open scoped Cardinal Ordinal

universe u v

/-! ### 1. Order-Type Helpers and Polarized Partition Arrows -/

namespace Ordinal

section OrderTypeAPI

/-- Image under an `OrderEmbedding` preserves the ordinal order type `typeLT` of subsets. -/
theorem typeLT_image_orderEmbedding {X Y : Type u} [LinearOrder X] [WellFoundedLT X]
    [LinearOrder Y] [WellFoundedLT Y] (e : X ↪o Y) (S : Set X) :
    typeLT (e '' S : Set Y) = typeLT S := by
  let iso : S ≃o (e '' S : Set Y) :=
    { toFun := fun x ↦ ⟨e x.1, x.1, x.2, rfl⟩
      invFun := fun y ↦ ⟨y.2.choose, y.2.choose_spec.1⟩
      left_inv := fun x ↦ Subtype.ext
        (e.injective (⟨e x.1, x.1, x.2, rfl⟩ : (e '' S : Set Y)).2.choose_spec.2)
      right_inv := fun y ↦ Subtype.ext y.2.choose_spec.2
      map_rel_iff' := fun {_ _} ↦ e.le_iff_le }
  exact (type_eq.mpr ⟨iso.toRelIsoLT⟩).symm

/-- Canonical initial-segment order embedding `α.ToType ↪o β.ToType` induced by `α ≤ β`. -/
noncomputable def toTypeOrderEmbedding {α β : Ordinal.{u}} (h : α ≤ β) : α.ToType ↪o β.ToType :=
  OrderEmbedding.ofMapLEIff
    (fun x ↦ ToType.mk
      ⟨(ToType.mk.symm x).1, Set.mem_Iio.mpr ((Set.mem_Iio.mp (ToType.mk.symm x).2).trans_le h)⟩)
    fun x y ↦ by
      change ToType.mk _ ≤ ToType.mk _ ↔ x ≤ y
      rw [ToType.mk.le_iff_le, Subtype.mk_le_mk]; exact ToType.mk.symm.le_iff_le

/-- A subset `B : Set κ.ord.ToType` has order type `κ.ord` if and only if `#B = κ`. -/
theorem typeLT_eq_ord_iff_mk_eq {κ : Cardinal.{u}} {B : Set κ.ord.ToType} :
    typeLT B = κ.ord ↔ #B = κ := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm (typeLT_le_of_subset_toType B) ?_⟩
  · rw [← card_type (· < · : B → B → Prop), show type (· < · : B → B → Prop) = typeLT B from rfl,
      h, Cardinal.card_ord]
  · by_contra! hlt
    exact (show #B < κ by rw [← card_type (· < · : B → B → Prop)]; exact Cardinal.lt_ord.mp hlt).ne
      h

private lemma typeLT_coe_finset {X : Type u} [LinearOrder X] [WellFoundedLT X] (s : Finset X) :
    typeLT (s : Set X) = (s.card : Ordinal.{u}) := by
  have : Fintype (s : Set X) := inferInstance; simp [type_fintype]

private lemma nonempty_of_pos_typeLT {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {S : Set X} {γ : Ordinal.{u}} (hγ : 0 < γ) (hS : typeLT S = γ) : S.Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp] at hS; exact hγ.ne (by simpa using hS)

private lemma exists_lt_of_typeLT_eq_two {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {A : Set X} (hA : typeLT A = 2) : ∃ x ∈ A, ∃ y ∈ A, x < y := by
  let a : A := enum (α := A) (· < ·) ⟨(0 : Ordinal.{u}), Set.mem_Iio.mpr (hA ▸ zero_lt_two)⟩
  let b : A := enum (α := A) (· < ·) ⟨(1 : Ordinal.{u}), Set.mem_Iio.mpr (hA ▸ one_lt_two)⟩
  have hab : a < b := (enum_lt_enum (r := (· < ·))).mpr
    (Subtype.mk_lt_mk.mpr (zero_lt_one (α := Ordinal.{u})))
  exact ⟨a.1, a.2, b.1, b.2, hab⟩

end OrderTypeAPI

section PolarizedArrows

variable {α α' β β' γ γ' δ δ' τ : Ordinal.{u}} {χ χ' κ κ' : Cardinal.{u}}

/-- The polarized ordinal partition relation $\binom{\alpha}{\beta} \longrightarrow
\binom{\gamma}{\delta}^{1,1}_\chi$ on `α.ToType × β.ToType`. -/
def PolarizedPartitionArrow (α β γ δ : Ordinal.{u}) (χ : Cardinal.{u}) : Prop :=
  ∀ c : α.ToType → β.ToType → χ.ord.ToType, ∃ (i : χ.ord.ToType) (A : Set α.ToType)
    (B : Set β.ToType), typeLT A = γ ∧ typeLT B = δ ∧ ∀ a ∈ A, ∀ b ∈ B, c a b = i

theorem polarizedPartitionArrow_def (α β γ δ : Ordinal.{u}) (χ : Cardinal.{u}) :
    PolarizedPartitionArrow α β γ δ χ = (∀ c : α.ToType → β.ToType → χ.ord.ToType,
      ∃ (i : χ.ord.ToType) (A : Set α.ToType) (B : Set β.ToType),
        typeLT A = γ ∧ typeLT B = δ ∧ ∀ a ∈ A, ∀ b ∈ B, c a b = i) := rfl

@[simp, grind =] theorem polarizedPartitionArrow_iff : PolarizedPartitionArrow α β γ δ χ ↔
    ∀ c : α.ToType → β.ToType → χ.ord.ToType, ∃ (i : χ.ord.ToType) (A : Set α.ToType)
      (B : Set β.ToType), typeLT A = γ ∧ typeLT B = δ ∧ ∀ a ∈ A, ∀ b ∈ B, c a b = i := Iff.rfl

/-- The `< κ`-color polarized ordinal partition relation
$\binom{\alpha}{\beta} \longrightarrow \binom{\gamma}{\delta}^{1,1}_{<\kappa}$. -/
def PolarizedPartitionArrowLt (α β γ δ : Ordinal.{u}) (κ : Cardinal.{u}) : Prop :=
  ∀ ⦃χ : Cardinal.{u}⦄, 0 < χ → χ < κ → PolarizedPartitionArrow α β γ δ χ

theorem polarizedPartitionArrowLt_def (α β γ δ : Ordinal.{u}) (κ : Cardinal.{u}) :
    PolarizedPartitionArrowLt α β γ δ κ =
      (∀ ⦃χ : Cardinal.{u}⦄, 0 < χ → χ < κ → PolarizedPartitionArrow α β γ δ χ) := rfl

@[grind =] theorem polarizedPartitionArrowLt_iff : PolarizedPartitionArrowLt α β γ δ κ ↔
    ∀ ⦃χ : Cardinal.{u}⦄, 0 < χ → χ < κ → PolarizedPartitionArrow α β γ δ χ := Iff.rfl

/-- Filter-target polarized ordinal partition relation for `F : Filter X`. -/
def PolarizedFilterArrow (α : Ordinal.{u}) {X : Type u} (F : Filter X) (τ : Ordinal.{u})
    (χ : Cardinal.{u}) : Prop :=
  ∀ c : α.ToType → X → χ.ord.ToType, ∃ (i : χ.ord.ToType) (A : Set α.ToType) (B : Set X),
    typeLT A = τ ∧ B ∈ F ∧ ∀ a ∈ A, ∀ b ∈ B, c a b = i

theorem polarizedFilterArrow_def (α : Ordinal.{u}) {X : Type u} (F : Filter X) (τ : Ordinal.{u})
    (χ : Cardinal.{u}) : PolarizedFilterArrow α F τ χ = (∀ c : α.ToType → X → χ.ord.ToType,
      ∃ (i : χ.ord.ToType) (A : Set α.ToType) (B : Set X),
        typeLT A = τ ∧ B ∈ F ∧ ∀ a ∈ A, ∀ b ∈ B, c a b = i) := rfl

@[simp, grind =] theorem polarizedFilterArrow_iff {X : Type u} {F : Filter X} :
    PolarizedFilterArrow α F τ χ ↔ ∀ c : α.ToType → X → χ.ord.ToType,
      ∃ (i : χ.ord.ToType) (A : Set α.ToType) (B : Set X),
        typeLT A = τ ∧ B ∈ F ∧ ∀ a ∈ A, ∀ b ∈ B, c a b = i := Iff.rfl

/-- Bounded-color filter-target polarized ordinal partition relation. -/
def PolarizedFilterArrowLt (α : Ordinal.{u}) {X : Type u} (F : Filter X) (τ : Ordinal.{u})
    (κ : Cardinal.{u}) : Prop :=
  ∀ ⦃χ : Cardinal.{u}⦄, 0 < χ → χ < κ → PolarizedFilterArrow α F τ χ

theorem polarizedFilterArrowLt_def (α : Ordinal.{u}) {X : Type u} (F : Filter X)
    (τ : Ordinal.{u}) (κ : Cardinal.{u}) : PolarizedFilterArrowLt α F τ κ =
      (∀ ⦃χ : Cardinal.{u}⦄, 0 < χ → χ < κ → PolarizedFilterArrow α F τ χ) := rfl

@[grind =] theorem polarizedFilterArrowLt_iff {X : Type u} {F : Filter X} :
    PolarizedFilterArrowLt α F τ κ ↔
      ∀ ⦃χ : Cardinal.{u}⦄, 0 < χ → χ < κ → PolarizedFilterArrow α F τ χ := Iff.rfl

/-- When `0 < α` and `0 < β`, `PolarizedPartitionArrow α β γ δ 0` holds vacuously. -/
theorem polarizedPartitionArrow_zero_colors (hα : 0 < α) (hβ : 0 < β) (γ δ : Ordinal.{u}) :
    PolarizedPartitionArrow α β γ δ 0 := by
  obtain ⟨a₀⟩ := nonempty_toType_iff.mpr hα.ne'
  obtain ⟨b₀⟩ := nonempty_toType_iff.mpr hβ.ne'
  intro c; have hemp : IsEmpty (0 : Cardinal.{u}).ord.ToType := by
    rw [Cardinal.ord_zero]; infer_instance
  exact hemp.elim (c a₀ b₀)

/-- Whenever `0 < α` and `0 < β`, `PolarizedPartitionArrowLt α β γ δ κ` is equivalent to
quantifying over all `χ < κ` without the `0 < χ` guard. -/
theorem polarizedPartitionArrowLt_iff_forall_lt (hα : 0 < α) (hβ : 0 < β) :
    PolarizedPartitionArrowLt α β γ δ κ ↔ ∀ χ < κ, PolarizedPartitionArrow α β γ δ χ := by
  refine ⟨fun h χ hχ ↦ ?_, fun h χ _ hχ ↦ h χ hχ⟩
  exact (eq_or_lt_of_le (zero_le : 0 ≤ χ)).elim
    (fun h0 ↦ h0 ▸ polarizedPartitionArrow_zero_colors hα hβ γ δ) fun hpos ↦ h hpos hχ

/-- Transpose symmetry for `Ordinal.PolarizedPartitionArrow`. -/
theorem PolarizedPartitionArrow.symm (h : PolarizedPartitionArrow α β γ δ χ) :
    PolarizedPartitionArrow β α δ γ χ := fun c ↦
  let ⟨i, A, B, hA, hB, hc⟩ := h fun a b ↦ c b a
  ⟨i, B, A, hB, hA, fun b hb a ha ↦ hc a ha b hb⟩

/-- Transpose symmetry equivalence for `Ordinal.PolarizedPartitionArrow`. -/
theorem polarizedPartitionArrow_comm :
    PolarizedPartitionArrow α β γ δ χ ↔ PolarizedPartitionArrow β α δ γ χ :=
  ⟨PolarizedPartitionArrow.symm, PolarizedPartitionArrow.symm⟩

/-- Transpose symmetry for `Ordinal.PolarizedPartitionArrowLt`. -/
theorem PolarizedPartitionArrowLt.symm (h : PolarizedPartitionArrowLt α β γ δ κ) :
    PolarizedPartitionArrowLt β α δ γ κ := fun _ h₀ hlt ↦ (h h₀ hlt).symm

/-- Transport of `Ordinal.PolarizedPartitionArrow` along `eX : X ≃o α.ToType`,
`eY : Y ≃o β.ToType`, and `eC : C ≃ χ.ord.ToType`. -/
theorem polarizedPartitionArrow_iff_orderIso {X Y C : Type u} [LinearOrder X] [WellFoundedLT X]
    [LinearOrder Y] [WellFoundedLT Y] (eX : X ≃o α.ToType) (eY : Y ≃o β.ToType)
    (eC : C ≃ χ.ord.ToType) : PolarizedPartitionArrow α β γ δ χ ↔
      ∀ c : X → Y → C, ∃ (i : C) (A : Set X) (B : Set Y),
        typeLT A = γ ∧ typeLT B = δ ∧ ∀ a ∈ A, ∀ b ∈ B, c a b = i := by
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨i, A, B, hA, hB, hc⟩ := h fun a b ↦ eC (c (eX.symm a) (eY.symm b))
    refine ⟨eC.symm i, eX.symm '' A, eY.symm '' B,
      (typeLT_image_orderIso eX.symm A).trans hA, (typeLT_image_orderIso eY.symm B).trans hB, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact eC.injective (by simpa only [eC.apply_symm_apply] using hc a ha b hb)
  · obtain ⟨i, A, B, hA, hB, hc⟩ := h fun x y ↦ eC.symm (c (eX x) (eY y))
    refine ⟨eC i, eX '' A, eY '' B,
      (typeLT_image_orderIso eX A).trans hA, (typeLT_image_orderIso eY B).trans hB, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact eC.symm.injective (by simpa only [eC.symm_apply_apply] using hc x hx y hy)

/-- Transport of `Ordinal.PolarizedPartitionArrow` to well-ordered types `X`, `Y` of order types
`α`, `β` and a color type `C` of cardinality `χ`. -/
theorem polarizedPartitionArrow_iff_wellOrder {X Y C : Type u} [LinearOrder X] [WellFoundedLT X]
    [LinearOrder Y] [WellFoundedLT Y] (hX : typeLT X = α) (hY : typeLT Y = β) (hC : #C = χ) :
    PolarizedPartitionArrow α β γ δ χ ↔
      ∀ c : X → Y → C, ∃ (i : C) (A : Set X) (B : Set Y),
        typeLT A = γ ∧ typeLT B = δ ∧ ∀ a ∈ A, ∀ b ∈ B, c a b = i := by
  obtain ⟨fX⟩ := type_eq.mp (hX.trans (type_toType α).symm)
  obtain ⟨fY⟩ := type_eq.mp (hY.trans (type_toType β).symm)
  obtain ⟨eC⟩ := Cardinal.eq.mp (hC.trans (Cardinal.mk_ord_toType χ).symm)
  exact polarizedPartitionArrow_iff_orderIso (OrderIso.ofRelIsoLT fX) (OrderIso.ofRelIsoLT fY) eC

/-- Characterization of `Ordinal.PolarizedPartitionArrow` via `≤`-order-type bounds. -/
theorem polarizedPartitionArrow_iff_le : PolarizedPartitionArrow α β γ δ χ ↔
    ∀ c : α.ToType → β.ToType → χ.ord.ToType, ∃ (i : χ.ord.ToType) (A : Set α.ToType)
      (B : Set β.ToType), γ ≤ typeLT A ∧ δ ≤ typeLT B ∧ ∀ a ∈ A, ∀ b ∈ B, c a b = i := by
  refine ⟨fun h c ↦ let ⟨i, A, B, hA, hB, hc⟩ := h c; ⟨i, A, B, hA.ge, hB.ge, hc⟩, fun h c ↦ ?_⟩
  obtain ⟨i, A, B, hA, hB, hc⟩ := h c
  obtain ⟨A', hA'A, hA'⟩ := exists_subset_typeLT_eq_of_le hA
  obtain ⟨B', hB'B, hB'⟩ := exists_subset_typeLT_eq_of_le hB
  exact ⟨i, A', B', hA', hB', fun a ha b hb ↦ hc a (hA'A ha) b (hB'B hb)⟩

/-- Characterization of `Ordinal.PolarizedFilterArrow` via `τ ≤ typeLT A`. -/
theorem polarizedFilterArrow_iff_le {X : Type u} {F : Filter X} : PolarizedFilterArrow α F τ χ ↔
    ∀ c : α.ToType → X → χ.ord.ToType, ∃ (i : χ.ord.ToType) (A : Set α.ToType) (B : Set X),
      τ ≤ typeLT A ∧ B ∈ F ∧ ∀ a ∈ A, ∀ b ∈ B, c a b = i := by
  refine ⟨fun h c ↦ let ⟨i, A, B, hA, hB, hc⟩ := h c; ⟨i, A, B, hA.ge, hB, hc⟩, fun h c ↦ ?_⟩
  obtain ⟨i, A, B, hA, hB, hc⟩ := h c
  obtain ⟨A', hA'A, hA'⟩ := exists_subset_typeLT_eq_of_le hA
  exact ⟨i, A', B, hA', hB, fun a ha b hb ↦ hc a (hA'A ha) b hb⟩

/-- Singleton-`Set.image2` characterization of `PolarizedPartitionArrow` for `0 < γ` and `0 < δ`. -/
theorem polarizedPartitionArrow_iff_image2 (hγ : 0 < γ) (hδ : 0 < δ) :
    PolarizedPartitionArrow α β γ δ χ ↔ ∀ c : α.ToType → β.ToType → χ.ord.ToType,
      ∃ (i : χ.ord.ToType) (A : Set α.ToType) (B : Set β.ToType),
        typeLT A = γ ∧ typeLT B = δ ∧ Set.image2 c A B = {i} := by
  refine forall_congr' fun c ↦ exists_congr fun i ↦ exists_congr fun A ↦ exists_congr fun B ↦
    and_congr_right fun hA ↦ and_congr_right fun hB ↦ ?_
  obtain ⟨a₀, ha₀⟩ := nonempty_of_pos_typeLT hγ hA; obtain ⟨b₀, hb₀⟩ := nonempty_of_pos_typeLT hδ hB
  refine ⟨fun hc ↦ Set.Subset.antisymm ?_
      (Set.singleton_subset_iff.mpr ⟨a₀, ha₀, b₀, hb₀, hc a₀ ha₀ b₀ hb₀⟩),
    fun himg a ha b hb ↦ Set.mem_singleton_iff.mp (himg ▸ Set.mem_image2_of_mem ha hb)⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩; exact Set.mem_singleton_iff.mpr (hc a ha b hb)

/-- Singleton-product-image characterization of `PolarizedPartitionArrow` for `0 < γ`, `0 < δ`. -/
theorem polarizedPartitionArrow_iff_image_prod (hγ : 0 < γ) (hδ : 0 < δ) :
    PolarizedPartitionArrow α β γ δ χ ↔ ∀ c : α.ToType → β.ToType → χ.ord.ToType,
      ∃ (i : χ.ord.ToType) (A : Set α.ToType) (B : Set β.ToType),
        typeLT A = γ ∧ typeLT B = δ ∧ Function.uncurry c '' (A ×ˢ B) = {i} := by
  rw [polarizedPartitionArrow_iff_image2 hγ hδ]
  refine forall_congr' fun c ↦ exists_congr fun i ↦ exists_congr fun A ↦ exists_congr fun B ↦ ?_
  rw [Set.image_uncurry_prod]

/-- Left source monotonicity for `Ordinal.PolarizedPartitionArrow`. -/
theorem PolarizedPartitionArrow.mono_left (h : PolarizedPartitionArrow α β γ δ χ) (hα : α ≤ α') :
    PolarizedPartitionArrow α' β γ δ χ := by
  intro c; let e := toTypeOrderEmbedding hα
  obtain ⟨i, A, B, hA, hB, hc⟩ := h fun a b ↦ c (e a) b
  refine ⟨i, e '' A, B, (typeLT_image_orderEmbedding e A).trans hA, hB, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ b hb; exact hc a ha b hb

/-- Right source monotonicity for `Ordinal.PolarizedPartitionArrow`. -/
theorem PolarizedPartitionArrow.mono_right (h : PolarizedPartitionArrow α β γ δ χ) (hβ : β ≤ β') :
    PolarizedPartitionArrow α β' γ δ χ := (h.symm.mono_left hβ).symm

/-- Left target antitonicity for `Ordinal.PolarizedPartitionArrow`. -/
theorem PolarizedPartitionArrow.anti_target_left (h : PolarizedPartitionArrow α β γ δ χ)
    (hγ : γ' ≤ γ) : PolarizedPartitionArrow α β γ' δ χ := by
  rw [polarizedPartitionArrow_iff_le]
  exact fun c ↦ let ⟨i, A, B, hA, hB, hc⟩ := h c; ⟨i, A, B, hγ.trans_eq hA.symm, hB.ge, hc⟩

/-- Right target antitonicity for `Ordinal.PolarizedPartitionArrow`. -/
theorem PolarizedPartitionArrow.anti_target_right (h : PolarizedPartitionArrow α β γ δ χ)
    (hδ : δ' ≤ δ) : PolarizedPartitionArrow α β γ δ' χ := (h.symm.anti_target_left hδ).symm

/-- Color-count antitonicity for `Ordinal.PolarizedPartitionArrow` when `0 < χ'` and `χ' ≤ χ`. -/
theorem PolarizedPartitionArrow.anti_colors (h : PolarizedPartitionArrow α β γ δ χ)
    (hχ' : 0 < χ') (hle : χ' ≤ χ) : PolarizedPartitionArrow α β γ δ χ' := by
  obtain ⟨i₀⟩ := Cardinal.nonempty_ord_toType hχ'.ne'
  let emb := toTypeOrderEmbedding (Cardinal.ord_le_ord.mpr hle)
  intro c; obtain ⟨_, A, B, hA, hB, hc⟩ := h fun a b ↦ emb (c a b)
  by_cases hne : A.Nonempty ∧ B.Nonempty
  · obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := hne
    exact ⟨c a₀ b₀, A, B, hA, hB, fun a ha b hb ↦
      emb.injective ((hc a ha b hb).trans (hc a₀ ha₀ b₀ hb₀).symm)⟩
  · exact ⟨i₀, A, B, hA, hB, fun a ha b hb ↦ False.elim (hne ⟨⟨a, ha⟩, ⟨b, hb⟩⟩)⟩

/-- Color-count antitonicity for `Ordinal.PolarizedPartitionArrow` under `0 < α` and `0 < β`. -/
theorem PolarizedPartitionArrow.anti_colors_of_pos (h : PolarizedPartitionArrow α β γ δ χ)
    (hα : 0 < α) (hβ : 0 < β) (hle : χ' ≤ χ) : PolarizedPartitionArrow α β γ δ χ' :=
  (eq_or_lt_of_le (zero_le : 0 ≤ χ')).elim
    (fun h0 ↦ h0 ▸ polarizedPartitionArrow_zero_colors hα hβ γ δ) fun hpos ↦ h.anti_colors hpos hle

/-- Left source monotonicity for `Ordinal.PolarizedPartitionArrowLt`. -/
theorem PolarizedPartitionArrowLt.mono_left (h : PolarizedPartitionArrowLt α β γ δ κ)
    (hα : α ≤ α') : PolarizedPartitionArrowLt α' β γ δ κ := fun _ h₀ hlt ↦ (h h₀ hlt).mono_left hα

/-- Right source monotonicity for `Ordinal.PolarizedPartitionArrowLt`. -/
theorem PolarizedPartitionArrowLt.mono_right (h : PolarizedPartitionArrowLt α β γ δ κ)
    (hβ : β ≤ β') : PolarizedPartitionArrowLt α β' γ δ κ := fun _ h₀ hlt ↦ (h h₀ hlt).mono_right hβ

/-- Left target antitonicity for `Ordinal.PolarizedPartitionArrowLt`. -/
theorem PolarizedPartitionArrowLt.anti_target_left (h : PolarizedPartitionArrowLt α β γ δ κ)
    (hγ : γ' ≤ γ) : PolarizedPartitionArrowLt α β γ' δ κ :=
  fun _ h₀ hlt ↦ (h h₀ hlt).anti_target_left hγ

/-- Right target antitonicity for `Ordinal.PolarizedPartitionArrowLt`. -/
theorem PolarizedPartitionArrowLt.anti_target_right (h : PolarizedPartitionArrowLt α β γ δ κ)
    (hδ : δ' ≤ δ) : PolarizedPartitionArrowLt α β γ δ' κ :=
  fun _ h₀ hlt ↦ (h h₀ hlt).anti_target_right hδ

/-- Color-bound antitonicity for `Ordinal.PolarizedPartitionArrowLt`. -/
theorem PolarizedPartitionArrowLt.anti_colors (h : PolarizedPartitionArrowLt α β γ δ κ)
    (hle : κ' ≤ κ) : PolarizedPartitionArrowLt α β γ δ κ' := fun _ h₀ hlt ↦ h h₀ (hlt.trans_le hle)

/-- Left source monotonicity for `Ordinal.PolarizedFilterArrow`. -/
theorem PolarizedFilterArrow.mono_left {X : Type u} {F : Filter X}
    (h : PolarizedFilterArrow α F τ χ) (hα : α ≤ α') : PolarizedFilterArrow α' F τ χ := fun c ↦
  let e := toTypeOrderEmbedding hα
  let ⟨i, A, B, hA, hB, hc⟩ := h fun a b ↦ c (e a) b
  ⟨i, e '' A, B, (typeLT_image_orderEmbedding e A).trans hA, hB,
    by rintro _ ⟨a, ha, rfl⟩ b hb; exact hc a ha b hb⟩

/-- Filter antitonicity (`G ≤ F` means `F ⊆ G` on sets) for `Ordinal.PolarizedFilterArrow`. -/
theorem PolarizedFilterArrow.anti_filter {X : Type u} {F G : Filter X}
    (h : PolarizedFilterArrow α F τ χ) (hGF : G ≤ F) : PolarizedFilterArrow α G τ χ :=
  fun c ↦ let ⟨i, A, B, hA, hB, hc⟩ := h c; ⟨i, A, B, hA, hGF hB, hc⟩

/-- Degenerate left base case `γ = 0`: if `δ ≤ β` and `0 < χ`, then
`PolarizedPartitionArrow α β 0 δ χ` holds. -/
theorem polarizedPartitionArrow_zero_left (hδ : δ ≤ β) (hχ : 0 < χ) :
    PolarizedPartitionArrow α β 0 δ χ := by
  obtain ⟨i₀⟩ := Cardinal.nonempty_ord_toType hχ.ne'
  obtain ⟨B, -, hB⟩ := exists_subset_typeLT_eq_of_le (H := (Set.univ : Set β.ToType)) (β := δ)
    (by rw [typeLT_univ, type_toType]; exact hδ)
  exact fun _ ↦ ⟨i₀, ∅, B, by simp, hB, fun _ ha ↦ False.elim ha⟩

/-- Degenerate right base case `δ = 0`. -/
theorem polarizedPartitionArrow_zero_right (hγ : γ ≤ α) (hχ : 0 < χ) :
    PolarizedPartitionArrow α β γ 0 χ := (polarizedPartitionArrow_zero_left hγ hχ).symm

/-- Singleton-row base case on a regular initial ordinal `κ.ord` via infinite pigeonhole. -/
theorem polarizedPartitionArrow_one_left_ord (hκ : κ.IsRegular) (hα : 0 < α) (hχ : 0 < χ)
    (hχκ : χ < κ) : PolarizedPartitionArrow α κ.ord 1 κ.ord χ := by
  have _ : Nonempty χ.ord.ToType := Cardinal.nonempty_ord_toType hχ.ne'
  obtain ⟨a₀⟩ := nonempty_toType_iff.mpr hα.ne'; intro c
  obtain ⟨i, hi⟩ := Cardinal.infinite_pigeonhole (c a₀)
    (by rw [Cardinal.mk_ord_toType]; exact hκ.aleph0_le)
    (by rw [Cardinal.mk_ord_toType, Cardinal.mk_ord_toType, hκ.cof_ord]; exact hχκ)
  rw [Cardinal.mk_ord_toType] at hi
  refine ⟨i, {a₀}, c a₀ ⁻¹' {i}, type_eq_one_of_unique _, typeLT_eq_ord_iff_mk_eq.mpr hi, ?_⟩
  rintro a ha b hb; rw [Set.mem_singleton_iff.mp ha]; exact Set.mem_singleton_iff.mp hb

/-- Bounded-color singleton-row base case on a regular initial ordinal `κ.ord`. -/
theorem polarizedPartitionArrowLt_one_left_ord (hκ : κ.IsRegular) (hα : 0 < α) :
    PolarizedPartitionArrowLt α κ.ord 1 κ.ord κ :=
  fun _ h₀ hlt ↦ polarizedPartitionArrow_one_left_ord hκ hα h₀ hlt

/-- Positive witness: $\binom{\omega}{\omega} \longrightarrow \binom{1}{\omega}^{1,1}_2$. -/
theorem polarizedPartitionArrow_omega0_one_two :
    PolarizedPartitionArrow (ω : Ordinal.{u}) (ω : Ordinal.{u}) 1 (ω : Ordinal.{u}) 2 := by
  simpa only [Cardinal.ord_aleph0] using polarizedPartitionArrow_one_left_ord
    Cardinal.isRegular_aleph0 omega0_pos zero_lt_two (Cardinal.ofNat_lt_aleph0 (n := 2))

/-- Finite-row positive theorem on $\omega$: for every $m, k \in \mathbb{N}$ with $0 < k$,
$\binom{\omega}{\omega} \longrightarrow \binom{m}{\omega}^{1,1}_k$. -/
theorem polarizedPartitionArrow_omega0_nat (m : ℕ) {k : ℕ} (hk : 0 < k) :
    PolarizedPartitionArrow (ω : Ordinal.{u}) (ω : Ordinal.{u}) (m : Ordinal.{u})
      (ω : Ordinal.{u}) (k : Cardinal.{u}) := by
  rcases eq_or_ne m 0 with rfl | _
  · exact polarizedPartitionArrow_zero_left le_rfl (Nat.cast_pos.mpr hk)
  · have hω : typeLT (ULift.{u} ℕ) = (ω : Ordinal.{u}) := by
      rw [type_lt_ulift, type_nat_lt, lift_omega0]
    rw [polarizedPartitionArrow_iff_wellOrder hω hω (show #(ULift.{u} (Fin k)) = k by simp)]
    intro c
    let F : Finset (ULift.{u} ℕ) := (Finset.range (k * m)).map ⟨ULift.up, ULift.up_injective⟩
    let prof : ULift.{u} ℕ → (F → ULift.{u} (Fin k)) := fun b a ↦ c a.1 b
    have hP_lt : #(F → ULift.{u} (Fin k)) < ℵ₀ := Cardinal.lt_aleph0_iff_finite.mpr inferInstance
    obtain ⟨p, hp⟩ := Cardinal.infinite_pigeonhole prof (by simp)
      (by rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0,
          Cardinal.isRegular_aleph0.cof_ord]; exact hP_lt)
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0] at hp
    have : Nonempty (ULift.{u} (Fin k)) := ⟨⟨⟨0, hk⟩⟩⟩
    obtain ⟨i, hi_card⟩ := Fintype.exists_le_card_fiber_of_mul_le_card p (n := m) (by simp [F])
    classical
    let A₀ : Finset (ULift.{u} ℕ) :=
      (Finset.univ.filter fun a : F ↦ p a = i).map ⟨Subtype.val, Subtype.val_injective⟩
    have hA₀_tp : (m : Ordinal.{u}) ≤ typeLT (A₀ : Set (ULift.{u} ℕ)) := by
      rw [typeLT_coe_finset]; exact Nat.cast_le.mpr (by simpa [A₀] using hi_card)
    obtain ⟨A, hAA₀, hA_tp⟩ := exists_subset_typeLT_eq_of_le hA₀_tp
    have hB_tp : typeLT (prof ⁻¹' {p}) = (ω : Ordinal.{u}) := by
      refine le_antisymm ((type_set_le _).trans_eq hω) ?_
      by_contra! hlt; obtain ⟨r, hr⟩ := lt_omega0.mp hlt
      have hfin : Finite (prof ⁻¹' {p}) := by
        rw [← Cardinal.lt_aleph0_iff_finite, ← card_type (α := prof ⁻¹' {p}) (r := (· < ·)),
          show type (α := prof ⁻¹' {p}) (· < ·) = typeLT (prof ⁻¹' {p}) from rfl, hr, card_nat]
        exact Cardinal.natCast_lt_aleph0
      exact (Cardinal.lt_aleph0_iff_finite.mpr hfin).ne hp
    refine ⟨i, A, prof ⁻¹' {p}, hA_tp, hB_tp, fun a ha b hb ↦ ?_⟩
    obtain ⟨aF, haF, rfl⟩ := Finset.mem_map.mp (hAA₀ ha)
    exact (congrFun (Set.mem_singleton_iff.mp hb) aF).trans (Finset.mem_filter.mp haF).2

/-- Left order-type obstruction: if `0 < χ` and `α < γ`, then
`¬ PolarizedPartitionArrow α β γ δ χ`. -/
theorem not_polarizedPartitionArrow_of_lt_left (hχ : 0 < χ) (hαγ : α < γ) :
    ¬ PolarizedPartitionArrow α β γ δ χ := by
  obtain ⟨i₀⟩ := Cardinal.nonempty_ord_toType hχ.ne'
  intro h; obtain ⟨_, A, _, hA, -, -⟩ := h fun _ _ ↦ i₀
  exact hαγ.not_ge (hA ▸ typeLT_le_of_subset_toType A)

/-- Successor order-type obstruction: for `0 < χ`, `¬ PolarizedPartitionArrow α β (α + 1) δ χ`. -/
theorem not_polarizedPartitionArrow_add_one_left (hχ : 0 < χ) :
    ¬ PolarizedPartitionArrow α β (α + 1) δ χ :=
  not_polarizedPartitionArrow_of_lt_left hχ (lt_add_one α)

/-- Right order-type obstruction: if `0 < χ` and `β < δ`, then
`¬ PolarizedPartitionArrow α β γ δ χ`. -/
theorem not_polarizedPartitionArrow_of_lt_right (hχ : 0 < χ) (hβδ : β < δ) :
    ¬ PolarizedPartitionArrow α β γ δ χ :=
  fun h ↦ not_polarizedPartitionArrow_of_lt_left hχ hβδ h.symm

/-- Negative witness with countably many colors:
$\binom{\omega}{\omega} \not\longrightarrow \binom{2}{\omega}^{1,1}_{\aleph_0}$. -/
theorem not_polarizedPartitionArrow_omega0_aleph0 :
    ¬ PolarizedPartitionArrow (ω : Ordinal.{u}) (ω : Ordinal.{u}) 2 (ω : Ordinal.{u}) ℵ₀ := by
  let emb := toTypeOrderEmbedding (Cardinal.ord_aleph0.{u}.symm.le)
  intro h; obtain ⟨_, A, B, hA, hB, hc⟩ := h fun _ b ↦ emb b
  obtain ⟨a₀, ha₀, _, _, _⟩ := exists_lt_of_typeLT_eq_two hA
  have hB_sub : B.Subsingleton := fun b₁ hb₁ b₂ hb₂ ↦
    emb.injective ((hc a₀ ha₀ b₁ hb₁).trans (hc a₀ ha₀ b₂ hb₂).symm)
  rcases hB_sub.eq_empty_or_singleton with rfl | ⟨b₀, rfl⟩
  · have h0 : typeLT (∅ : Set (ω : Ordinal.{u}).ToType) = 0 := by simp
    exact omega0_pos.{u}.ne (h0.symm.trans hB)
  · have h1 : typeLT ({b₀} : Set (ω : Ordinal.{u}).ToType) = 1 := type_eq_one_of_unique _
    exact one_lt_omega0.{u}.ne (h1.symm.trans hB)

end PolarizedArrows

end Ordinal

namespace Cardinal

section CardinalPolarizedArrows

variable {μ μ' ν ν' lam κ θ : Cardinal.{u}} {γ γ' δ δ' τ : Ordinal.{u}} {χ χ' κ' : Cardinal.{u}}

/-- The cardinal polarized partition relation $\binom{\mu}{\nu} \longrightarrow
\binom{\gamma}{\delta}^{1,1}_\chi$ (`Ordinal.PolarizedPartitionArrow μ.ord ν.ord γ δ χ`). -/
def PolarizedPartitionArrow (μ ν : Cardinal.{u}) (γ δ : Ordinal.{u}) (χ : Cardinal.{u}) : Prop :=
  Ordinal.PolarizedPartitionArrow μ.ord ν.ord γ δ χ

theorem polarizedPartitionArrow_def (μ ν : Cardinal.{u}) (γ δ : Ordinal.{u}) (χ : Cardinal.{u}) :
    PolarizedPartitionArrow μ ν γ δ χ = Ordinal.PolarizedPartitionArrow μ.ord ν.ord γ δ χ := rfl

@[simp, grind =] theorem polarizedPartitionArrow_iff : PolarizedPartitionArrow μ ν γ δ χ ↔
    ∀ c : μ.ord.ToType → ν.ord.ToType → χ.ord.ToType, ∃ (i : χ.ord.ToType) (A : Set μ.ord.ToType)
      (B : Set ν.ord.ToType), typeLT A = γ ∧ typeLT B = δ ∧ ∀ a ∈ A, ∀ b ∈ B, c a b = i := Iff.rfl

/-- The `< κ`-color cardinal polarized partition relation
$\binom{\mu}{\nu} \longrightarrow \binom{\gamma}{\delta}^{1,1}_{<\kappa}$. -/
def PolarizedPartitionArrowLt (μ ν : Cardinal.{u}) (γ δ : Ordinal.{u}) (κ : Cardinal.{u}) : Prop :=
  Ordinal.PolarizedPartitionArrowLt μ.ord ν.ord γ δ κ

theorem polarizedPartitionArrowLt_def (μ ν : Cardinal.{u}) (γ δ : Ordinal.{u}) (κ : Cardinal.{u}) :
    PolarizedPartitionArrowLt μ ν γ δ κ = Ordinal.PolarizedPartitionArrowLt μ.ord ν.ord γ δ κ := rfl

@[grind =] theorem polarizedPartitionArrowLt_iff : PolarizedPartitionArrowLt μ ν γ δ κ ↔
    ∀ ⦃χ : Cardinal.{u}⦄, 0 < χ → χ < κ → PolarizedPartitionArrow μ ν γ δ χ := Iff.rfl

/-- Stationary-target polarized partition relation on `(lam, κ)`. -/
def PolarizedStationaryArrow (lam κ : Cardinal.{u}) (τ : Ordinal.{u}) (χ : Cardinal.{u}) : Prop :=
  ∀ c : lam.ord.ToType → κ.ord.ToType → χ.ord.ToType, ∃ (i : χ.ord.ToType)
    (A : Set lam.ord.ToType) (B : Set κ.ord.ToType),
    typeLT A = τ ∧ IsStationary B ∧ ∀ a ∈ A, ∀ b ∈ B, c a b = i

theorem polarizedStationaryArrow_def (lam κ : Cardinal.{u}) (τ : Ordinal.{u}) (χ : Cardinal.{u}) :
    PolarizedStationaryArrow lam κ τ χ = (∀ c : lam.ord.ToType → κ.ord.ToType → χ.ord.ToType,
      ∃ (i : χ.ord.ToType) (A : Set lam.ord.ToType) (B : Set κ.ord.ToType),
        typeLT A = τ ∧ IsStationary B ∧ ∀ a ∈ A, ∀ b ∈ B, c a b = i) := rfl

@[simp, grind =] theorem polarizedStationaryArrow_iff : PolarizedStationaryArrow lam κ τ χ ↔
    ∀ c : lam.ord.ToType → κ.ord.ToType → χ.ord.ToType, ∃ (i : χ.ord.ToType)
      (A : Set lam.ord.ToType) (B : Set κ.ord.ToType),
      typeLT A = τ ∧ IsStationary B ∧ ∀ a ∈ A, ∀ b ∈ B, c a b = i := Iff.rfl

/-- Bounded-color stationary-target polarized partition relation on `(lam, κ)`. -/
def PolarizedStationaryArrowLt (lam κ : Cardinal.{u}) (τ : Ordinal.{u}) (θ : Cardinal.{u}) : Prop :=
  ∀ ⦃χ : Cardinal.{u}⦄, 0 < χ → χ < θ → PolarizedStationaryArrow lam κ τ χ

theorem polarizedStationaryArrowLt_def (lam κ : Cardinal.{u}) (τ : Ordinal.{u})
    (θ : Cardinal.{u}) : PolarizedStationaryArrowLt lam κ τ θ =
      (∀ ⦃χ : Cardinal.{u}⦄, 0 < χ → χ < θ → PolarizedStationaryArrow lam κ τ χ) := rfl

@[grind =] theorem polarizedStationaryArrowLt_iff : PolarizedStationaryArrowLt lam κ τ θ ↔
    ∀ ⦃χ : Cardinal.{u}⦄, 0 < χ → χ < θ → PolarizedStationaryArrow lam κ τ χ := Iff.rfl

/-- Transpose symmetry for `Cardinal.PolarizedPartitionArrow`. -/
theorem PolarizedPartitionArrow.symm (h : PolarizedPartitionArrow μ ν γ δ χ) :
    PolarizedPartitionArrow ν μ δ γ χ := Ordinal.PolarizedPartitionArrow.symm h

/-- Left source monotonicity for `Cardinal.PolarizedPartitionArrow`. -/
theorem PolarizedPartitionArrow.mono_left (h : PolarizedPartitionArrow μ ν γ δ χ) (hμ : μ ≤ μ') :
    PolarizedPartitionArrow μ' ν γ δ χ :=
  Ordinal.PolarizedPartitionArrow.mono_left h (ord_le_ord.mpr hμ)

/-- Right source monotonicity for `Cardinal.PolarizedPartitionArrow`. -/
theorem PolarizedPartitionArrow.mono_right (h : PolarizedPartitionArrow μ ν γ δ χ) (hν : ν ≤ ν') :
    PolarizedPartitionArrow μ ν' γ δ χ :=
  Ordinal.PolarizedPartitionArrow.mono_right h (ord_le_ord.mpr hν)

/-- Left target antitonicity for `Cardinal.PolarizedPartitionArrow`. -/
theorem PolarizedPartitionArrow.anti_target_left (h : PolarizedPartitionArrow μ ν γ δ χ)
    (hγ : γ' ≤ γ) : PolarizedPartitionArrow μ ν γ' δ χ :=
  Ordinal.PolarizedPartitionArrow.anti_target_left h hγ

/-- Right target antitonicity for `Cardinal.PolarizedPartitionArrow`. -/
theorem PolarizedPartitionArrow.anti_target_right (h : PolarizedPartitionArrow μ ν γ δ χ)
    (hδ : δ' ≤ δ) : PolarizedPartitionArrow μ ν γ δ' χ :=
  Ordinal.PolarizedPartitionArrow.anti_target_right h hδ

/-- Color-count antitonicity for `Cardinal.PolarizedPartitionArrow`. -/
theorem PolarizedPartitionArrow.anti_colors (h : PolarizedPartitionArrow μ ν γ δ χ) (hχ' : 0 < χ')
    (hle : χ' ≤ χ) : PolarizedPartitionArrow μ ν γ δ χ' :=
  Ordinal.PolarizedPartitionArrow.anti_colors h hχ' hle

/-- Left source monotonicity for `Cardinal.PolarizedPartitionArrowLt`. -/
theorem PolarizedPartitionArrowLt.mono_left (h : PolarizedPartitionArrowLt μ ν γ δ κ)
    (hμ : μ ≤ μ') : PolarizedPartitionArrowLt μ' ν γ δ κ :=
  Ordinal.PolarizedPartitionArrowLt.mono_left h (ord_le_ord.mpr hμ)

/-- Left target antitonicity for `Cardinal.PolarizedPartitionArrowLt`. -/
theorem PolarizedPartitionArrowLt.anti_target_left (h : PolarizedPartitionArrowLt μ ν γ δ κ)
    (hγ : γ' ≤ γ) : PolarizedPartitionArrowLt μ ν γ' δ κ :=
  Ordinal.PolarizedPartitionArrowLt.anti_target_left h hγ

/-- Color-bound antitonicity for `Cardinal.PolarizedPartitionArrowLt`. -/
theorem PolarizedPartitionArrowLt.anti_colors (h : PolarizedPartitionArrowLt μ ν γ δ κ)
    (hle : κ' ≤ κ) : PolarizedPartitionArrowLt μ ν γ δ κ' :=
  Ordinal.PolarizedPartitionArrowLt.anti_colors h hle

end CardinalPolarizedArrows

end Cardinal

/-! ### 2. Almost-Disjoint Functions and Negative Polarized Relations -/

namespace Function

section AlmostDisjoint

variable {X : Type u} {Y : Type v} {κ κ' : Cardinal.{u}} {f g : X → Y}

/-- Two functions `f g : X → Y` are *`κ`-almost disjoint* if `#{x : X | f x = g x} < κ`. -/
def AreAlmostDisjoint {X : Type u} {Y : Type v} (κ : Cardinal.{u}) (f g : X → Y) : Prop :=
  #{x : X | f x = g x} < κ

theorem areAlmostDisjoint_def (κ : Cardinal.{u}) (f g : X → Y) :
    AreAlmostDisjoint κ f g = (#{x : X | f x = g x} < κ) := rfl

@[simp, grind =] theorem areAlmostDisjoint_iff :
    AreAlmostDisjoint κ f g ↔ #{x : X | f x = g x} < κ := Iff.rfl

/-- Symmetry of `Function.AreAlmostDisjoint`. -/
theorem AreAlmostDisjoint.symm (h : AreAlmostDisjoint κ f g) : AreAlmostDisjoint κ g f := by
  have heq : {x : X | g x = f x} = {x : X | f x = g x} := by ext x; exact eq_comm
  rwa [areAlmostDisjoint_iff, heq]

/-- Symmetry equivalence for `Function.AreAlmostDisjoint`. -/
theorem areAlmostDisjoint_comm : AreAlmostDisjoint κ f g ↔ AreAlmostDisjoint κ g f :=
  ⟨AreAlmostDisjoint.symm, AreAlmostDisjoint.symm⟩

/-- Monotonicity of `Function.AreAlmostDisjoint` in the cardinal threshold `κ`. -/
theorem AreAlmostDisjoint.mono_card (h : AreAlmostDisjoint κ f g) (hle : κ ≤ κ') :
    AreAlmostDisjoint κ' f g := h.trans_le hle

/-- At `ℵ₁`, `AreAlmostDisjoint ℵ₁ f g` is equivalent to `#{x : X | f x = g x} ≤ ℵ₀`. -/
theorem areAlmostDisjoint_aleph_one_iff :
    AreAlmostDisjoint ℵ₁ f g ↔ #{x : X | f x = g x} ≤ ℵ₀ := by
  rw [areAlmostDisjoint_iff, ← Cardinal.succ_aleph0, Order.lt_succ_iff]

/-- Positive witness on `ℕ → ℕ`: `id` and `Nat.succ` are `1`-almost disjoint. -/
theorem areAlmostDisjoint_id_succ_nat : AreAlmostDisjoint 1 (id : ℕ → ℕ) Nat.succ := by
  rw [areAlmostDisjoint_iff]
  have hemp : {n : ℕ | (id : ℕ → ℕ) n = Nat.succ n} = ∅ := by ext n; simp
  rw [hemp]; simp

/-- Negative witness on `ℕ → ℕ`: `id` is not `ℵ₀`-almost disjoint from itself. -/
theorem not_areAlmostDisjoint_self_nat : ¬ AreAlmostDisjoint ℵ₀ (id : ℕ → ℕ) id := by
  rw [areAlmostDisjoint_iff]
  have huniv : {n : ℕ | (id : ℕ → ℕ) n = id n} = Set.univ := Set.eq_univ_of_forall fun _ ↦ rfl
  rw [huniv, Cardinal.mk_univ, Cardinal.mk_nat]; exact lt_irrefl ℵ₀

end AlmostDisjoint

end Function

namespace Ordinal

/-- **Almost-Disjoint Function Obstruction**: if there exists a family
`f : α.ToType → κ.ord.ToType → χ.ord.ToType` of pairwise `κ`-almost disjoint functions, then
`¬ Ordinal.PolarizedPartitionArrow α κ.ord 2 κ.ord χ`. -/
theorem not_polarizedPartitionArrow_two_of_areAlmostDisjoint {α : Ordinal.{u}}
    {κ χ : Cardinal.{u}} {f : α.ToType → κ.ord.ToType → χ.ord.ToType}
    (hf : ∀ x y : α.ToType, x ≠ y → Function.AreAlmostDisjoint κ (f x) (f y)) :
    ¬ PolarizedPartitionArrow α κ.ord 2 κ.ord χ := by
  intro h; obtain ⟨_, A, B, hA, hB, hc⟩ := h f
  obtain ⟨x, hxA, y, hyA, hxy⟩ := exists_lt_of_typeLT_eq_two hA
  have hsub : B ⊆ {b : κ.ord.ToType | f x b = f y b} := fun b hb ↦
    (hc x hxA b hb).trans (hc y hyA b hb).symm
  exact (hf x y hxy.ne).not_ge
    ((typeLT_eq_ord_iff_mk_eq.mp hB).symm.trans_le (Cardinal.mk_le_mk_of_subset hsub))

end Ordinal

namespace Cardinal

/-- **Almost-Disjoint Function Obstruction** (cardinal form). -/
theorem not_polarizedPartitionArrow_two_of_areAlmostDisjoint {μ κ χ : Cardinal.{u}}
    {f : μ.ord.ToType → κ.ord.ToType → χ.ord.ToType}
    (hf : ∀ x y : μ.ord.ToType, x ≠ y → Function.AreAlmostDisjoint κ (f x) (f y)) :
    ¬ PolarizedPartitionArrow μ κ 2 κ.ord χ :=
  Ordinal.not_polarizedPartitionArrow_two_of_areAlmostDisjoint hf

/-- Specialization of the almost-disjoint function obstruction to `(ℵ_ 2, ℵ₁, ℵ₀)`. -/
theorem not_polarizedPartitionArrow_aleph_two_aleph_one_of_areAlmostDisjoint
    {f : (ℵ_ 2 : Cardinal.{u}).ord.ToType → (ℵ₁ : Cardinal.{u}).ord.ToType →
        (ℵ₀ : Cardinal.{u}).ord.ToType}
    (hf : ∀ x y, x ≠ y → Function.AreAlmostDisjoint ℵ₁ (f x) (f y)) :
    ¬ PolarizedPartitionArrow (ℵ_ 2) ℵ₁ 2 (ℵ₁ : Cardinal.{u}).ord ℵ₀ :=
  not_polarizedPartitionArrow_two_of_areAlmostDisjoint hf

/-- Specialization to `(ℵ_ 2, ℵ₁, ℵ₀)` under countable coincidence `#{b | f x b = f y b} ≤ ℵ₀`. -/
theorem not_polarizedPartitionArrow_aleph_two_aleph_one_of_coincidence_le_aleph0
    (h : ∃ f : (ℵ_ 2 : Cardinal.{u}).ord.ToType → (ℵ₁ : Cardinal.{u}).ord.ToType →
        (ℵ₀ : Cardinal.{u}).ord.ToType,
      ∀ x y, x ≠ y → #{b : (ℵ₁ : Cardinal.{u}).ord.ToType | f x b = f y b} ≤ ℵ₀) :
    ¬ PolarizedPartitionArrow (ℵ_ 2) ℵ₁ 2 (ℵ₁ : Cardinal.{u}).ord ℵ₀ :=
  let ⟨_, hf⟩ := h
  not_polarizedPartitionArrow_aleph_two_aleph_one_of_areAlmostDisjoint
    fun x y hxy ↦ Function.areAlmostDisjoint_aleph_one_iff.mpr (hf x y hxy)

/-! ### 3. Baumgartner's Finite Stepping-Up Theorem -/

section BaumgartnerSteppingUp

attribute [local instance]
  WellFoundedLT.toOrderBot WellFoundedLT.conditionallyCompleteLinearOrderBot

private lemma exists_monochromatic_ord_of_mk_ge {X : Type u} {κ χ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hχ₀ : 0 < χ) (hχκ : χ < κ) (c : X → κ.ord.ToType → χ.ord.ToType)
    {A : Set X} (hA : A.Nonempty)
    (hge : κ ≤ #{β : κ.ord.ToType | ∃ i : χ.ord.ToType, ∀ a ∈ A, c a β = i}) :
    ∃ (i : χ.ord.ToType) (B : Set κ.ord.ToType),
      typeLT B = κ.ord ∧ ∀ a ∈ A, ∀ b ∈ B, c a b = i := by
  let E : Set κ.ord.ToType := {β | ∃ i : χ.ord.ToType, ∀ a ∈ A, c a β = i}
  have heq_mk : #E = κ := le_antisymm ((Cardinal.mk_set_le _).trans_eq (mk_ord_toType κ)) hge
  obtain ⟨a₀, ha₀⟩ := hA
  let φ : E → χ.ord.ToType := fun β ↦ c a₀ β.1
  have _ : Nonempty χ.ord.ToType := Cardinal.nonempty_ord_toType hχ₀.ne'
  obtain ⟨i, hi⟩ := Cardinal.infinite_pigeonhole φ (heq_mk.symm ▸ hκ.aleph0_le)
    (by rw [mk_ord_toType, heq_mk, hκ.cof_ord]; exact hχκ)
  let B : Set κ.ord.ToType := Subtype.val '' (φ ⁻¹' {i})
  have hB_mk : #B = κ := by rw [Cardinal.mk_image_eq Subtype.val_injective, hi, heq_mk]
  refine ⟨i, B, Ordinal.typeLT_eq_ord_iff_mk_eq.mpr hB_mk, fun a ha b hb ↦ ?_⟩
  obtain ⟨⟨β, i', hi'⟩, hφβ, rfl⟩ := hb
  exact ((hi' a₀ ha₀).symm.trans (Set.mem_singleton_iff.mp hφβ)) ▸ hi' a ha

private lemma exists_strict_upper_bound_of_mk_lt {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {ι : Type u} (hι : #ι < κ) (g : ι → κ.ord.ToType) :
    ∃ b : κ.ord.ToType, ∀ i : ι, g i < b := by
  have hncof : ¬ IsCofinal (Set.range g) := fun hcof ↦ by
    have hle := Order.cof_le hcof
    rw [Ordinal.cof_toType, hκ.cof_ord] at hle; exact (hle.trans mk_range_le).not_gt hι
  rw [IsCofinal] at hncof; push Not at hncof
  obtain ⟨b, hb⟩ := hncof; exact ⟨b, fun i ↦ hb (g i) (Set.mem_range_self i)⟩

private lemma exists_surj_onto_Iio_succ {κ : Cardinal.{u}} (ξ : (Order.succ κ).ord.ToType) :
    ∃ h : κ.ord.ToType → (Order.succ κ).ord.ToType, Set.Iio ξ ⊆ Set.range h := by
  have hcard : #(Set.Iio ξ) ≤ #κ.ord.ToType := by
    rw [mk_ord_toType, ← Order.lt_succ_iff]
    exact (Cardinal.mk_Iio_lt ξ (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
      (mk_ord_toType (Order.succ κ))
  obtain ⟨e⟩ := (Cardinal.le_def (Set.Iio ξ) κ.ord.ToType).mp hcard; classical
  refine ⟨fun β ↦ if hex : ∃ η : Set.Iio ξ, e η = β then hex.choose.1 else ξ, fun η hη ↦ ?_⟩
  have hex : ∃ η' : Set.Iio ξ, e η' = e ⟨η, hη⟩ := ⟨⟨η, hη⟩, rfl⟩
  refine ⟨e ⟨η, hη⟩, ?_⟩; simp only [hex, ↓reduceDIte]
  exact congrArg Subtype.val (e.injective hex.choose_spec)

private lemma mk_finsets_card_eq_subset_lt {X : Type u} {κ : Cardinal.{u}} (hωκ : ℵ₀ < κ)
    {M : Set X} (hM : #M < κ) (n : ℕ) : #{s : Finset X | s.card = n ∧ (s : Set X) ⊆ M} < κ := by
  let S := {s : Finset X | s.card = n ∧ (s : Set X) ⊆ M}
  let Φ : S → (ULift.{u} (Fin n) → M) := fun s i ↦
    let idx : Fin s.1.card := Fin.cast s.2.1.symm i.down
    ⟨(s.1.equivFin.symm idx).1, s.2.2 (s.1.equivFin.symm idx).2⟩
  have hΦ : Injective Φ := fun s₁ s₂ hEq ↦ Subtype.ext <| Finset.ext fun x ↦
    ⟨fun hx ↦ by
      let j : Fin n := Fin.cast s₁.2.1 (s₁.1.equivFin ⟨x, hx⟩)
      have hj₂ : (Φ s₂ ⟨j⟩).1 = x :=
        (congrArg Subtype.val (congrFun hEq ⟨j⟩)).symm.trans (by simp [Φ, j])
      exact hj₂ ▸ (s₂.1.equivFin.symm _).2,
     fun hx ↦ by
      let j : Fin n := Fin.cast s₂.2.1 (s₂.1.equivFin ⟨x, hx⟩)
      have hj₁ : (Φ s₁ ⟨j⟩).1 = x :=
        (congrArg Subtype.val (congrFun hEq ⟨j⟩)).trans (by simp [Φ, j])
      exact hj₁ ▸ (s₁.1.equivFin.symm _).2⟩
  calc #S ≤ #(ULift.{u} (Fin n) → M) := mk_le_of_injective hΦ
    _ = #M ^ (n : Cardinal.{u}) := by
        rw [mk_arrow, Cardinal.lift_id, mk_uLift, mk_fin, Cardinal.lift_natCast, Cardinal.lift_id]
    _ ≤ max #M ℵ₀ := power_nat_le_max
    _ < κ := max_lt hM hωκ

private lemma baumgartner_club_props {κ : Cardinal.{u}}
    [DecidableEq (Order.succ κ).ord.ToType] (hκ : κ.IsRegular) (hωκ : ℵ₀ < κ) {n : ℕ}
    (hn1 : 1 ≤ n) (ξ : (Order.succ κ).ord.ToType) (hξ : κ.ord.ToType → (Order.succ κ).ord.ToType)
    (τ : Finset (Order.succ κ).ord.ToType → κ.ord.ToType) :
    let C : Set κ.ord.ToType := {α | ∀ s : Finset (Order.succ κ).ord.ToType, s.card = n →
      (s : Set (Order.succ κ).ord.ToType) ⊆ hξ '' Set.Iio α → ξ ∉ s → τ (insert ξ s) < α}
    (∀ α : κ.ord.ToType, (C ∩ Set.Iic α).Nonempty) ∧ IsClub C := by
  have : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType hκ.ne_zero
  let C : Set κ.ord.ToType := {α | ∀ s : Finset (Order.succ κ).ord.ToType, s.card = n →
    (s : Set (Order.succ κ).ord.ToType) ⊆ hξ '' Set.Iio α → ξ ∉ s → τ (insert ξ s) < α}
  have hbot : (⊥ : κ.ord.ToType) ∈ C := fun s hs hsub _ ↦ by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (hn1.trans_eq hs.symm)
    obtain ⟨β, hβ, -⟩ := hsub hx; exact False.elim (not_lt_bot (Set.mem_Iio.mp hβ))
  have hclosed : DirSupClosed C := by
    rw [dirSupClosed_iff_of_linearOrder]; intro D hDC _ α hα s hs hsub hξs
    by_cases hαD : α ∈ D
    · exact hDC hαD s hs hsub hξs
    · have hex_d : ∀ x : s, ∃ d ∈ D, ∃ β < d, hξ β = x.1 := fun x ↦ by
        obtain ⟨β, hβα, hβx⟩ := hsub x.2
        have hex : ∃ d ∈ D, β < d := by by_contra! hall; exact hβα.not_ge (hα.2 hall)
        obtain ⟨d, hdD, hβd⟩ := hex; exact ⟨d, hdD, β, hβd, hβx⟩
      choose dOf hdD βOf hβd hβx using hex_d
      have hne_att : s.attach.Nonempty :=
        Finset.attach_nonempty_iff.mpr (Finset.card_pos.mp (hn1.trans_eq hs.symm))
      let img := s.attach.image dOf
      let dStar : κ.ord.ToType := img.max' (hne_att.image dOf)
      obtain ⟨x₀, -, hdStar_eq⟩ := Finset.mem_image.mp (img.max'_mem (hne_att.image dOf))
      have hdStarD : dStar ∈ D := by rw [show dStar = dOf x₀ from hdStar_eq.symm]; exact hdD x₀
      have hdStar_lt : dStar < α := lt_of_le_of_ne (hα.1 hdStarD) fun hEq ↦ hαD (hEq ▸ hdStarD)
      have hsub_star : (s : Set (Order.succ κ).ord.ToType) ⊆ hξ '' Set.Iio dStar := fun y hy ↦
        ⟨βOf ⟨y, hy⟩, (hβd ⟨y, hy⟩).trans_le (img.le_max' (dOf ⟨y, hy⟩)
          (Finset.mem_image_of_mem dOf (Finset.mem_attach s ⟨y, hy⟩))), hβx ⟨y, hy⟩⟩
      exact (hDC hdStarD s hs hsub_star hξs).trans hdStar_lt
  have hcof : IsCofinal C := by
    have : NoMaxOrder κ.ord.ToType := by
      rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
      exact (Cardinal.isSuccLimit_ord hκ.aleph0_le).isSuccPrelimit
    intro α₀
    have hstep : ∀ α : κ.ord.ToType, ∃ α' : κ.ord.ToType, α < α' ∧
        ∀ s : Finset (Order.succ κ).ord.ToType, s.card = n →
          (s : Set (Order.succ κ).ord.ToType) ⊆ hξ '' Set.Iio α → ξ ∉ s →
            τ (insert ξ s) < α' := fun α ↦ by
      have hM : #(hξ '' Set.Iio α) < κ := mk_image_le.trans_lt
        ((Cardinal.mk_Iio_lt α (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
          (mk_ord_toType κ))
      let S := {s : Finset (Order.succ κ).ord.ToType |
        s.card = n ∧ (s : Set _) ⊆ hξ '' Set.Iio α}
      obtain ⟨b₁, hb₁⟩ := exists_strict_upper_bound_of_mk_lt hκ
        (mk_finsets_card_eq_subset_lt hωκ hM n) (fun s : S ↦ τ (insert ξ s.1))
      obtain ⟨b₂, hb₂⟩ := exists_gt α
      exact ⟨max b₁ b₂, hb₂.trans_le (le_max_right b₁ b₂), fun s hs hsub _ ↦
        (hb₁ ⟨s, hs, hsub⟩).trans_le (le_max_left b₁ b₂)⟩
    choose step hstep_lt hstep_τ using hstep
    let seq : ℕ → κ.ord.ToType := fun k ↦ step^[k] α₀
    have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun k ↦ by
      change step^[k] α₀ < step^[k + 1] α₀
      rw [Function.iterate_succ_apply']; exact hstep_lt (seq k)
    have hbdd : BddAbove (Set.range seq) := BddAbove.of_not_isCofinal fun hcof_seq ↦ by
      have hle := Order.cof_le hcof_seq; rw [Ordinal.cof_toType, hκ.cof_ord] at hle
      have hseq_le : #(Set.range seq) ≤ ℵ₀ := by simpa using mk_range_le_lift (f := seq)
      exact hle.not_gt (hseq_le.trans_lt hωκ)
    let d : κ.ord.ToType := ⨆ k : ℕ, seq k
    have hlub : IsLUB (Set.range seq) d := isLUB_ciSup hbdd
    refine ⟨d, fun s hs hsub hξs ↦ ?_, hlub.1 ⟨0, rfl⟩⟩
    have hex_k : ∀ x : s, ∃ k : ℕ, ∃ β < seq k, hξ β = x.1 := fun x ↦ by
      obtain ⟨β, hβd, hβx⟩ := hsub x.2
      have hex : ∃ k : ℕ, β < seq k := by
        by_contra! hall; exact hβd.not_ge (hlub.2 (by rintro _ ⟨k, rfl⟩; exact hall k))
      obtain ⟨k, hk⟩ := hex; exact ⟨k, β, hk, hβx⟩
    choose kOf βOf hβk hβx using hex_k
    have hne_att : s.attach.Nonempty :=
      Finset.attach_nonempty_iff.mpr (Finset.card_pos.mp (hn1.trans_eq hs.symm))
    let K : ℕ := (s.attach.image kOf).max' (hne_att.image kOf)
    have hsub_K : (s : Set (Order.succ κ).ord.ToType) ⊆ hξ '' Set.Iio (seq K) := fun y hy ↦ by
      let y' : s := ⟨y, hy⟩
      have hkK : kOf y' ≤ K :=
        (s.attach.image kOf).le_max' (kOf y') (Finset.mem_image_of_mem kOf (Finset.mem_attach s y'))
      exact ⟨βOf y', (hβk y').trans_le (hseq_mono.monotone hkK), hβx y'⟩
    have hlt_K : τ (insert ξ s) < seq (K + 1) := by
      change τ (insert ξ s) < step^[K + 1] α₀
      rw [Function.iterate_succ_apply']; exact hstep_τ (seq K) s hs hsub_K hξs
    exact hlt_K.trans_le (hlub.1 ⟨K + 1, rfl⟩)
  exact ⟨fun _ ↦ ⟨⊥, hbot, Set.mem_Iic.mpr bot_le⟩, ⟨hclosed, hcof⟩⟩

/-- **Baumgartner's Finite Stepping-Up Theorem** (Baumgartner 1989): for every regular cardinal
$\kappa$, infinite color count $\aleph_0 \le \chi < \kappa$, and natural number $m \in \mathbb{N}$,
if $\binom{\kappa^+}{\kappa} \longrightarrow \binom{2}{\kappa}^{1,1}_\chi$ holds, then
$\binom{\kappa^+}{\kappa} \longrightarrow \binom{m}{\kappa}^{1,1}_\chi$ holds. -/
theorem polarizedPartitionArrow_nat_of_two {κ χ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hχ₀ : ℵ₀ ≤ χ) (hχκ : χ < κ)
    (h2 : PolarizedPartitionArrow (Order.succ κ) κ 2 κ.ord χ) (m : ℕ) :
    PolarizedPartitionArrow (Order.succ κ) κ (m : Ordinal.{u}) κ.ord χ := by
  have hωκ : ℵ₀ < κ := hχ₀.trans_lt hχκ
  have hχ_pos : 0 < χ := aleph0_pos.trans_le hχ₀
  have hsucc_pos : 0 < (Order.succ κ).ord := by
    rw [← Cardinal.ord_zero, ord_lt_ord]; exact hκ.pos.trans (Order.lt_succ κ)
  rcases m with _ | _ | n'
  · exact Ordinal.polarizedPartitionArrow_zero_left le_rfl hχ_pos
  · simpa using Ordinal.polarizedPartitionArrow_one_left_ord hκ hsucc_pos hχ_pos hχκ
  let n : ℕ := n' + 1; have hn1 : 1 ≤ n := Nat.succ_pos n'
  change PolarizedPartitionArrow (Order.succ κ) κ ((n + 1 : ℕ) : Ordinal.{u}) κ.ord χ
  by_contra hnot; rw [polarizedPartitionArrow_iff] at hnot; push Not at hnot
  obtain ⟨f, hf⟩ := hnot; classical
  have : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType hκ.ne_zero
  let Ω₁ := (Order.succ κ).ord.ToType; let Ω₀ := κ.ord.ToType; let Col := χ.ord.ToType
  let monoCols (z : Finset Ω₁) : Set Ω₀ := {β : Ω₀ | ∃ i : Col, ∀ ζ ∈ z, f ζ β = i}
  have hmono_lt : ∀ z : Finset Ω₁, z.card = n + 1 → #(monoCols z) < κ := fun z hz ↦ by
    by_contra! hge
    have hz_ne : (z : Set Ω₁).Nonempty :=
      Finset.coe_nonempty.mpr (Finset.card_pos.mp (Nat.succ_pos n |>.trans_eq hz.symm))
    obtain ⟨i, B, hB_tp, hc⟩ := exists_monochromatic_ord_of_mk_ge hκ hχ_pos hχκ f hz_ne hge
    have hz_tp : typeLT (z : Set Ω₁) = ((n + 1 : ℕ) : Ordinal.{u}) :=
      Ordinal.typeLT_coe_finset z ▸ congrArg Nat.cast hz
    obtain ⟨a, ha, b, hb, hne⟩ := hf i (z : Set Ω₁) B hz_tp hB_tp; exact hne (hc a ha b hb)
  have hex_τ : ∀ z : Finset Ω₁, ∃ b : Ω₀, z.card = n + 1 → ∀ β ≥ b, β ∉ monoCols z := fun z ↦ by
    by_cases hz : z.card = n + 1
    · obtain ⟨b, hb⟩ := exists_strict_upper_bound_of_mk_lt hκ (hmono_lt z hz)
        (fun β : monoCols z ↦ β.1)
      exact ⟨b, fun _ β hβ hmem ↦ (hb ⟨β, hmem⟩).not_ge hβ⟩
    · exact ⟨⊥, fun hc ↦ False.elim (hz hc)⟩
  choose τ hτ using hex_τ; choose hMap hhMap using fun ξ : Ω₁ ↦ exists_surj_onto_Iio_succ ξ
  let C (ξ : Ω₁) : Set Ω₀ := {α : Ω₀ | ∀ s : Finset Ω₁, s.card = n →
    (s : Set Ω₁) ⊆ hMap ξ '' Set.Iio α → ξ ∉ s → τ (insert ξ s) < α}
  have hC_props : ∀ ξ : Ω₁, (∀ α : Ω₀, (C ξ ∩ Set.Iic α).Nonempty) ∧ IsClub (C ξ) :=
    fun ξ ↦ baumgartner_club_props hκ hωκ hn1 ξ (hMap ξ) τ
  let δ (ξ : Ω₁) (α : Ω₀) : Ω₀ := sSup (C ξ ∩ Set.Iic α)
  have hδ_mem_le : ∀ (ξ : Ω₁) (α : Ω₀),
      δ ξ α ∈ C ξ ∧ δ ξ α ≤ α ∧ ∀ d ∈ C ξ, d ≤ α → d ≤ δ ξ α := fun ξ α ↦ by
    obtain ⟨hne_fn, hclub⟩ := hC_props ξ
    have hlub : IsLUB (C ξ ∩ Set.Iic α) (δ ξ α) := isLUB_csSup (hne_fn α) ⟨α, fun _ hx ↦ hx.2⟩
    exact ⟨hclub.isLUB_mem Set.inter_subset_left (hne_fn α) hlub,
      hlub.2 fun _ hx ↦ hx.2, fun d hdC hdα ↦ hlub.1 ⟨hdC, hdα⟩⟩
  let ySet (ξ : Ω₁) (α : Ω₀) : Set Ω₁ :=
    {η ∈ hMap ξ '' Set.Iio (δ ξ α) | η < ξ ∧ f η α = f ξ α}
  have hy_lt : ∀ (ξ : Ω₁) (α : Ω₀), #(ySet ξ α) < (n : Cardinal.{u}) := fun ξ α ↦ by
    by_contra! hge
    obtain ⟨emb⟩ := (Cardinal.le_def (ULift.{u} (Fin n)) (ySet ξ α)).mp
      (by rwa [mk_uLift, mk_fin, lift_natCast])
    let s : Finset Ω₁ := (Finset.univ : Finset (ULift.{u} (Fin n))).map
      ⟨fun i ↦ (emb i).1, Subtype.val_injective.comp emb.injective⟩
    have hs_card : s.card = n := by simp [s]
    have hs_sub_y : (s : Set Ω₁) ⊆ ySet ξ α := fun x hx ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx); exact (emb i).2
    have hξs : ξ ∉ s := fun hmem ↦ lt_irrefl ξ (hs_sub_y hmem).2.1
    have hins_card : (insert ξ s).card = n + 1 := by
      rw [Finset.card_insert_of_notMem hξs, hs_card]
    obtain ⟨hδC, hδle, -⟩ := hδ_mem_le ξ α
    have hτ_lt : τ (insert ξ s) < α :=
      (hδC s hs_card (fun x hx ↦ (hs_sub_y hx).1) hξs).trans_le hδle
    refine hτ (insert ξ s) hins_card α hτ_lt.le ⟨f ξ α, fun ζ hζ ↦ ?_⟩
    exact (Finset.mem_insert.mp hζ).elim (fun hEq ↦ hEq ▸ rfl) fun hζs ↦ (hs_sub_y hζs).2.2
  have hex_col : ∀ (ξ : Ω₁) (rec : ∀ η < ξ, Ω₀ → Col) (α : Ω₀),
      ∃ c : Col, ∀ η (hη : η ∈ ySet ξ α), rec η hη.2.1 α ≠ c := fun ξ rec α ↦ by
    let forb : Set Col := Set.range (fun p : ySet ξ α ↦ rec p.1 p.2.2.1 α)
    have hforb_lt : #forb < #Col := by
      rw [mk_ord_toType]
      exact mk_range_le.trans_lt ((hy_lt ξ α).trans (natCast_lt_aleph0.trans_le hχ₀))
    obtain ⟨c, hc⟩ := Set.nonempty_compl.mpr fun huniv : forb = Set.univ ↦
      hforb_lt.ne (by rw [huniv, Cardinal.mk_univ])
    exact ⟨c, fun η hη hEq ↦ hc ⟨⟨η, hη⟩, hEq⟩⟩
  let stepFn : ∀ ξ : Ω₁, (∀ η < ξ, Ω₀ → Col) → (Ω₀ → Col) :=
    fun ξ rec α ↦ (hex_col ξ rec α).choose
  let j : Ω₁ → Ω₀ → Col := WellFoundedLT.fix stepFn
  have hj_ne : ∀ (ξ : Ω₁) (α : Ω₀) (η : Ω₁), η ∈ ySet ξ α → j η α ≠ j ξ α := fun ξ α η hη ↦ by
    rw [show j ξ α = stepFn ξ (fun ζ _ ↦ j ζ) α from congrFun (WellFoundedLT.fix_eq stepFn ξ) α]
    exact (hex_col ξ (fun ζ _ ↦ j ζ) α).choose_spec η hη
  let g : Ω₁ → Ω₀ → Col × Col := fun ξ α ↦ (f ξ α, j ξ α)
  have hg_lt : ∀ η ξ : Ω₁, η < ξ → Function.AreAlmostDisjoint κ (g η) (g ξ) := fun η ξ hηξ ↦ by
    have : NoMaxOrder Ω₀ := by
      rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
      exact (Cardinal.isSuccLimit_ord hκ.aleph0_le).isSuccPrelimit
    obtain ⟨β₀, hβ₀⟩ := hhMap ξ hηξ; obtain ⟨β₁, hβ₁⟩ := exists_gt β₀
    obtain ⟨d, hdC, hβ₁d⟩ := (hC_props ξ).2.isCofinal β₁
    have hsub : {α : Ω₀ | g η α = g ξ α} ⊆ Set.Iio d := fun α hα ↦ by
      rw [Set.mem_Iio]; by_contra! hdα
      have hd_le_δ : d ≤ δ ξ α := (hδ_mem_le ξ α).2.2 d hdC hdα
      have hη_img : η ∈ hMap ξ '' Set.Iio (δ ξ α) :=
        ⟨β₀, (hβ₁.trans_le hβ₁d).trans_le hd_le_δ, hβ₀⟩
      exact hj_ne ξ α η ⟨hη_img, hηξ, congrArg Prod.fst hα⟩ (congrArg Prod.snd hα)
    exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
      ((Cardinal.mk_Iio_lt d (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
        (mk_ord_toType κ))
  have hprod_card : #(Col × Col) = χ := by
    rw [mk_prod, Cardinal.lift_id, mk_ord_toType, mul_eq_self hχ₀]
  obtain ⟨eCol⟩ := Cardinal.eq.mp (hprod_card.trans (mk_ord_toType χ).symm)
  have hg'_ad : ∀ x y : Ω₁, x ≠ y →
      Function.AreAlmostDisjoint κ (fun α ↦ eCol (g x α)) (fun α ↦ eCol (g y α)) :=
    fun x y hxy ↦ by
      have had := hxy.lt_or_gt.elim (hg_lt x y) fun hgt ↦ (hg_lt y x hgt).symm
      have heq : {α : Ω₀ | eCol (g x α) = eCol (g y α)} = {α : Ω₀ | g x α = g y α} := by
        ext α; exact eCol.apply_eq_iff_eq
      simpa only [Function.areAlmostDisjoint_iff, heq] using had
  exact not_polarizedPartitionArrow_two_of_areAlmostDisjoint hg'_ad h2

/-- Bounded-color version of Baumgartner's Finite Stepping-Up Theorem. -/
theorem polarizedPartitionArrowLt_nat_of_two {κ μ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hωμ : ℵ₀ < μ) (hμκ : μ ≤ κ)
    (h2 : PolarizedPartitionArrowLt (Order.succ κ) κ 2 κ.ord μ) (m : ℕ) :
    PolarizedPartitionArrowLt (Order.succ κ) κ (m : Ordinal.{u}) κ.ord μ := by
  intro χ hχ₀ hχμ; have hχ'μ : max χ ℵ₀ < μ := max_lt hχμ hωμ
  exact Ordinal.PolarizedPartitionArrow.anti_colors
    (polarizedPartitionArrow_nat_of_two hκ (le_max_right χ ℵ₀) (hχ'μ.trans_le hμκ)
      (h2 (aleph0_pos.trans_le (le_max_right χ ℵ₀)) hχ'μ) m) hχ₀ (le_max_left χ ℵ₀)

/-- Specialization of Baumgartner's Finite Stepping-Up Theorem to $(\aleph_2, \aleph_1, \aleph_0)$:
$\binom{\aleph_2}{\aleph_1} \longrightarrow \binom{2}{\omega_1}^{1,1}_{\aleph_0}$ implies
$\binom{\aleph_2}{\aleph_1} \longrightarrow \binom{m}{\omega_1}^{1,1}_{\aleph_0}$. -/
theorem polarizedPartitionArrow_aleph_two_aleph_one_nat_of_two
    (h2 : PolarizedPartitionArrow (ℵ_ 2) ℵ₁ 2 (ℵ₁ : Cardinal.{u}).ord ℵ₀) (m : ℕ) :
    PolarizedPartitionArrow (ℵ_ 2) ℵ₁ (m : Ordinal.{u}) (ℵ₁ : Cardinal.{u}).ord ℵ₀ := by
  have hsucc : Order.succ (ℵ₁ : Cardinal.{u}) = ℵ_ 2 := by rw [succ_aleph, one_add_one_eq_two]
  rw [← hsucc] at h2 ⊢
  exact polarizedPartitionArrow_nat_of_two isRegular_aleph_one le_rfl aleph0_lt_aleph_one h2 m

/-! ### 4. Inaccessible Polarized Partition Theorems and Normal Ultrafilter Arrows -/

private lemma exists_notMem_iUnion_of_isRegular {κ : Cardinal.{u}} (hκ : κ.IsRegular) {ι : Type u}
    (hι : #ι < κ) (E : ι → Set κ.ord.ToType) (hE : ∀ i, #(E i) < κ) :
    ∃ β₀ : κ.ord.ToType, β₀ ∉ ⋃ i, E i := by
  have hsup : (⨆ i : ι, #(E i)) < κ := iSup_lt_of_lt_cof_ord (hκ.cof_ord.symm ▸ hι) hE
  have hunion_lt : #(⋃ i, E i) < κ := mk_iUnion_le_sum_mk.trans_lt
    ((sum_le_mk_mul_iSup _).trans_lt (mul_lt_of_lt hκ.aleph0_le hι hsup))
  exact (Set.nonempty_compl (s := ⋃ i, E i)).mpr fun huniv ↦
    hunion_lt.ne (by rw [huniv, Cardinal.mk_univ, mk_ord_toType])

/-- At any weakly inaccessible cardinal `κ`, $\binom{\kappa}{\kappa} \longrightarrow
\binom{2}{\kappa}^{1,1}_{<\kappa}$ holds unconditionally under standard Lean axioms. -/
theorem IsWeaklyInaccessible.polarizedPartitionArrowLt_self_two {κ : Cardinal.{u}}
    (hκ : κ.IsWeaklyInaccessible) : PolarizedPartitionArrowLt κ κ 2 κ.ord κ := by
  intro χ hχ₀ hχκ; rw [Ordinal.polarizedPartitionArrow_iff]
  by_contra hnot; push Not at hnot; obtain ⟨c, hc⟩ := hnot
  let μ : Cardinal.{u} := max χ ℵ₀; let lam : Cardinal.{u} := Order.succ μ
  have hlam_lt : lam < κ := hκ.isSuccLimit.succ_lt (max_lt hχκ hκ.aleph0_lt)
  let e := Ordinal.toTypeOrderEmbedding (ord_le_ord.mpr hlam_lt.le)
  let I := {p : lam.ord.ToType × lam.ord.ToType // p.1 < p.2}
  let E : I → Set κ.ord.ToType := fun p ↦ {β | c (e p.1.1) β = c (e p.1.2) β}
  have hE_lt : ∀ p : I, #(E p) < κ := fun p ↦ by
    by_contra! hge; classical
    let s : Finset κ.ord.ToType := {e p.1.1, e p.1.2}
    have hs_tp : typeLT (s : Set κ.ord.ToType) = 2 := by
      rw [Ordinal.typeLT_coe_finset]; simp [s, Finset.card_pair (e.lt_iff_lt.mpr p.2).ne]
    have hge' : κ ≤ #{β : κ.ord.ToType | ∃ i : χ.ord.ToType, ∀ a ∈ (s : Set _), c a β = i} :=
      hge.trans (Cardinal.mk_le_mk_of_subset fun β hβ ↦ ⟨c (e p.1.1) β, fun a ha ↦ by
        rcases Finset.mem_insert.mp ha with rfl | ha₂
        · rfl
        · rw [Finset.mem_singleton.mp ha₂]; exact hβ.symm⟩)
    obtain ⟨i, B, hB_tp, hmono⟩ := exists_monochromatic_ord_of_mk_ge hκ.isRegular hχ₀ hχκ c
      ⟨e p.1.1, by simp [s]⟩ hge'
    obtain ⟨a, ha, b, hb, hne⟩ := hc i (s : Set κ.ord.ToType) B hs_tp hB_tp
    exact hne (hmono a ha b hb)
  have hI_lt : #I < κ := by
    calc #I ≤ #(lam.ord.ToType × lam.ord.ToType) := mk_le_of_injective Subtype.val_injective
      _ = lam * lam := by rw [mk_prod, Cardinal.lift_id, mk_ord_toType]
      _ = lam := mul_eq_self ((le_max_right χ ℵ₀).trans (Order.le_succ μ))
      _ < κ := hlam_lt
  obtain ⟨β₀, hβ₀⟩ := exists_notMem_iUnion_of_isRegular hκ.isRegular hI_lt E hE_lt
  have hinj : Injective (fun x : lam.ord.ToType ↦ c (e x) β₀) := fun x y hxy ↦ by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hβ₀ (Set.mem_iUnion.mpr ⟨⟨(x, y), hlt⟩, hxy⟩)
    · exact hβ₀ (Set.mem_iUnion.mpr ⟨⟨(y, x), hgt⟩, hxy.symm⟩)
  have hle_col : lam ≤ χ := by
    rw [← mk_ord_toType lam, ← mk_ord_toType χ]; exact mk_le_of_injective hinj
  exact (Order.lt_succ μ).not_ge (hle_col.trans (le_max_left χ ℵ₀))

/-- At any weakly inaccessible cardinal `κ`, $\binom{\kappa^+}{\kappa} \longrightarrow
\binom{2}{\kappa}^{1,1}_{<\kappa}$ holds unconditionally under standard Lean axioms. -/
theorem IsWeaklyInaccessible.polarizedPartitionArrowLt_two {κ : Cardinal.{u}}
    (hκ : κ.IsWeaklyInaccessible) : PolarizedPartitionArrowLt (Order.succ κ) κ 2 κ.ord κ :=
  hκ.polarizedPartitionArrowLt_self_two.mono_left (Order.le_succ κ)

/-- At any weakly inaccessible cardinal `κ`, $\binom{\kappa^+}{\kappa} \longrightarrow
\binom{m}{\kappa}^{1,1}_{<\kappa}$ holds for every $m \in \mathbb{N}$ unconditionally in Lean with
standard axioms. -/
theorem IsWeaklyInaccessible.polarizedPartitionArrowLt_nat {κ : Cardinal.{u}}
    (hκ : κ.IsWeaklyInaccessible) (m : ℕ) :
    PolarizedPartitionArrowLt (Order.succ κ) κ (m : Ordinal.{u}) κ.ord κ :=
  polarizedPartitionArrowLt_nat_of_two hκ.isRegular hκ.aleph0_lt le_rfl
    hκ.polarizedPartitionArrowLt_two m

/-- At any strongly inaccessible cardinal `κ`, $\binom{\kappa}{\kappa} \longrightarrow
\binom{\gamma}{\kappa}^{1,1}_{<\kappa}$ holds for every $\gamma < \mathrm{ord}(\kappa)$
unconditionally under standard Lean axioms. -/
theorem IsInaccessible.polarizedPartitionArrowLt_self_of_lt {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) {γ : Ordinal.{u}} (hγ : γ < κ.ord) :
    PolarizedPartitionArrowLt κ κ γ κ.ord κ := by
  intro χ hχ₀ hχκ
  rcases eq_or_lt_of_le (zero_le : 0 ≤ γ) with rfl | hγ_pos
  · exact Ordinal.polarizedPartitionArrow_zero_left le_rfl hχ₀
  · rw [Ordinal.polarizedPartitionArrow_iff]; by_contra hnot; push Not at hnot
    obtain ⟨c, hc⟩ := hnot
    let μ : Cardinal.{u} := max γ.card (max χ ℵ₀)
    have hμ_inf : ℵ₀ ≤ μ := (le_max_right χ ℵ₀).trans (le_max_right γ.card _)
    let lam : Cardinal.{u} := Order.succ μ
    have hlam_lt : lam < κ :=
      hκ.isSuccLimit.succ_lt (max_lt (Cardinal.lt_ord.mp hγ) (max_lt hχκ hκ.aleph0_lt))
    let e := Ordinal.toTypeOrderEmbedding (ord_le_ord.mpr hlam_lt.le)
    let ℐ := {Y : Set lam.ord.ToType // typeLT Y = γ}
    let E : ℐ → Set κ.ord.ToType :=
      fun Y ↦ {β | ∃ i : χ.ord.ToType, ∀ y ∈ Y.1, c (e y) β = i}
    have hE_lt : ∀ Y : ℐ, #(E Y) < κ := fun Y ↦ by
      by_contra! hge
      obtain ⟨i, B, hB_tp, hmono⟩ := exists_monochromatic_ord_of_mk_ge hκ.isRegular hχ₀ hχκ
        (fun y β ↦ c (e y) β) (Ordinal.nonempty_of_pos_typeLT hγ_pos Y.2) hge
      have hA_tp : typeLT (e '' Y.1) = γ := (Ordinal.typeLT_image_orderEmbedding e Y.1).trans Y.2
      obtain ⟨_, ⟨y, hy, rfl⟩, b, hb, hne⟩ := hc i (e '' Y.1) B hA_tp hB_tp
      exact hne (hmono y hy b hb)
    have hℐ_lt : #ℐ < κ := (mk_le_of_injective Subtype.val_injective).trans_lt
      (by rw [mk_set, mk_ord_toType]; exact hκ.isStrongLimit.isStrongPrelimit hlam_lt)
    obtain ⟨β₀, hβ₀⟩ := exists_notMem_iUnion_of_isRegular hκ.isRegular hℐ_lt E hE_lt
    have hlam_reg : lam.IsRegular := isRegular_succ hμ_inf
    have hχ_lam : χ < lam :=
      ((le_max_left χ ℵ₀).trans (le_max_right γ.card _)).trans_lt (Order.lt_succ μ)
    obtain ⟨i₀, hi₀⟩ := Cardinal.infinite_pigeonhole (fun y : lam.ord.ToType ↦ c (e y) β₀)
      (by rw [mk_ord_toType]; exact hlam_reg.aleph0_le)
      (by rw [mk_ord_toType, mk_ord_toType, hlam_reg.cof_ord]; exact hχ_lam)
    rw [mk_ord_toType] at hi₀
    let Z : Set lam.ord.ToType := (fun y : lam.ord.ToType ↦ c (e y) β₀) ⁻¹' {i₀}
    have hγ_le_Z : γ ≤ typeLT Z := by
      rw [Ordinal.typeLT_eq_ord_iff_mk_eq.mpr hi₀]
      exact (Cardinal.lt_ord.mpr ((le_max_left γ.card _).trans_lt (Order.lt_succ μ))).le
    obtain ⟨Y, hYZ, hY_tp⟩ := Ordinal.exists_subset_typeLT_eq_of_le hγ_le_Z
    have hβ₀_mem : β₀ ∈ E ⟨Y, hY_tp⟩ := ⟨i₀, fun y hy ↦ Set.mem_singleton_iff.mp (hYZ hy)⟩
    exact hβ₀ (Set.mem_iUnion.mpr ⟨⟨Y, hY_tp⟩, hβ₀_mem⟩)

/-- At any strongly inaccessible cardinal `κ`, $\binom{\kappa^+}{\kappa} \longrightarrow
\binom{\gamma}{\kappa}^{1,1}_{<\kappa}$ holds for every $\gamma < \mathrm{ord}(\kappa)$
unconditionally under standard Lean axioms. -/
theorem IsInaccessible.polarizedPartitionArrowLt_of_lt {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) {γ : Ordinal.{u}} (hγ : γ < κ.ord) :
    PolarizedPartitionArrowLt (Order.succ κ) κ γ κ.ord κ :=
  (hκ.polarizedPartitionArrowLt_self_of_lt hγ).mono_left (Order.le_succ κ)

/-- Stepping-up implication at strongly inaccessible cardinals (Garti–Shelah). -/
theorem polarizedPartitionArrowLt_of_isInaccessible_of_two {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) (h2 : PolarizedPartitionArrowLt (Order.succ κ) κ 2 κ.ord κ)
    {γ : Ordinal.{u}} (hγ : γ < κ.ord) :
    PolarizedPartitionArrowLt (Order.succ κ) κ γ κ.ord κ :=
  (le_or_gt γ 2).elim h2.anti_target_left fun _ ↦ hκ.polarizedPartitionArrowLt_of_lt hγ

/-- Equivalence between the $2$-row and arbitrary-$\gamma$ ($\gamma < \mathrm{ord}(\kappa)$)
polarized partition relations at strongly inaccessible `κ`. -/
theorem IsInaccessible.polarizedPartitionArrowLt_two_iff_forall_lt {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) : PolarizedPartitionArrowLt (Order.succ κ) κ 2 κ.ord κ ↔
      ∀ γ < κ.ord, PolarizedPartitionArrowLt (Order.succ κ) κ γ κ.ord κ := by
  refine ⟨fun h2 _ hγ ↦ polarizedPartitionArrowLt_of_isInaccessible_of_two hκ h2 hγ, fun hall ↦ ?_⟩
  exact hall 2
    ((Ordinal.natCast_lt_omega0 2).trans (Cardinal.ord_aleph0 ▸ ord_lt_ord.mpr hκ.aleph0_lt))

end BaumgartnerSteppingUp

end Cardinal

namespace Ultrafilter

/-- **$\kappa$-Complete Ultrafilter Polarized Arrow**: if $\aleph_0 \le \kappa$, `U` is a
$\kappa$-complete ultrafilter on `κ.ord.ToType`, $\tau < \mathrm{ord}(\kappa)$, and $\chi < \kappa$,
then `Ordinal.PolarizedFilterArrow (Order.succ κ).ord (U : Filter κ.ord.ToType) τ χ` holds. -/
theorem polarizedFilterArrow_succ {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {U : Ultrafilter κ.ord.ToType} (hU : (U : Filter κ.ord.ToType).IsKappaComplete κ)
    {τ : Ordinal.{u}} (hτ : τ < κ.ord) {χ : Cardinal.{u}} (hχ : χ < κ) :
    Ordinal.PolarizedFilterArrow (Order.succ κ).ord (U : Filter κ.ord.ToType) τ χ := by
  intro c
  have hex_i : ∀ a : (Order.succ κ).ord.ToType,
      ∃ i : χ.ord.ToType, {b : κ.ord.ToType | c a b = i} ∈ U := fun a ↦
    hU.exists_mem_of_iUnion_eq_univ (by rw [Cardinal.mk_ord_toType]; exact hχ) (by ext b; simp)
  choose iOf hiOf using hex_i
  have hsucc_reg : (Order.succ κ).IsRegular := Cardinal.isRegular_succ hκ
  obtain ⟨i₀, hi₀⟩ := Cardinal.infinite_pigeonhole iOf
    (by rw [Cardinal.mk_ord_toType]; exact hsucc_reg.aleph0_le)
    (by rw [Cardinal.mk_ord_toType, Cardinal.mk_ord_toType, hsucc_reg.cof_ord]
        exact hχ.trans (Order.lt_succ κ))
  rw [Cardinal.mk_ord_toType] at hi₀
  have hτ_le : τ ≤ typeLT (iOf ⁻¹' {i₀}) := by
    rw [Ordinal.typeLT_eq_ord_iff_mk_eq.mpr hi₀]
    exact hτ.le.trans (Cardinal.ord_le_ord.mpr (Order.le_succ κ))
  obtain ⟨A, hAZ, hA_tp⟩ := Ordinal.exists_subset_typeLT_eq_of_le hτ_le
  have hA_card : #A < κ := by
    rw [← Ordinal.card_type (· < · : A → A → Prop),
      show Ordinal.type (· < · : A → A → Prop) = typeLT A from rfl, hA_tp]
    exact Cardinal.lt_ord.mp hτ
  let B : Set κ.ord.ToType := ⋂ a : A, {b : κ.ord.ToType | c a.1 b = i₀}
  have hB_mem : B ∈ (U : Filter κ.ord.ToType) :=
    (Filter.isKappaComplete_iff.mp hU) hA_card
      (fun a : A ↦ {b : κ.ord.ToType | c a.1 b = i₀}) fun a ↦
        (Set.mem_singleton_iff.mp (hAZ a.2)) ▸ hiOf a.1
  exact ⟨i₀, A, B, hA_tp, hB_mem, fun a ha b hb ↦ Set.mem_iInter.mp hb ⟨a, ha⟩⟩

/-- Bounded-color $\kappa$-complete ultrafilter polarized arrow for $\aleph_0 \le \kappa$. -/
theorem polarizedFilterArrowLt_succ {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {U : Ultrafilter κ.ord.ToType} (hU : (U : Filter κ.ord.ToType).IsKappaComplete κ)
    {τ : Ordinal.{u}} (hτ : τ < κ.ord) :
    Ordinal.PolarizedFilterArrowLt (Order.succ κ).ord (U : Filter κ.ord.ToType) τ κ :=
  fun _ _ hχ ↦ polarizedFilterArrow_succ hκ hU hτ hχ

/-- **Normal Uniform Ultrafilter Stationary Polarized Arrow** on `(Order.succ κ, κ)`. -/
theorem polarizedStationaryArrow_succ {κ : Cardinal.{u}} {U : Ultrafilter κ.ord.ToType}
    (hnorm : (U : Filter κ.ord.ToType).IsNormal)
    (hunif : PaperLib.Filter.IsUniform (U : Filter κ.ord.ToType))
    {τ : Ordinal.{u}} (hτ : τ < κ.ord) {χ : Cardinal.{u}} (hχ₀ : 0 < χ) (hχ : χ < κ) :
    Cardinal.PolarizedStationaryArrow (Order.succ κ) κ τ χ := by
  have h1κ : (1 : Cardinal.{u}) < κ := (Cardinal.one_le_iff_pos.mpr hχ₀).trans_lt hχ
  have hnp : (U : Filter κ.ord.ToType).IsNonprincipal := Filter.isNonprincipal_iff.mpr fun x ↦
    hunif.compl_mem_of_card_lt (by rw [Cardinal.mk_singleton, Cardinal.mk_ord_toType]; exact h1κ)
  have hω : ℵ₀ < κ :=
    PaperLib.Ultrafilter.aleph0_lt_of_isNormal_of_isNonprincipal hnorm hnp
  have hcomp : (U : Filter κ.ord.ToType).IsKappaComplete κ :=
    (PaperLib.Ultrafilter.isKappaComplete_iff_isUniform_of_isNormal hnorm hnp).mpr hunif
  intro c; obtain ⟨i, A, B, hA, hBU, hc⟩ := polarizedFilterArrow_succ hω.le hcomp hτ hχ c
  exact ⟨i, A, B, hA,
    PaperLib.Ultrafilter.isStationary_of_mem_of_isNormal_of_isUniform hnorm hunif hnp hBU, hc⟩

/-- Bounded-color stationary polarized arrow for a normal uniform ultrafilter on `κ.ord.ToType`. -/
theorem polarizedStationaryArrowLt_succ {κ : Cardinal.{u}} {U : Ultrafilter κ.ord.ToType}
    (hnorm : (U : Filter κ.ord.ToType).IsNormal)
    (hunif : PaperLib.Filter.IsUniform (U : Filter κ.ord.ToType))
    {τ : Ordinal.{u}} (hτ : τ < κ.ord) :
    Cardinal.PolarizedStationaryArrowLt (Order.succ κ) κ τ κ :=
  fun _ hχ₀ hχ ↦ polarizedStationaryArrow_succ hnorm hunif hτ hχ₀ hχ

/-- Hypothesis-sharpness witness for `ℵ₀ ≤ κ` in `Ultrafilter.polarizedFilterArrow_succ`: at
`κ = 4`, `pure x₀` is `4`-complete, yet `PolarizedFilterArrow (Order.succ 4).ord (pure x₀) 3 3`
fails. -/
theorem not_polarizedFilterArrow_succ_four_pure (x₀ : (4 : Cardinal.{u}).ord.ToType) :
    (pure x₀ : Filter (4 : Cardinal.{u}).ord.ToType).IsKappaComplete 4 ∧
      ¬ Ordinal.PolarizedFilterArrow (Order.succ (4 : Cardinal.{u})).ord
        (pure x₀ : Filter (4 : Cardinal.{u}).ord.ToType) 3 3 := by
  refine ⟨PaperLib.Filter.isKappaComplete_pure 4 x₀, fun h ↦ ?_⟩
  have hsucc : Order.succ (4 : Cardinal.{u}) = ((5 : ℕ) : Cardinal.{u}) := by
    change Order.succ ((4 : ℕ) : Cardinal.{u}) = ((5 : ℕ) : Cardinal.{u})
    rw [Cardinal.succ_natCast]; norm_num
  obtain ⟨e₅⟩ := Cardinal.eq.mp (show #(Order.succ (4 : Cardinal.{u})).ord.ToType =
      #(ULift.{u} (Fin 5)) by simp [hsucc])
  obtain ⟨e₃⟩ := Cardinal.eq.mp (show #(ULift.{u} (Fin 3)) = #(3 : Cardinal.{u}).ord.ToType by
      simp)
  let cFn (a : (Order.succ (4 : Cardinal.{u})).ord.ToType) : ULift.{u} (Fin 3) :=
    ⟨⟨(e₅ a).down.1 / 2, by omega⟩⟩
  obtain ⟨i, A, B, hA, hB, hc⟩ := h fun a _ ↦ e₃ (cFn a)
  have hx₀ : x₀ ∈ B := Filter.mem_pure.mp hB
  let r : Fin 3 := (e₃.symm i).down
  let φ : A → ULift.{u} {k : Fin 5 // k.1 / 2 = r.1} := fun a ↦
    ⟨⟨(e₅ a.1).down, by
      have hsymm : cFn a.1 = e₃.symm i := by rw [← hc a.1 a.2 x₀ hx₀, e₃.symm_apply_apply]
      exact congrArg (fun z : ULift.{u} (Fin 3) ↦ z.down.1) hsymm⟩⟩
  have hφ : Injective φ := fun _ _ hEq ↦ Subtype.ext <| e₅.injective <| ULift.down_injective <|
    congrArg (fun z : ULift.{u} {k : Fin 5 // k.1 / 2 = r.1} ↦ z.down.1) hEq
  have hA_card : #A = ((3 : ℕ) : Cardinal.{u}) := by
    rw [← Ordinal.card_type (· < · : A → A → Prop),
      show Ordinal.type (· < · : A → A → Prop) = typeLT A from rfl, hA]; simp
  have hfib_le : ∀ q : Fin 3, Fintype.card {k : Fin 5 // k.1 / 2 = q.1} ≤ 2 := by decide
  have hle : ((3 : ℕ) : Cardinal.{u}) ≤ ((2 : ℕ) : Cardinal.{u}) := by
    calc ((3 : ℕ) : Cardinal.{u}) = #A := hA_card.symm
      _ ≤ #(ULift.{u} {k : Fin 5 // k.1 / 2 = r.1}) := Cardinal.mk_le_of_injective hφ
      _ = (Fintype.card {k : Fin 5 // k.1 / 2 = r.1} : Cardinal.{u}) := by
          rw [Cardinal.mk_uLift, Cardinal.mk_fintype, Cardinal.lift_natCast]
      _ ≤ ((2 : ℕ) : Cardinal.{u}) := Nat.cast_le.mpr (hfib_le r)
  exact absurd (Nat.cast_le.mp hle) (by decide)

end Ultrafilter

namespace Cardinal

/-- For every measurable cardinal `κ` and ordinal `τ < κ.ord`,
`Cardinal.PolarizedStationaryArrowLt (Order.succ κ) κ τ κ` holds unconditionally in Lean with
standard axioms. -/
theorem IsMeasurable.polarizedStationaryArrowLt_succ {κ : Cardinal.{u}} (hκ : κ.IsMeasurable)
    {τ : Ordinal.{u}} (hτ : τ < κ.ord) :
    PolarizedStationaryArrowLt (Order.succ κ) κ τ κ := by
  obtain ⟨_, hnorm, hunif, -⟩ := PaperLib.Cardinal.isMeasurable_iff_exists_isNormal_isUniform.mp hκ
  exact Ultrafilter.polarizedStationaryArrowLt_succ hnorm hunif hτ

end Cardinal
