/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.Filter.Defs
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Regular

import Mathlib.Order.Bounds.OrderIso

/-!
# Club Sets, Diagonal Intersections, Fodor's Lemma, and Solovay–Ulam Stationary Partitions

This module develops order-isomorphism invariance and club-intersection closure for Mathlib's
`IsClub` and `IsStationary`, diagonal intersections `PaperLib.SetTheory.Club.ordinalDiagInter`,
diagonal unions `PaperLib.SetTheory.Club.ordinalDiagUnion`, the `< κ`-complete normal club filter
`PaperLib.SetTheory.Club.ordinalClubFilter`, specializations and corollaries of Fodor's
pressing-down lemma, and the Solovay–Ulam stationary splitting theorem for successor cardinals,
built directly over `IsClub`, `IsStationary`, `Order.cof`, `IsRegularCardinalOrder`, `Cardinal`,
`Ordinal`, and `Filter` under standard Lean axioms.

## Main definitions

* `PaperLib.SetTheory.Club.ordinalDiagInter`: diagonal intersection
  `Δ_{γ} C_γ = {β | ∀ γ < β, β ∈ C γ}`.
* `PaperLib.SetTheory.Club.ordinalDiagUnion`: diagonal union
  `∇_{γ} S_γ = {β | ∃ γ < β, β ∈ S γ}`.
* `PaperLib.SetTheory.Club.ordinalClubFilter`: the club filter of supersets of club sets.
* `PaperLib.SetTheory.Club.succPredecessorInj`: chosen injections
  `Set.Iio β ↪ μ.ord.ToType` for `β : (Order.succ μ).ord.ToType`.
* `PaperLib.SetTheory.Club.succUlamMatrix`: the `μ × μ⁺` Ulam matrix on
  `(Order.succ μ).ord.ToType`.

## Main results

* `PaperLib.SetTheory.Club.OrderIso.isClub_iff`,
  `PaperLib.SetTheory.Club.IsStationary.inter_club`, and
  `PaperLib.SetTheory.Club.OrderIso.isStationary_iff`: order-isomorphism invariance of `IsClub`
  and `IsStationary`, and stability of stationary sets under club intersection when
  `Order.cof α ≠ ℵ₀`.
* `PaperLib.SetTheory.Club.ordinalClubFilter_sInter_mem`,
  `PaperLib.SetTheory.Club.ordinalClubFilter_iInter_mem`,
  `PaperLib.SetTheory.Club.isClub_ordinalDiagInter`, and
  `PaperLib.SetTheory.Club.ordinalClubFilter_diagInter_mem`: `< Order.cof α`-completeness and
  normality of the club filter when `Order.cof α ≠ ℵ₀`, with specializations to `κ.ord.ToType` for
  uncountable regular cardinals `κ`.
* `PaperLib.SetTheory.Club.fodor_regressive_constantOnStationary_regular`,
  `PaperLib.SetTheory.Club.exists_isStationary_inter_of_subset_ordinalDiagUnion`, and
  `PaperLib.SetTheory.Club.exists_isStationary_preimage_of_card_range_lt_cof`: Fodor's
  pressing-down lemma on `κ.ord.ToType`, diagonal-union stationary selection, and
  `< Order.cof α`-valued pigeonhole.
* `PaperLib.SetTheory.Club.solovayUlam_successor_stationaryPartition`: every stationary subset of a
  successor cardinal `μ⁺` (`ℵ₀ ≤ μ`) partitions into `μ⁺`-many pairwise disjoint stationary
  subsets, together with the `Set.univ` and `ℵ₁` corollaries.
* `PaperLib.SetTheory.Club.isClub_isSuccLimit`,
  `PaperLib.SetTheory.Club.isStationary_isSuccLimit_alephOne`,
  `PaperLib.SetTheory.Club.not_isStationary_even_nat`, and
  `PaperLib.SetTheory.Club.not_isStationary_nat_pred_fiber`: limit-ordinal club properties on
  uncountable well-orders and sharpness counterexamples on `ℕ` (`Order.cof ℕ = ℵ₀`).

## References

* T. Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003, Ch. 8,
  ISBN 978-3-540-44085-7.
* K. Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland, Amsterdam, 1980,
  Ch. II, §6, ISBN 978-0-444-85401-8.
* G. Fodor, *Eine Bemerkung zur Theorie der regressiven Funktionen*, Acta Sci. Math. (Szeged)
  **17** (1956), 139–142.
* R. M. Solovay, *Real-valued measurable cardinals*, in *Axiomatic Set Theory* (Proc. Sympos.
  Pure Math., Vol. XIII, Part I), Amer. Math. Soc., Providence, RI, 1971, pp. 397–428.
* S. Ulam, *Zur Masstheorie in der allgemeinen Mengenlehre*, Fund. Math. **16** (1930), 140–150.

## Tags

club set, stationary set, diagonal intersection, club filter, Fodor's lemma, Ulam matrix,
Solovay splitting
-/

public section

universe u v

open Cardinal Order Ordinal Set

namespace PaperLib.SetTheory.Club

/-! ### Section 1: Order-Isomorphism Invariance and Club-Stationary Intersections -/

private theorem isClub_image_of_orderIso {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) {C : Set α} (hC : IsClub C) :
    IsClub (e '' C) := by
  rw [isClub_iff] at hC ⊢
  refine ⟨fun t ht ht₀ _ y hy ↦ ?_, fun b ↦ ?_⟩
  · have hpre_sub : e ⁻¹' t ⊆ C := by
      intro a ha
      obtain ⟨c, hc, hca⟩ := ht ha
      rwa [e.injective hca] at hc
    have hpre_ne : (e ⁻¹' t).Nonempty := by
      obtain ⟨b, hb⟩ := ht₀
      exact ⟨e.symm b, by simpa using hb⟩
    have hpre_lub : IsLUB (e ⁻¹' t) (e.symm y) := by
      have himg : e '' (e ⁻¹' t) = t := Set.image_preimage_eq t e.surjective
      exact (e.isLUB_image (s := e ⁻¹' t) (x := y)).mp (by simpa [himg] using hy)
    have hmem : e.symm y ∈ C := hC.1 hpre_sub hpre_ne (.of_linearOrder _) hpre_lub
    exact ⟨e.symm y, hmem, e.apply_symm_apply y⟩
  · obtain ⟨a, ha, hba⟩ := hC.2 (e.symm b)
    refine ⟨e a, ⟨a, ha, rfl⟩, ?_⟩
    exact (e.symm_apply_le).mp hba

/-- Order isomorphisms preserve and reflect club sets. -/
theorem OrderIso.isClub_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) {C : Set α} :
    IsClub (e '' C) ↔ IsClub C := by
  refine ⟨fun h ↦ ?_, isClub_image_of_orderIso e⟩
  have h' := isClub_image_of_orderIso e.symm h
  have hEq : e.symm '' (e '' C) = C := by
    ext x
    simp
  rwa [hEq] at h'

/-- In a well-order of cofinality `≠ ℵ₀`, the intersection of a stationary set with a club set
is stationary. -/
theorem IsStationary.inter_club {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (hα : Order.cof α ≠ ℵ₀) {S C : Set α} (hS : IsStationary S) (hC : IsClub C) :
    IsStationary (S ∩ C) := by
  intro D hD
  obtain ⟨x, hxS, hxC, hxD⟩ := hS (hC.inter hα hD)
  exact ⟨x, ⟨hxS, hxC⟩, hxD⟩

/-- Order isomorphisms preserve and reflect stationary sets. -/
theorem OrderIso.isStationary_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) {S : Set α} :
    IsStationary (e '' S) ↔ IsStationary S := by
  constructor
  · intro hS C hC
    obtain ⟨b, ⟨a, haS, rfl⟩, hb⟩ := hS ((OrderIso.isClub_iff e).mpr hC)
    obtain ⟨c, hcC, hca⟩ := hb
    exact ⟨a, haS, e.injective hca ▸ hcC⟩
  · intro hS D hD
    have hD' : IsClub (e.symm '' D) := (OrderIso.isClub_iff e.symm).mpr hD
    obtain ⟨a, haS, haD⟩ := hS hD'
    obtain ⟨b, hbD, hba⟩ := haD
    refine ⟨e a, ⟨a, haS, rfl⟩, ?_⟩
    have hEq : e a = b := by
      rw [← hba, e.apply_symm_apply]
    rwa [hEq]

/-! ### Section 2: Diagonal Intersection, Diagonal Union, and the `< κ`-Complete Club Filter -/

/-- The diagonal intersection `Δ_{γ} C_γ = {β | ∀ γ < β, β ∈ C γ}` of an `α`-indexed family of
subsets of `α`. -/
@[expose]
def ordinalDiagInter {α : Type*} [LT α] (C : α → Set α) : Set α :=
  {β | ∀ γ < β, β ∈ C γ}

/-- Membership characterization for `ordinalDiagInter`. -/
@[grind =]
theorem mem_ordinalDiagInter_iff {α : Type*} [LT α] {C : α → Set α} {β : α} :
    β ∈ ordinalDiagInter C ↔ ∀ γ < β, β ∈ C γ :=
  Iff.rfl

/-- The diagonal union `∇_{γ} S_γ = {β | ∃ γ < β, β ∈ S γ}` of an `α`-indexed family of
subsets of `α`. -/
@[expose]
def ordinalDiagUnion {α : Type*} [LT α] (S : α → Set α) : Set α :=
  {β | ∃ γ < β, β ∈ S γ}

/-- Membership characterization for `ordinalDiagUnion`. -/
@[grind =]
theorem mem_ordinalDiagUnion_iff {α : Type*} [LT α] {S : α → Set α} {β : α} :
    β ∈ ordinalDiagUnion S ↔ ∃ γ < β, β ∈ S γ :=
  Iff.rfl

/-- De Morgan duality: the complement of a diagonal intersection is the diagonal union of the
complements. -/
theorem compl_ordinalDiagInter {α : Type*} [LT α] (C : α → Set α) :
    (ordinalDiagInter C)ᶜ = ordinalDiagUnion (fun γ ↦ (C γ)ᶜ) := by
  ext β
  simp only [Set.mem_compl_iff, mem_ordinalDiagInter_iff, mem_ordinalDiagUnion_iff]
  push Not
  rfl

/-- De Morgan duality: the complement of a diagonal union is the diagonal intersection of the
complements. -/
theorem compl_ordinalDiagUnion {α : Type*} [LT α] (S : α → Set α) :
    (ordinalDiagUnion S)ᶜ = ordinalDiagInter (fun γ ↦ (S γ)ᶜ) := by
  ext β
  simp only [Set.mem_compl_iff, mem_ordinalDiagUnion_iff, mem_ordinalDiagInter_iff]
  push Not
  rfl

/-- Diagonal intersection is monotone in the family of sets. -/
@[gcongr]
theorem ordinalDiagInter_mono {α : Type*} [LT α] {C D : α → Set α}
    (h : ∀ γ, C γ ⊆ D γ) : ordinalDiagInter C ⊆ ordinalDiagInter D :=
  fun _ hβ γ hγ ↦ h γ (hβ γ hγ)

/-- Diagonal union is monotone in the family of sets. -/
@[gcongr]
theorem ordinalDiagUnion_mono {α : Type*} [LT α] {S T : α → Set α}
    (h : ∀ γ, S γ ⊆ T γ) : ordinalDiagUnion S ⊆ ordinalDiagUnion T :=
  fun _ ⟨γ, hγ, hmem⟩ ↦ ⟨γ, hγ, h γ hmem⟩

/-- The full intersection is contained in the diagonal intersection. -/
theorem iInter_subset_ordinalDiagInter {α : Type*} [LT α] (C : α → Set α) :
    (⋂ γ, C γ) ⊆ ordinalDiagInter C :=
  fun _ hβ γ _ ↦ Set.mem_iInter.mp hβ γ

/-- The diagonal union is contained in the full union. -/
theorem ordinalDiagUnion_subset_iUnion {α : Type*} [LT α] (S : α → Set α) :
    ordinalDiagUnion S ⊆ ⋃ γ, S γ :=
  fun _ ⟨γ, _, hmem⟩ ↦ Set.mem_iUnion.mpr ⟨γ, hmem⟩

/-- The club filter on a well-ordered type `α` with `Order.cof α ≠ ℵ₀`, consisting of all subsets
of `α` that contain a club set. -/
@[expose]
def ordinalClubFilter (α : Type*) [LinearOrder α] [WellFoundedLT α]
    (hα : Order.cof α ≠ ℵ₀) : Filter α where
  sets := {A : Set α | ∃ C : Set α, IsClub C ∧ C ⊆ A}
  univ_sets := ⟨Set.univ, IsClub.univ, subset_rfl⟩
  sets_of_superset := fun ⟨C, hC, hCA⟩ hAB ↦ ⟨C, hC, hCA.trans hAB⟩
  inter_sets := fun ⟨C, hC, hCA⟩ ⟨D, hD, hDB⟩ ↦
    ⟨C ∩ D, hC.inter hα hD, Set.inter_subset_inter hCA hDB⟩

/-- Membership in `ordinalClubFilter` means containing a club set. -/
theorem mem_ordinalClubFilter_iff {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (hα : Order.cof α ≠ ℵ₀) {A : Set α} :
    A ∈ ordinalClubFilter α hα ↔ ∃ C : Set α, IsClub C ∧ C ⊆ A :=
  Iff.rfl

/-- The club filter on a nonempty well-order with `Order.cof α ≠ ℵ₀` is proper (`NeBot`). -/
theorem ordinalClubFilter_neBot (α : Type*) [LinearOrder α] [WellFoundedLT α] [Nonempty α]
    (hα : Order.cof α ≠ ℵ₀) : (ordinalClubFilter α hα).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have hmem : (∅ : Set α) ∈ ordinalClubFilter α hα := by
    rw [hbot]
    exact Filter.mem_bot
  obtain ⟨C, hC, hC_sub⟩ := (mem_ordinalClubFilter_iff hα).mp hmem
  obtain ⟨x, hx⟩ := hC.nonempty
  exact hC_sub hx

/-- Every club set belongs to the club filter. -/
theorem IsClub.mem_ordinalClubFilter {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (hα : Order.cof α ≠ ℵ₀) {C : Set α} (hC : IsClub C) :
    C ∈ ordinalClubFilter α hα :=
  ⟨C, hC, subset_rfl⟩

/-- A subset is stationary if and only if its complement does not belong to the club filter. -/
theorem isStationary_iff_compl_notMem_ordinalClubFilter {α : Type*} [LinearOrder α]
    [WellFoundedLT α] (hα : Order.cof α ≠ ℵ₀) {S : Set α} :
    IsStationary S ↔ Sᶜ ∉ ordinalClubFilter α hα := by
  rw [← not_iff_not, not_not, not_isStationary_iff, mem_ordinalClubFilter_iff]
  constructor
  · rintro ⟨C, hC, hdisj⟩
    exact ⟨C, hC, hdisj.subset_compl_left⟩
  · rintro ⟨C, hC, hsub⟩
    exact ⟨C, hC, Set.disjoint_left.mpr fun x hxS hxC ↦ hsub hxC hxS⟩

/-- The club filter is `< Order.cof α`-complete for set intersections. -/
theorem ordinalClubFilter_sInter_mem {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (hα : Order.cof α ≠ ℵ₀) {ℱ : Set (Set α)} (hℱ : #ℱ < Order.cof α)
    (hmem : ∀ A ∈ ℱ, A ∈ ordinalClubFilter α hα) :
    ⋂₀ ℱ ∈ ordinalClubFilter α hα := by
  choose C hC_club hC_sub using fun A : ℱ ↦ (mem_ordinalClubFilter_iff hα).mp (hmem A.1 A.2)
  refine ⟨⋂₀ Set.range C, ?_, ?_⟩
  · apply IsClub.sInter hα (Cardinal.mk_range_le.trans_lt hℱ)
    rintro _ ⟨A, rfl⟩
    exact hC_club A
  · intro x hx A hA
    exact hC_sub ⟨A, hA⟩ (hx (C ⟨A, hA⟩) ⟨⟨A, hA⟩, rfl⟩)

/-- Universe-polymorphic indexed `< Order.cof α`-completeness of the club filter. -/
theorem ordinalClubFilter_iInter_mem {α : Type v} {ι : Type u} [LinearOrder α] [WellFoundedLT α]
    (hα : Order.cof α ≠ ℵ₀) (hι : Cardinal.lift.{v} #ι < Cardinal.lift.{u} (Order.cof α))
    {A : ι → Set α} (hmem : ∀ i, A i ∈ ordinalClubFilter α hα) :
    (⋂ i, A i) ∈ ordinalClubFilter α hα := by
  choose C hC_club hC_sub using fun i ↦ (mem_ordinalClubFilter_iff hα).mp (hmem i)
  refine ⟨⋂ i, C i, IsClub.iInter hα hι hC_club, ?_⟩
  exact Set.iInter_mono hC_sub

/-- On a regular cardinal order with `Order.cof α ≠ ℵ₀`, the diagonal intersection
`ordinalDiagInter C` of any `α`-indexed family of club sets is a club set. -/
theorem isClub_ordinalDiagInter {α : Type*} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (hα : Order.cof α ≠ ℵ₀) {C : α → Set α}
    (hC : ∀ γ, IsClub (C γ)) :
    IsClub (ordinalDiagInter C) :=
  IsClub.diag hα hC

/-- Normality of the club filter: on a regular cardinal order with `Order.cof α ≠ ℵ₀`, the club
filter is closed under diagonal intersections. -/
theorem ordinalClubFilter_diagInter_mem {α : Type*} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (hα : Order.cof α ≠ ℵ₀) {A : α → Set α}
    (hA : ∀ γ, A γ ∈ ordinalClubFilter α hα) :
    ordinalDiagInter A ∈ ordinalClubFilter α hα := by
  choose C hC_club hC_sub using fun γ ↦ (mem_ordinalClubFilter_iff hα).mp (hA γ)
  exact ⟨ordinalDiagInter C, isClub_ordinalDiagInter hα hC_club, ordinalDiagInter_mono hC_sub⟩

private theorem isRegularCardinalOrder_ord_toType {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsRegularCardinalOrder κ.ord.ToType where
  type_lt_le_ord_cof := by
    rw [Ordinal.type_toType, Ordinal.cof_toType, hκ.cof_ord]

private theorem cof_ord_toType_eq {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    Order.cof κ.ord.ToType = κ := by
  rw [Ordinal.cof_toType, hκ.cof_ord]

/-- For any uncountable regular cardinal `κ`, the cofinality of `κ.ord.ToType` is not `ℵ₀`. -/
theorem cof_ord_toType_ne_aleph0 {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ_uncount : ℵ₀ < κ) :
    Order.cof κ.ord.ToType ≠ ℵ₀ := by
  rw [cof_ord_toType_eq hκ]
  exact ne_of_gt hκ_uncount

/-- Any intersection of strictly fewer than `κ` club sets in `κ.ord.ToType` is club for an
uncountable regular cardinal `κ`. -/
theorem isClub_sInter_lt_regular {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ_uncount : ℵ₀ < κ)
    {𝒮 : Set (Set κ.ord.ToType)} (h𝒮 : #𝒮 < κ) (hclub : ∀ C ∈ 𝒮, IsClub C) :
    IsClub (⋂₀ 𝒮) := by
  have h𝒮' : #𝒮 < Order.cof κ.ord.ToType := by
    rwa [cof_ord_toType_eq hκ]
  exact IsClub.sInter (cof_ord_toType_ne_aleph0 hκ hκ_uncount) h𝒮' hclub

/-- The diagonal intersection of club sets in `κ.ord.ToType` is club for any uncountable regular
cardinal `κ`. -/
theorem isClub_ordinalDiagInter_regular {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hκ_uncount : ℵ₀ < κ) {C : κ.ord.ToType → Set κ.ord.ToType}
    (hC : ∀ γ, IsClub (C γ)) :
    IsClub (ordinalDiagInter C) := by
  have : IsRegularCardinalOrder κ.ord.ToType := isRegularCardinalOrder_ord_toType hκ
  exact isClub_ordinalDiagInter (cof_ord_toType_ne_aleph0 hκ hκ_uncount) hC

/-- Normality of the club filter on `κ.ord.ToType` for an uncountable regular cardinal `κ`. -/
theorem ordinalClubFilter_diagInter_mem_regular {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hκ_uncount : ℵ₀ < κ) {A : κ.ord.ToType → Set κ.ord.ToType}
    (hA : ∀ γ, A γ ∈ ordinalClubFilter κ.ord.ToType
      (cof_ord_toType_ne_aleph0 hκ hκ_uncount)) :
    ordinalDiagInter A ∈ ordinalClubFilter κ.ord.ToType
      (cof_ord_toType_ne_aleph0 hκ hκ_uncount) := by
  have : IsRegularCardinalOrder κ.ord.ToType := isRegularCardinalOrder_ord_toType hκ
  exact ordinalClubFilter_diagInter_mem (cof_ord_toType_ne_aleph0 hκ hκ_uncount) hA

/-! ### Section 3: Fodor's Pressing-Down Lemma and Corollaries -/

/-- Specialization of Fodor's pressing-down lemma to `κ.ord.ToType` for any uncountable regular
cardinal `κ`. -/
theorem fodor_regressive_constantOnStationary_regular {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hκ_uncount : ℵ₀ < κ) {S : Set κ.ord.ToType} (hS : IsStationary S)
    {f : κ.ord.ToType → κ.ord.ToType} (hf : ∀ x ∈ S, f x < x) :
    ∃ γ : κ.ord.ToType, IsStationary (S ∩ f ⁻¹' {γ}) := by
  have : IsRegularCardinalOrder κ.ord.ToType := isRegularCardinalOrder_ord_toType hκ
  exact exists_isStationary_preimage_singleton (cof_ord_toType_ne_aleph0 hκ hκ_uncount) hS hf

/-- If a stationary set `T` is contained in a diagonal union `∇_{γ} S_γ`, then `T ∩ S γ` is
stationary for some `γ`. -/
theorem exists_isStationary_inter_of_subset_ordinalDiagUnion {α : Type*} [LinearOrder α]
    [WellFoundedLT α] [IsRegularCardinalOrder α] (hα : Order.cof α ≠ ℵ₀) {T : Set α}
    (hT : IsStationary T) {S : α → Set α} (hTS : T ⊆ ordinalDiagUnion S) :
    ∃ γ : α, IsStationary (T ∩ S γ) := by
  classical
  let f : α → α := fun x ↦
    if hx : x ∈ T then (hTS hx).choose else x
  have hf : ∀ x ∈ T, f x < x := by
    intro x hx
    simp only [f, hx, ↓reduceDIte]
    exact (hTS hx).choose_spec.1
  obtain ⟨γ, hγ⟩ := exists_isStationary_preimage_singleton hα hT hf
  refine ⟨γ, hγ.mono ?_⟩
  rintro x ⟨hxT, hxEq⟩
  refine ⟨hxT, ?_⟩
  have hspec := (hTS hxT).choose_spec.2
  have hfx : (hTS hxT).choose = γ := by
    simpa [f, hxT] using hxEq
  rwa [hfx] at hspec

/-- If a diagonal union `∇_{γ} S_γ` is stationary, then at least one term `S γ` is stationary. -/
theorem exists_isStationary_of_isStationary_ordinalDiagUnion {α : Type*}
    [LinearOrder α] [WellFoundedLT α] [IsRegularCardinalOrder α] (hα : Order.cof α ≠ ℵ₀)
    {S : α → Set α} (hS : IsStationary (ordinalDiagUnion S)) :
    ∃ γ : α, IsStationary (S γ) := by
  obtain ⟨γ, hγ⟩ :=
    exists_isStationary_inter_of_subset_ordinalDiagUnion hα hS subset_rfl
  exact ⟨γ, hγ.mono Set.inter_subset_right⟩

/-- Pigeonhole principle for stationary sets: any map on a stationary set `S` whose image on `S`
has cardinality strictly less than `Order.cof α` is constant on a stationary subset of `S`. -/
theorem exists_isStationary_preimage_of_card_range_lt_cof {α : Type v} {ι : Type u}
    [LinearOrder α] [WellFoundedLT α] (hα : Order.cof α ≠ ℵ₀) {S : Set α}
    (hS : IsStationary S) {f : α → ι}
    (hcard : Cardinal.lift.{v} #(f '' S) < Cardinal.lift.{u} (Order.cof α)) :
    ∃ i : ι, IsStationary (S ∩ f ⁻¹' {i}) := by
  have hcov : S = ⋃ i : f '' S, (S ∩ f ⁻¹' {i.1}) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨⟨f x, ⟨x, hx, rfl⟩⟩, hx, rfl⟩
    · rintro ⟨_, hx, _⟩
      exact hx
  rw [hcov, isStationary_iUnion_iff hα hcard] at hS
  obtain ⟨i, hi⟩ := hS
  exact ⟨i.1, hi⟩

/-- Pigeonhole principle for stationary sets with codomain of cardinality `< Order.cof α`. -/
theorem exists_isStationary_preimage_of_card_lt_cof {α : Type v} {ι : Type u}
    [LinearOrder α] [WellFoundedLT α] (hα : Order.cof α ≠ ℵ₀) {S : Set α}
    (hS : IsStationary S) (f : α → ι)
    (hι : Cardinal.lift.{v} #ι < Cardinal.lift.{u} (Order.cof α)) :
    ∃ i : ι, IsStationary (S ∩ f ⁻¹' {i}) := by
  have hle : Cardinal.lift.{v} #(f '' S) ≤ Cardinal.lift.{v} #ι := by
    rw [Cardinal.lift_le]
    exact Cardinal.mk_set_le (f '' S)
  exact exists_isStationary_preimage_of_card_range_lt_cof hα hS (hle.trans_lt hι)

/-! ### Section 4: Ulam Matrix and Solovay–Ulam Stationary Partitions -/

private theorem mk_Iio_ord_toType_le_of_succ (μ : Cardinal.{u})
    (β : (Order.succ μ).ord.ToType) :
    #(Set.Iio β) ≤ #μ.ord.ToType := by
  have hlt_ord : β.toOrd.1 < (Order.succ μ).ord := β.toOrd.2
  have hcard_lt : β.toOrd.1.card < Order.succ μ := (Cardinal.lt_ord).mp hlt_ord
  have hcard_le : β.toOrd.1.card ≤ μ := Order.lt_succ_iff.mp hcard_lt
  have hemb : Nonempty (Set.Iio β ↪ β.toOrd.1.ToType) := by
    refine ⟨⟨fun x ↦ Ordinal.ToType.mk ⟨x.1.toOrd.1, ?_⟩, ?_⟩⟩
    · exact Ordinal.ToType.mk.symm.strictMono x.2
    · intro x y hxy
      have hmk_eq : (⟨x.1.toOrd.1, Ordinal.ToType.mk.symm.strictMono x.2⟩ : Set.Iio β.toOrd.1) =
          ⟨y.1.toOrd.1, Ordinal.ToType.mk.symm.strictMono y.2⟩ :=
        Ordinal.ToType.mk.injective hxy
      have hval : x.1.toOrd.1 = y.1.toOrd.1 :=
        congrArg (fun z : Set.Iio β.toOrd.1 ↦ z.1) hmk_eq
      have htoOrd_eq : x.1.toOrd = y.1.toOrd := Subtype.ext hval
      exact Subtype.ext (Ordinal.ToType.mk.symm.injective htoOrd_eq)
  have hmk_le : #(Set.Iio β) ≤ #β.toOrd.1.ToType := (Cardinal.le_def _ _).mpr hemb
  rw [Cardinal.mk_toType] at hmk_le
  rw [Cardinal.mk_ord_toType]
  exact hmk_le.trans hcard_le

/-- For any cardinal `μ` and any `β : (Order.succ μ).ord.ToType`, a chosen injection from the
strict initial segment `Set.Iio β` into `μ.ord.ToType`. -/
noncomputable def succPredecessorInj (μ : Cardinal.{u})
    (β : (Order.succ μ).ord.ToType) : Set.Iio β ↪ μ.ord.ToType :=
  ((Cardinal.le_def _ _).mp (mk_Iio_ord_toType_le_of_succ μ β)).some

/-- The Ulam matrix on a successor cardinal `(Order.succ μ).ord.ToType`: entry `(ξ, α)` consists
of all `β > α` whose chosen predecessor injection sends `α` to `ξ`. -/
noncomputable def succUlamMatrix (μ : Cardinal.{u}) :
    μ.ord.ToType → (Order.succ μ).ord.ToType → Set (Order.succ μ).ord.ToType :=
  fun ξ α ↦ {β | ∃ h : α < β, succPredecessorInj μ β ⟨α, h⟩ = ξ}

/-- Membership characterization for `succUlamMatrix`. -/
@[grind =]
theorem mem_succUlamMatrix_iff {μ : Cardinal.{u}} {ξ : μ.ord.ToType}
    {α β : (Order.succ μ).ord.ToType} :
    β ∈ succUlamMatrix μ ξ α ↔ ∃ h : α < β, succPredecessorInj μ β ⟨α, h⟩ = ξ :=
  Iff.rfl

/-- Each row of the Ulam matrix consists of pairwise disjoint sets. -/
theorem succUlamMatrix_pairwise_disjoint (μ : Cardinal.{u}) (ξ : μ.ord.ToType) :
    Pairwise (fun α₁ α₂ ↦ Disjoint (succUlamMatrix μ ξ α₁) (succUlamMatrix μ ξ α₂)) := by
  intro α₁ α₂ hne
  refine Set.disjoint_left.mpr ?_
  rintro β ⟨h₁, heq₁⟩ ⟨h₂, heq₂⟩
  have hsub : (⟨α₁, h₁⟩ : Set.Iio β) = ⟨α₂, h₂⟩ :=
    (succPredecessorInj μ β).injective (heq₁.trans heq₂.symm)
  exact hne (congrArg Subtype.val hsub)

/-- Each column `α` of the Ulam matrix covers the entire open upper ray `Set.Ioi α`. -/
theorem succUlamMatrix_iUnion_eq_Ioi (μ : Cardinal.{u}) (α : (Order.succ μ).ord.ToType) :
    (⋃ ξ : μ.ord.ToType, succUlamMatrix μ ξ α) = Set.Ioi α := by
  ext β
  simp only [Set.mem_iUnion, mem_succUlamMatrix_iff, Set.mem_Ioi]
  constructor
  · rintro ⟨_, h, _⟩
    exact h
  · intro h
    exact ⟨succPredecessorInj μ β ⟨α, h⟩, h, rfl⟩

/-- **Solovay–Ulam Stationary Partition Theorem for Successor Cardinals**: for every infinite
cardinal `μ` and every stationary subset `S` of `(Order.succ μ).ord.ToType`, there is a partition
of `S` into `(Order.succ μ)`-many pairwise disjoint stationary subsets. -/
theorem solovayUlam_successor_stationaryPartition {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    {S : Set (Order.succ μ).ord.ToType} (hS : IsStationary S) :
    ∃ P : (Order.succ μ).ord.ToType → Set (Order.succ μ).ord.ToType,
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
      (⋃ i, P i) = S ∧
      ∀ i, IsStationary (P i) := by
  classical
  -- Step 1: Set up regularity, cofinality, and cardinality bounds for `κ = Order.succ μ`.
  have hκ_reg : (Order.succ μ).IsRegular := Cardinal.isRegular_succ hμ
  have hκ_uncount : ℵ₀ < Order.succ μ := lt_of_le_of_lt hμ (Order.lt_succ μ)
  have hcof_eq : Order.cof (Order.succ μ).ord.ToType = Order.succ μ := cof_ord_toType_eq hκ_reg
  have hcof_ne : Order.cof (Order.succ μ).ord.ToType ≠ ℵ₀ :=
    cof_ord_toType_ne_aleph0 hκ_reg hκ_uncount
  have : IsRegularCardinalOrder (Order.succ μ).ord.ToType :=
    isRegularCardinalOrder_ord_toType hκ_reg
  have : Nonempty (Order.succ μ).ord.ToType :=
    Cardinal.nonempty_ord_toType hκ_reg.ne_zero
  have hnoTop : NoTopOrder (Order.succ μ).ord.ToType :=
    Order.one_lt_cof_iff.mp (by rw [hcof_eq]; exact one_lt_aleph0.trans hκ_uncount)
  have : NoMaxOrder (Order.succ μ).ord.ToType :=
    (noTopOrder_iff_noMaxOrder _).mp hnoTop
  have hμ_lt_cof : Cardinal.lift.{u} #μ.ord.ToType <
      Cardinal.lift.{u} (Order.cof (Order.succ μ).ord.ToType) := by
    rw [Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_ord_toType, hcof_eq]
    exact Order.lt_succ μ
  -- Step 2: Pick a stationary-fiber row index `ξ α` for each column `α`.
  have hrow : ∀ α : (Order.succ μ).ord.ToType,
      ∃ ξ : μ.ord.ToType, IsStationary (S ∩ succUlamMatrix μ ξ α) := by
    intro α
    have hSIoi : IsStationary (S ∩ Set.Ioi α) :=
      IsStationary.inter_club hcof_ne hS (isClub_Ioi α)
    have hcov : S ∩ Set.Ioi α = ⋃ ξ : μ.ord.ToType, (S ∩ succUlamMatrix μ ξ α) := by
      rw [← succUlamMatrix_iUnion_eq_Ioi μ α, Set.inter_iUnion]
    rw [hcov, isStationary_iUnion_iff hcof_ne hμ_lt_cof] at hSIoi
    exact hSIoi
  choose ξ hξ using hrow
  -- Step 3: Pick a fixed row `ξ₀` occurring on a stationary (hence cofinal) set of columns `I`.
  obtain ⟨ξ₀, hI_stat⟩ := exists_isStationary_preimage_of_card_lt_cof hcof_ne
    (IsStationary.univ (α := (Order.succ μ).ord.ToType)) ξ hμ_lt_cof
  let I : Set (Order.succ μ).ord.ToType := Set.univ ∩ ξ ⁻¹' {ξ₀}
  have hI_cof : IsCofinal I := hI_stat.isCofinal
  let e : (Order.succ μ).ord.ToType ≃o I := Order.enum I hI_cof
  -- Step 4: Form pairwise disjoint stationary pieces `Q i` and absorb the remainder into `P i₀`.
  let Q : (Order.succ μ).ord.ToType → Set (Order.succ μ).ord.ToType :=
    fun i ↦ S ∩ succUlamMatrix μ ξ₀ (e i).1
  have hQ_stat : ∀ i, IsStationary (Q i) := by
    intro i
    have hmem : ξ (e i).1 = ξ₀ := (e i).2.2
    simpa [Q, hmem] using hξ (e i).1
  have hQ_disj : Pairwise (fun i j ↦ Disjoint (Q i) (Q j)) := by
    intro i j hij
    have hval : (e i).1 ≠ (e j).1 := fun h ↦ hij (e.injective (Subtype.ext h))
    exact (succUlamMatrix_pairwise_disjoint μ ξ₀ hval).mono Set.inter_subset_right
      Set.inter_subset_right
  have hQ_sub : ∀ i, Q i ⊆ S := fun _ ↦ Set.inter_subset_left
  let i₀ : (Order.succ μ).ord.ToType := Classical.arbitrary _
  let R : Set (Order.succ μ).ord.ToType := S \ ⋃ j, Q j
  let P : (Order.succ μ).ord.ToType → Set (Order.succ μ).ord.ToType :=
    fun i ↦ if i = i₀ then Q i₀ ∪ R else Q i
  have hR_disj : ∀ j, Disjoint R (Q j) := by
    intro j
    refine Set.disjoint_left.mpr fun x hxR hxQ ↦ hxR.2 (Set.mem_iUnion.mpr ⟨j, hxQ⟩)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i = i₀
    · have hj : j ≠ i₀ := by
        intro h
        exact hij (hi.trans h.symm)
      simp only [P, hi, hj, ↓reduceIte]
      have hij' : i₀ ≠ j := hj.symm
      exact (hQ_disj hij').union_left (hR_disj j)
    · by_cases hj : j = i₀
      · simp only [P, hi, hj, ↓reduceIte]
        have hij' : i ≠ i₀ := hi
        exact (hQ_disj hij').union_right (hR_disj i).symm
      · simp only [P, hi, hj, ↓reduceIte]
        exact hQ_disj hij
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      by_cases h : i = i₀
      · simp only [P, h, ↓reduceIte, Set.mem_union] at hi
        exact hi.elim (fun hx ↦ hQ_sub i₀ hx) (fun hx ↦ hx.1)
      · simp only [P, h, ↓reduceIte] at hi
        exact hQ_sub i hi
    · intro hxS
      by_cases hxU : x ∈ ⋃ j, Q j
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxU
        refine ⟨j, ?_⟩
        by_cases h : j = i₀
        · simp only [P, h, ↓reduceIte, Set.mem_union]
          exact Or.inl (h ▸ hj)
        · simpa [P, h] using hj
      · refine ⟨i₀, ?_⟩
        simp only [P, ↓reduceIte, Set.mem_union]
        exact Or.inr ⟨hxS, hxU⟩
  · intro i
    by_cases h : i = i₀
    · simp only [P, h, ↓reduceIte]
      exact (hQ_stat i₀).mono Set.subset_union_left
    · simpa [P, h] using hQ_stat i

/-- Every successor cardinal `(Order.succ μ).ord.ToType` (`ℵ₀ ≤ μ`) splits into
`Order.succ μ`-many pairwise disjoint stationary sets. -/
theorem solovayUlam_successor_univ_stationaryPartition {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    ∃ P : (Order.succ μ).ord.ToType → Set (Order.succ μ).ord.ToType,
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
      (⋃ i, P i) = Set.univ ∧
      ∀ i, IsStationary (P i) := by
  have : Nonempty (Order.succ μ).ord.ToType :=
    Cardinal.nonempty_ord_toType (Cardinal.isRegular_succ hμ).ne_zero
  exact solovayUlam_successor_stationaryPartition hμ IsStationary.univ

private theorem stationaryPartition_of_eq {κ₁ κ₂ : Cardinal.{u}} (hκ : κ₁ = κ₂)
    (hpart : ∀ S : Set κ₁.ord.ToType, IsStationary S →
      ∃ P : κ₁.ord.ToType → Set κ₁.ord.ToType,
        Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
        (⋃ i, P i) = S ∧
        ∀ i, IsStationary (P i))
    {S : Set κ₂.ord.ToType} (hS : IsStationary S) :
    ∃ P : κ₂.ord.ToType → Set κ₂.ord.ToType,
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
      (⋃ i, P i) = S ∧
      ∀ i, IsStationary (P i) := by
  subst hκ
  exact hpart S hS

/-- Every stationary subset of `(ℵ₁ : Cardinal.{u}).ord.ToType` partitions into `ℵ₁`-many
pairwise disjoint stationary subsets. -/
theorem solovayUlam_alephOne_stationaryPartition
    {S : Set (ℵ₁ : Cardinal.{u}).ord.ToType} (hS : IsStationary S) :
    ∃ P : (ℵ₁ : Cardinal.{u}).ord.ToType → Set (ℵ₁ : Cardinal.{u}).ord.ToType,
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
      (⋃ i, P i) = S ∧
      ∀ i, IsStationary (P i) :=
  stationaryPartition_of_eq Cardinal.succ_aleph0
    (fun _ h ↦ solovayUlam_successor_stationaryPartition le_rfl h) hS

/-- `(ℵ₁ : Cardinal.{u}).ord.ToType` itself partitions into `ℵ₁`-many pairwise disjoint
stationary subsets. -/
theorem solovayUlam_alephOne_univ_stationaryPartition :
    ∃ P : (ℵ₁ : Cardinal.{u}).ord.ToType → Set (ℵ₁ : Cardinal.{u}).ord.ToType,
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
      (⋃ i, P i) = Set.univ ∧
      ∀ i, IsStationary (P i) := by
  have : Nonempty (ℵ₁ : Cardinal.{u}).ord.ToType :=
    Cardinal.nonempty_ord_toType Cardinal.isRegular_aleph_one.ne_zero
  exact solovayUlam_alephOne_stationaryPartition IsStationary.univ

/-! ### Section 5: Limit-Ordinal Clubs and Countable-Cofinality Sharpness -/

/-- In any well-order of uncountable cofinality, the set of successor-limit elements is a club
set. -/
theorem isClub_isSuccLimit {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (hα : ℵ₀ < Order.cof α) :
    IsClub {a : α | Order.IsSuccLimit a} := by
  have : Nonempty α := by
    rw [← Order.cof_ne_zero_iff]
    exact ne_of_gt (lt_trans aleph0_pos hα)
  have hnoTop : NoTopOrder α := Order.one_lt_cof_iff.mp (one_lt_aleph0.trans hα)
  have : NoMaxOrder α := (noTopOrder_iff_noMaxOrder α).mp hnoTop
  rw [isClub_iff]
  refine ⟨fun t ht ht₀ _ x hx ↦ ?_, fun a ↦ ?_⟩
  -- Step 1: Closure under directed suprema of successor-limit elements.
  · refine ⟨?_, fun b hcov ↦ ?_⟩
    · obtain ⟨y, hy⟩ := ht₀
      intro hmin
      have hy_not_min : ¬ IsMin y := (ht hy).not_isMin
      exact hy_not_min (hmin.mono (hx.1 hy))
    · obtain ⟨y, hy, hby, hyx⟩ := hx.exists_between hcov.lt
      rcases lt_or_eq_of_le hyx with hy_lt | rfl
      · exact hcov.2 hby hy_lt
      · exact (ht hy).isSuccPrelimit b hcov
  -- Step 2: Cofinality by taking the least upper bound of a strictly increasing `ω`-sequence.
  · choose next hnext using fun b : α ↦ exists_gt b
    let g : ℕ → α := fun n ↦ next^[n] a
    have hg_mono : StrictMono g := by
      apply strictMono_nat_of_lt_succ
      intro n
      change next^[n] a < next^[n + 1] a
      rw [Function.iterate_succ_apply']
      exact hnext _
    have hg_bdd : BddAbove (Set.range g) := by
      refine BddAbove.of_not_isCofinal fun hcof ↦ ?_
      have hle : Order.cof α ≤ #(Set.range g) := Order.cof_le hcof
      have hcard : #(Set.range g) ≤ ℵ₀ := by
        simpa using Cardinal.mk_range_le_lift (f := g)
      exact not_lt_of_ge (hle.trans hcard) hα
    let U : Set α := {u | ∀ n, g n ≤ u}
    have hU_ne : U.Nonempty := by
      obtain ⟨u, hu⟩ := hg_bdd
      exact ⟨u, fun n ↦ hu ⟨n, rfl⟩⟩
    let x : α := WellFounded.min (wellFounded_lt (α := α)) U hU_ne
    have hx_mem : x ∈ U := WellFounded.min_mem (wellFounded_lt (α := α)) U hU_ne
    have hx_lub : IsLUB (Set.range g) x := by
      refine ⟨?_, fun u hu ↦ ?_⟩
      · rintro _ ⟨n, rfl⟩
        exact hx_mem n
      · have hu_mem : u ∈ U := fun n ↦ hu ⟨n, rfl⟩
        exact not_lt.mp (WellFounded.not_lt_min (wellFounded_lt (α := α)) U hu_mem)
    refine ⟨x, ⟨?_, fun b hcov ↦ ?_⟩, hx_mem 0⟩
    · intro hmin
      have h01 : g 0 < g 1 := hg_mono Nat.zero_lt_one
      have h1x : g 1 ≤ x := hx_mem 1
      have h0x : g 0 < x := lt_of_lt_of_le h01 h1x
      exact not_lt_of_ge (hmin h0x.le) h0x
    · obtain ⟨_, ⟨n, rfl⟩, hbn, _⟩ := hx_lub.exists_between hcov.lt
      have hgn_lt : g n < x :=
        lt_of_lt_of_le (hg_mono (Nat.lt_succ_self n)) (hx_mem (n + 1))
      exact hcov.2 hbn hgn_lt

/-- In `(ℵ₁ : Cardinal.{u}).ord.ToType`, the successor-limit elements form a club set. -/
theorem isClub_isSuccLimit_alephOne :
    IsClub {a : (ℵ₁ : Cardinal.{u}).ord.ToType | Order.IsSuccLimit a} := by
  have hcof : ℵ₀ < Order.cof (ℵ₁ : Cardinal.{u}).ord.ToType := by
    rw [cof_ord_toType_eq Cardinal.isRegular_aleph_one]
    exact Cardinal.aleph0_lt_aleph_one
  exact isClub_isSuccLimit hcof

/-- In `(ℵ₁ : Cardinal.{u}).ord.ToType`, the successor-limit elements form a stationary set. -/
theorem isStationary_isSuccLimit_alephOne :
    IsStationary {a : (ℵ₁ : Cardinal.{u}).ord.ToType | Order.IsSuccLimit a} := by
  have : Nonempty (ℵ₁ : Cardinal.{u}).ord.ToType :=
    Cardinal.nonempty_ord_toType Cardinal.isRegular_aleph_one.ne_zero
  have hcof_ne : Order.cof (ℵ₁ : Cardinal.{u}).ord.ToType ≠ ℵ₀ :=
    cof_ord_toType_ne_aleph0 Cardinal.isRegular_aleph_one Cardinal.aleph0_lt_aleph_one
  exact isClub_isSuccLimit_alephOne.isStationary hcof_ne

/-- Every proper initial segment `Set.Iio a` in any linear order is nonstationary. -/
theorem not_isStationary_Iio {α : Type*} [LinearOrder α] (a : α) :
    ¬ IsStationary (Set.Iio a) := by
  rw [not_isStationary_iff]
  refine ⟨Set.Ici a, isClub_Ici a, ?_⟩
  exact Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx2 hx1

/-- Every proper initial segment `Set.Iio a` in `(ℵ₁ : Cardinal.{u}).ord.ToType` is
nonstationary. -/
theorem not_isStationary_Iio_alephOne (a : (ℵ₁ : Cardinal.{u}).ord.ToType) :
    ¬ IsStationary (Set.Iio a) :=
  not_isStationary_Iio a

private theorem dirSupClosed_nat (s : Set ℕ) : DirSupClosed s := by
  intro t ht ht₀ _ x hx
  by_contra hxn
  have hlt : ∀ y ∈ t, y < x := fun y hy ↦ lt_of_le_of_ne (hx.1 hy) (fun h ↦ hxn (h ▸ ht hy))
  obtain ⟨y₀, hy₀⟩ := ht₀
  have hx_pos : 0 < x := lt_of_le_of_lt (Nat.zero_le y₀) (hlt y₀ hy₀)
  have hle_pred : ∀ y ∈ t, y ≤ x - 1 := fun y hy ↦ Nat.le_sub_one_of_lt (hlt y hy)
  have hx_le : x ≤ x - 1 := hx.2 hle_pred
  omega

/-- Sharpness on `ℕ` (`Order.cof ℕ = ℵ₀`): the even natural numbers form a club set. -/
theorem isClub_even_nat : IsClub {n : ℕ | Even n} := by
  rw [isClub_iff]
  refine ⟨dirSupClosed_nat _, fun m ↦ ⟨2 * m, even_two_mul m, by omega⟩⟩

/-- Sharpness on `ℕ` (`Order.cof ℕ = ℵ₀`): the odd natural numbers form a club set. -/
theorem isClub_odd_nat : IsClub {n : ℕ | Odd n} := by
  rw [isClub_iff]
  refine ⟨dirSupClosed_nat _, fun m ↦ ⟨2 * m + 1, odd_two_mul_add_one m, by omega⟩⟩

/-- The even and odd natural numbers are disjoint. -/
theorem disjoint_even_odd_nat : Disjoint {n : ℕ | Even n} {n : ℕ | Odd n} := by
  refine Set.disjoint_left.mpr fun _ heven hodd ↦ ?_
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- Sharpness counterexample for club intersection: on `ℕ`, the intersection of the two club sets
of even and odd numbers is empty and hence not a club set. -/
theorem not_isClub_inter_even_odd_nat :
    ¬ IsClub ({n : ℕ | Even n} ∩ {n : ℕ | Odd n}) := by
  intro h
  obtain ⟨n, heven, hodd⟩ := h.nonempty
  exact Set.disjoint_left.mp disjoint_even_odd_nat heven hodd

/-- Sharpness counterexample: on `ℕ`, the club set of even numbers is not stationary because it is
disjoint from the club set of odd numbers. -/
theorem not_isStationary_even_nat :
    ¬ IsStationary {n : ℕ | Even n} := by
  rw [not_isStationary_iff]
  exact ⟨{n : ℕ | Odd n}, isClub_odd_nat, disjoint_even_odd_nat⟩

/-- On `ℕ`, the positive natural numbers `Set.Ioi 0` form a stationary set. -/
theorem isStationary_Ioi_zero_nat :
    IsStationary (Set.Ioi (0 : ℕ)) := by
  intro C hC
  obtain ⟨n, hnC, hn1⟩ := hC.isCofinal 1
  exact ⟨n, lt_of_lt_of_le Nat.zero_lt_one hn1, hnC⟩

/-- The predecessor map `Nat.pred` is strictly regressive on `Set.Ioi (0 : ℕ)`. -/
theorem nat_pred_regressive_on_Ioi_zero :
    ∀ n ∈ Set.Ioi (0 : ℕ), Nat.pred n < n :=
  fun _ hn ↦ Nat.pred_lt (Nat.ne_of_gt hn)

/-- Sharpness counterexample for Fodor's lemma: on `ℕ` (`Order.cof ℕ = ℵ₀`), the regressive
function `Nat.pred` on the stationary set `Set.Ioi 0` has no stationary fiber. -/
theorem not_isStationary_nat_pred_fiber (m : ℕ) :
    ¬ IsStationary (Set.Ioi (0 : ℕ) ∩ Nat.pred ⁻¹' {m}) := by
  rw [not_isStationary_iff]
  refine ⟨Set.Ici (m + 2), isClub_Ici (m + 2), ?_⟩
  refine Set.disjoint_left.mpr fun n ⟨_, hn_eq⟩ hn_ge ↦ ?_
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Nat.pred_eq_sub_one] at hn_eq
  simp only [Set.mem_Ici] at hn_ge
  omega

end PaperLib.SetTheory.Club
