module

public import PaperLib.Order.Filter.OrderedUnion.Hindman
public import PaperLib.Order.Filter.OrderedUnion.Spread
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom

import Mathlib.Data.Finset.Sort

/-!
# Ordered-Union, Stable, and Selective Ultrafilters on $\mathrm{FIN}$

This module develops ordered-union ultrafilters (`PaperLib.Ultrafilter.IsOrderedUnion`), stable
ordered-union ultrafilters (`PaperLib.Ultrafilter.IsStableOrderedUnion`), and selective
ordered-union ultrafilters (`PaperLib.Ultrafilter.IsSelectiveOrderedUnion`) on the space
$\mathrm{FIN}$ (`PaperLib.Order.FinNat`) of nonempty finite subsets of $\mathbb{N}$
(Blass, 1987 `[MR891244]`):

1. **Core ordered-union predicates and basic API**:
   - `PaperLib.Ultrafilter.IsOrderedUnion`: every $S \in U$ contains `A.span` for some
     `A : FinBlockSeq` with `A.span ∈ U`.
   - `PaperLib.Ultrafilter.IsStableOrderedUnion`: `IsOrderedUnion U` and every countable sequence
     `A : ℕ → FinBlockSeq` with `(A n).span ∈ U` admits a `leStar`-diagonal `B : FinBlockSeq`
     with `B.span ∈ U`.
   - `PaperLib.Ultrafilter.IsSelectiveOrderedUnion`: `IsOrderedUnion U` and every prefix-indexed
     family `A : FinBlockPrefix → FinBlockSeq` with `(A a).span ∈ U` admits `B` with `B.span ∈ U`
     such that `B.tailAfterPrefix a ≤ A a` whenever `a.leSeq B`.
   - Automatic tail-cofinality (`IsOrderedUnion.eventually_lt_min_mem`), freeness, non-principality
     (`not_isOrderedUnion_pure`), span refinement (`IsOrderedUnion.exists_span_mem_le`),
     monochromatic refinement (`IsOrderedUnion.exists_le_monochromatic`), and tail membership
     (`tailAfter_span_mem`, `tailAfterPrefix_span_mem`).
2. **Interval-gap property and Blass's Stability $\iff$ Selectivity theorem**:
   - `PaperLib.Ultrafilter.IsOrderedUnion.exists_span_mem_lt_gap`: every ordered-union ultrafilter
     admits arbitrarily fast-growing gaps `f (B.maxAt n) < B.minAt (n + 1)`, proved directly in
     $\mathrm{ZFC}$ via a parity-of-runs coloring without Milliken–Taylor.
   - `PaperLib.Ultrafilter.IsStableOrderedUnion.isSelectiveOrderedUnion`,
     `PaperLib.Ultrafilter.IsSelectiveOrderedUnion.isStableOrderedUnion`, and
     `PaperLib.Ultrafilter.isStableOrderedUnion_iff_isSelectiveOrderedUnion`.
3. **Min and Max projections to `Ultrafilter ℕ`**:
   - `PaperLib.Ultrafilter.minMap` (`U.map FinNat.min`) and `PaperLib.Ultrafilter.maxMap`
     (`U.map FinNat.max`).
   - Every ordered-union ultrafilter projects via `minMap` and `maxMap` to distinct selective
     ultrafilters (and hence $p$-points, $q$-points, and spread ultrafilters) on $\mathbb{N}$
     (`IsOrderedUnion.isSelective_minMap`, `IsOrderedUnion.isSelective_maxMap`,
     `IsOrderedUnion.isQPoint_minMap`, `IsOrderedUnion.isQPoint_maxMap`,
     `IsOrderedUnion.isSpread_minMap`, `IsOrderedUnion.isSpread_maxMap`,
     `IsOrderedUnion.minMap_ne_maxMap`, with corollaries `IsStableOrderedUnion.isSelective_minMap`
     and `IsStableOrderedUnion.isSelective_maxMap`).
4. **Existence under the Continuum Hypothesis (`𝔠 = ℵ₁`)**:
   - `PaperLib.Ultrafilter.exists_isStableOrderedUnion_of_continuum_eq_aleph_one`,
     `PaperLib.Ultrafilter.exists_isSelectiveOrderedUnion_of_continuum_eq_aleph_one`,
     `PaperLib.Ultrafilter.exists_isOrderedUnion_of_continuum_eq_aleph_one`, and
     `PaperLib.Ultrafilter.exists_isStableOrderedUnion_of_continuumHypothesis`.

## Main declarations

- `PaperLib.Ultrafilter.IsOrderedUnion`, `PaperLib.Ultrafilter.IsStableOrderedUnion`,
  `PaperLib.Ultrafilter.IsSelectiveOrderedUnion`.
- `PaperLib.Ultrafilter.IsOrderedUnion.exists_span_mem_le`,
  `PaperLib.Ultrafilter.IsOrderedUnion.exists_le_monochromatic`,
  `PaperLib.Ultrafilter.IsOrderedUnion.eventually_lt_min_mem`,
  `PaperLib.Ultrafilter.IsOrderedUnion.tailAfter_span_mem`,
  `PaperLib.Ultrafilter.IsOrderedUnion.tailAfterPrefix_span_mem`,
  `PaperLib.Ultrafilter.IsOrderedUnion.le_cofinite`, `PaperLib.Ultrafilter.IsOrderedUnion.isFree`,
  `PaperLib.Ultrafilter.not_isOrderedUnion_pure`.
- `PaperLib.Ultrafilter.IsOrderedUnion.exists_span_mem_lt_gap`,
  `PaperLib.Ultrafilter.IsStableOrderedUnion.isSelectiveOrderedUnion`,
  `PaperLib.Ultrafilter.IsSelectiveOrderedUnion.isStableOrderedUnion`,
  `PaperLib.Ultrafilter.isStableOrderedUnion_iff_isSelectiveOrderedUnion`.
- `PaperLib.Ultrafilter.minMap`, `PaperLib.Ultrafilter.maxMap`,
  `PaperLib.Ultrafilter.IsOrderedUnion.isQPoint_minMap`,
  `PaperLib.Ultrafilter.IsOrderedUnion.isQPoint_maxMap`,
  `PaperLib.Ultrafilter.IsOrderedUnion.isSpread_minMap`,
  `PaperLib.Ultrafilter.IsOrderedUnion.isSpread_maxMap`,
  `PaperLib.Ultrafilter.IsOrderedUnion.minMap_ne_maxMap`,
  `PaperLib.Ultrafilter.IsOrderedUnion.isSelective_minMap`,
  `PaperLib.Ultrafilter.IsOrderedUnion.isSelective_maxMap`,
  `PaperLib.Ultrafilter.IsStableOrderedUnion.isSelective_minMap`,
  `PaperLib.Ultrafilter.IsStableOrderedUnion.isSelective_maxMap`.
- `PaperLib.Ultrafilter.exists_isStableOrderedUnion_of_continuum_eq_aleph_one`,
  `PaperLib.Ultrafilter.exists_isSelectiveOrderedUnion_of_continuum_eq_aleph_one`,
  `PaperLib.Ultrafilter.exists_isOrderedUnion_of_continuum_eq_aleph_one`,
  `PaperLib.Ultrafilter.exists_isStableOrderedUnion_of_continuumHypothesis`.
-/

public section

open Filter Set
open scoped Cardinal

namespace PaperLib.Ultrafilter

open PaperLib.Order _root_.Ultrafilter

/-! ### 1. Core Ordered-Union Predicates and Basic API -/

section CoreDefs

/-- An ultrafilter `U` on `PaperLib.Order.FinNat` is an *ordered-union ultrafilter* if every
`S ∈ U` contains the span `A.span` of some infinite block sequence `A : FinBlockSeq` with
`A.span ∈ U`. -/
@[expose] def IsOrderedUnion (U : Ultrafilter FinNat) : Prop :=
  ∀ S ∈ U, ∃ A : FinBlockSeq, A.span ∈ U ∧ A.span ⊆ S

/-- Definitional unfolding of `PaperLib.Ultrafilter.IsOrderedUnion`. -/
lemma isOrderedUnion_def (U : Ultrafilter FinNat) :
    IsOrderedUnion U = (∀ S ∈ U, ∃ A : FinBlockSeq, A.span ∈ U ∧ A.span ⊆ S) := rfl

/-- Logical equivalence unfolding `PaperLib.Ultrafilter.IsOrderedUnion`. -/
@[grind =]
lemma isOrderedUnion_iff {U : Ultrafilter FinNat} :
    IsOrderedUnion U ↔ ∀ S ∈ U, ∃ A : FinBlockSeq, A.span ∈ U ∧ A.span ⊆ S := Iff.rfl

/-- An ordered-union ultrafilter `U` on `PaperLib.Order.FinNat` is *stable* if every countable
sequence `A : ℕ → FinBlockSeq` with `(A n).span ∈ U` admits `B : FinBlockSeq` with `B.span ∈ U`
and `B.leStar (A n)` for all `n`. -/
@[expose] def IsStableOrderedUnion (U : Ultrafilter FinNat) : Prop :=
  IsOrderedUnion U ∧
    ∀ A : ℕ → FinBlockSeq, (∀ n : ℕ, (A n).span ∈ U) →
      ∃ B : FinBlockSeq, B.span ∈ U ∧ ∀ n : ℕ, B.leStar (A n)

/-- Definitional unfolding of `PaperLib.Ultrafilter.IsStableOrderedUnion`. -/
lemma isStableOrderedUnion_def (U : Ultrafilter FinNat) :
    IsStableOrderedUnion U =
      (IsOrderedUnion U ∧
        ∀ A : ℕ → FinBlockSeq, (∀ n : ℕ, (A n).span ∈ U) →
          ∃ B : FinBlockSeq, B.span ∈ U ∧ ∀ n : ℕ, B.leStar (A n)) := rfl

/-- Logical equivalence unfolding `PaperLib.Ultrafilter.IsStableOrderedUnion`. -/
@[grind =]
lemma isStableOrderedUnion_iff {U : Ultrafilter FinNat} :
    IsStableOrderedUnion U ↔
      (IsOrderedUnion U ∧
        ∀ A : ℕ → FinBlockSeq, (∀ n : ℕ, (A n).span ∈ U) →
          ∃ B : FinBlockSeq, B.span ∈ U ∧ ∀ n : ℕ, B.leStar (A n)) := Iff.rfl

/-- Every stable ordered-union ultrafilter is an ordered-union ultrafilter. -/
lemma IsStableOrderedUnion.isOrderedUnion {U : Ultrafilter FinNat}
    (hU : IsStableOrderedUnion U) : IsOrderedUnion U := hU.1

/-- An ordered-union ultrafilter `U` on `PaperLib.Order.FinNat` is *selective* if every
prefix-indexed family `A : FinBlockPrefix → FinBlockSeq` with `(A a).span ∈ U` admits
`B : FinBlockSeq` with `B.span ∈ U` and `B.tailAfterPrefix a ≤ A a` whenever `a.leSeq B`. -/
@[expose] def IsSelectiveOrderedUnion (U : Ultrafilter FinNat) : Prop :=
  IsOrderedUnion U ∧
    ∀ A : FinBlockPrefix → FinBlockSeq, (∀ a : FinBlockPrefix, (A a).span ∈ U) →
      ∃ B : FinBlockSeq, B.span ∈ U ∧ ∀ a : FinBlockPrefix, a.leSeq B → B.tailAfterPrefix a ≤ A a

/-- Definitional unfolding of `PaperLib.Ultrafilter.IsSelectiveOrderedUnion`. -/
lemma isSelectiveOrderedUnion_def (U : Ultrafilter FinNat) :
    IsSelectiveOrderedUnion U =
      (IsOrderedUnion U ∧
        ∀ A : FinBlockPrefix → FinBlockSeq, (∀ a : FinBlockPrefix, (A a).span ∈ U) →
          ∃ B : FinBlockSeq, B.span ∈ U ∧
            ∀ a : FinBlockPrefix, a.leSeq B → B.tailAfterPrefix a ≤ A a) := rfl

/-- Logical equivalence unfolding `PaperLib.Ultrafilter.IsSelectiveOrderedUnion`. -/
@[grind =]
lemma isSelectiveOrderedUnion_iff {U : Ultrafilter FinNat} :
    IsSelectiveOrderedUnion U ↔
      (IsOrderedUnion U ∧
        ∀ A : FinBlockPrefix → FinBlockSeq, (∀ a : FinBlockPrefix, (A a).span ∈ U) →
          ∃ B : FinBlockSeq, B.span ∈ U ∧
            ∀ a : FinBlockPrefix, a.leSeq B → B.tailAfterPrefix a ≤ A a) := Iff.rfl

/-- Every selective ordered-union ultrafilter is an ordered-union ultrafilter. -/
lemma IsSelectiveOrderedUnion.isOrderedUnion {U : Ultrafilter FinNat}
    (hU : IsSelectiveOrderedUnion U) : IsOrderedUnion U := hU.1

/-- Inside any ordered-union ultrafilter `U`, any `A` with `A.span ∈ U` and any `S ∈ U` admit
a refinement `B ≤ A` with `B.span ∈ U` and `B.span ⊆ S`. -/
theorem IsOrderedUnion.exists_span_mem_le {U : Ultrafilter FinNat} (hU : IsOrderedUnion U)
    {A : FinBlockSeq} (hA : A.span ∈ U) {S : Set FinNat} (hS : S ∈ U) :
    ∃ B : FinBlockSeq, B ≤ A ∧ B.span ∈ U ∧ B.span ⊆ S := by
  obtain ⟨B, hBU, hBsub⟩ := hU (S ∩ A.span) (Filter.inter_mem hS hA)
  exact ⟨B, FinBlockSeq.le_iff_span_subset.mpr (hBsub.trans Set.inter_subset_right),
    hBU, hBsub.trans Set.inter_subset_left⟩

/-- Inside any ordered-union ultrafilter `U`, every `A` with `A.span ∈ U` and subset `S ⊆ FinNat`
admit `B ≤ A` with `B.span ∈ U` monochromatic for `S` (`B.span ⊆ S` or `Disjoint B.span S`). -/
theorem IsOrderedUnion.exists_le_monochromatic {U : Ultrafilter FinNat} (hU : IsOrderedUnion U)
    {A : FinBlockSeq} (hA : A.span ∈ U) (S : Set FinNat) :
    ∃ B : FinBlockSeq, B ≤ A ∧ B.span ∈ U ∧ (B.span ⊆ S ∨ Disjoint B.span S) := by
  rcases U.mem_or_compl_mem S with hS | hSc
  · obtain ⟨B, hBA, hBU, hsub⟩ := hU.exists_span_mem_le hA hS
    exact ⟨B, hBA, hBU, Or.inl hsub⟩
  · obtain ⟨B, hBA, hBU, hsub⟩ := hU.exists_span_mem_le hA hSc
    exact ⟨B, hBA, hBU, Or.inr (Set.subset_compl_iff_disjoint_right.mp hsub)⟩

/-- Every ordered-union ultrafilter `U` on `FinNat` is automatically tail-cofinal:
`{a : FinNat | n < a.min} ∈ U` for every `n : ℕ`. -/
theorem IsOrderedUnion.eventually_lt_min_mem {U : Ultrafilter FinNat} (hU : IsOrderedUnion U)
    (n : ℕ) : {a : FinNat | n < a.min} ∈ U := by
  rcases U.mem_or_compl_mem {a : FinNat | n < a.min} with hmem | hcompl
  · exact hmem
  · obtain ⟨A, _, hAsub⟩ := hU _ hcompl
    have hlt : n < (A.blockFinNat (n + 1)).min := by
      have hmin : n + 1 ≤ A.minAt (n + 1) := A.le_minAt (n + 1)
      rw [FinBlockSeq.minAt_def] at hmin
      omega
    exact False.elim (hAsub (A.blockFinNat_mem_span (n + 1)) hlt)

/-- Every ordered-union ultrafilter belongs to `PaperLib.Order.tailCofinalUltrafilters`. -/
theorem IsOrderedUnion.mem_tailCofinalUltrafilters {U : Ultrafilter FinNat}
    (hU : IsOrderedUnion U) : U ∈ tailCofinalUltrafilters :=
  mem_tailCofinalUltrafilters_iff.mpr hU.eventually_lt_min_mem

/-- For an ordered-union ultrafilter `U`, if `A.span ∈ U` then `(A.tailAfter n).span ∈ U`. -/
theorem IsOrderedUnion.tailAfter_span_mem {U : Ultrafilter FinNat} (hU : IsOrderedUnion U)
    {A : FinBlockSeq} (hA : A.span ∈ U) (n : ℕ) : (A.tailAfter n).span ∈ U := by
  refine Filter.mem_of_superset (Filter.inter_mem hA (hU.eventually_lt_min_mem n)) ?_
  intro s hs
  exact A.mem_span_tailAfter_iff_lt_min.mpr hs

/-- For an ordered-union ultrafilter `U`, if `A.span ∈ U` and `a : FinBlockPrefix`, then
`(A.tailAfterPrefix a).span ∈ U`. -/
theorem IsOrderedUnion.tailAfterPrefix_span_mem {U : Ultrafilter FinNat} (hU : IsOrderedUnion U)
    {A : FinBlockSeq} (hA : A.span ∈ U) (a : FinBlockPrefix) :
    (A.tailAfterPrefix a).span ∈ U := by
  let M : ℕ := a.toList.foldr (fun t acc ↦ max (t.sup id) acc) 0
  have hM : ∀ t ∈ a.toList, ∀ x ∈ t, x ≤ M := by
    have haux : ∀ (l : List (Finset ℕ)) (t : Finset ℕ), t ∈ l → ∀ x ∈ t,
        x ≤ l.foldr (fun s acc ↦ max (s.sup id) acc) 0 := by
      intro l
      induction l with
      | nil => intro t ht; simp at ht
      | cons s l ih =>
        intro t ht x hx
        simp only [List.mem_cons] at ht
        rcases ht with rfl | htl
        · exact le_trans (Finset.le_sup (f := id) hx) (le_max_left _ _)
        · exact le_trans (ih t htl x hx) (le_max_right _ _)
    exact haux a.toList
  refine Filter.mem_of_superset (Filter.inter_mem hA (hU.eventually_lt_min_mem M)) ?_
  intro s ⟨hsA, hsM⟩
  refine A.mem_span_tailAfterPrefix_iff.mpr ⟨hsA, fun t ht x hx y hy ↦ ?_⟩
  exact (hM t ht x hx).trans_lt (hsM.trans_le (s.min_le hy))

/-- Every ordered-union ultrafilter on `FinNat` refines `Filter.cofinite`. -/
theorem IsOrderedUnion.le_cofinite {U : Ultrafilter FinNat} (hU : IsOrderedUnion U) :
    (U : Filter FinNat) ≤ Filter.cofinite := by
  classical
  intro S hS
  have hfin : Sᶜ.Finite := Filter.mem_cofinite.mp hS
  let M : ℕ := hfin.toFinset.sup FinNat.min
  refine Filter.mem_of_superset (hU.eventually_lt_min_mem M) fun a ha ↦ ?_
  by_contra haS
  have haM : a.min ≤ M := Finset.le_sup (f := FinNat.min) (hfin.mem_toFinset.mpr haS)
  exact ha.not_ge haM

/-- Every ordered-union ultrafilter on `FinNat` is free (`Ultrafilter.IsFree`). -/
theorem IsOrderedUnion.isFree {U : Ultrafilter FinNat} (hU : IsOrderedUnion U) : U.IsFree :=
  (isFree_iff U).mpr hU.le_cofinite

/-- No principal ultrafilter `pure a` on `FinNat` is an ordered-union ultrafilter. -/
theorem not_isOrderedUnion_pure (a : FinNat) : ¬ IsOrderedUnion (pure a : Ultrafilter FinNat) :=
  fun h ↦ not_isFree_pure a h.isFree

end CoreDefs

/-! ### 2. Interval-Gap Property and Stability $\iff$ Selectivity -/

section StabilitySelectivity

private lemma runs_nonempty_pos (idx : ℕ → ℕ) (a : FinNat) :
    1 ≤ ((a.1.image idx).filter (fun k ↦ k + 1 ∉ a.1.image idx)).card := by
  have himg : (a.1.image idx).Nonempty := a.2.image idx
  let m : ℕ := (a.1.image idx).max' himg
  have hm_mem : m ∈ a.1.image idx := Finset.max'_mem _ himg
  have hm_not : m + 1 ∉ a.1.image idx := fun h ↦
    (Nat.lt_succ_self m).not_ge (Finset.le_max' _ _ h)
  exact Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨hm_mem, hm_not⟩⟩

private lemma runs_union_of_gap {idx : ℕ → ℕ} (hidx : Monotone idx) {a b : FinNat}
    (hgap : idx a.max + 1 < idx b.min) :
    (((a.union b).1.image idx).filter (fun k ↦ k + 1 ∉ (a.union b).1.image idx)).card =
      ((a.1.image idx).filter (fun k ↦ k + 1 ∉ a.1.image idx)).card +
      ((b.1.image idx).filter (fun k ↦ k + 1 ∉ b.1.image idx)).card := by
  let Ia : Finset ℕ := a.1.image idx
  let Ib : Finset ℕ := b.1.image idx
  let Ra : Finset ℕ := Ia.filter (fun k ↦ k + 1 ∉ Ia)
  let Rb : Finset ℕ := Ib.filter (fun k ↦ k + 1 ∉ Ib)
  have hIa_le : ∀ k ∈ Ia, k ≤ idx a.max := fun k hk ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    exact hidx (a.le_max hx)
  have hIb_ge : ∀ k ∈ Ib, idx b.min ≤ k := fun k hk ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
    exact hidx (b.min_le hy)
  have hunion : (a.union b).1.image idx = Ia ∪ Ib := by
    rw [FinNat.coe_union, Finset.image_union]
  have hfilter : (Ia ∪ Ib).filter (fun k ↦ k + 1 ∉ Ia ∪ Ib) = Ra ∪ Rb := by
    ext k
    simp only [Ra, Rb, Finset.mem_filter, Finset.mem_union, not_or]
    constructor
    · rintro ⟨hkIa | hkIb, hna, hnb⟩
      · exact Or.inl ⟨hkIa, hna⟩
      · exact Or.inr ⟨hkIb, hnb⟩
    · rintro (⟨hkIa, hna⟩ | ⟨hkIb, hnb⟩)
      · refine ⟨Or.inl hkIa, hna, fun hkIb ↦ ?_⟩
        have h1 := hIa_le k hkIa
        have h2 := hIb_ge (k + 1) hkIb
        omega
      · refine ⟨Or.inr hkIb, fun hkIa ↦ ?_, hnb⟩
        have h1 := hIb_ge k hkIb
        have h2 := hIa_le (k + 1) hkIa
        omega
  have hdisj : Disjoint Ra Rb := by
    rw [Finset.disjoint_left]
    intro k hkRa hkRb
    have h1 := hIa_le k (Finset.mem_filter.mp hkRa).1
    have h2 := hIb_ge k (Finset.mem_filter.mp hkRb).1
    omega
  rw [hunion, hfilter, Finset.card_union_of_disjoint hdisj]

private lemma runs_union_of_adj {idx : ℕ → ℕ} (hidx : Monotone idx) {a b : FinNat}
    (hle : idx a.max ≤ idx b.min) (hadj : idx b.min ≤ idx a.max + 1) :
    (((a.union b).1.image idx).filter (fun k ↦ k + 1 ∉ (a.union b).1.image idx)).card =
      ((a.1.image idx).filter (fun k ↦ k + 1 ∉ a.1.image idx)).card +
      ((b.1.image idx).filter (fun k ↦ k + 1 ∉ b.1.image idx)).card - 1 := by
  let Ia : Finset ℕ := a.1.image idx
  let Ib : Finset ℕ := b.1.image idx
  let Ra : Finset ℕ := Ia.filter (fun k ↦ k + 1 ∉ Ia)
  let Rb : Finset ℕ := Ib.filter (fun k ↦ k + 1 ∉ Ib)
  let ma : ℕ := idx a.max
  let mb : ℕ := idx b.min
  have hma_mem : ma ∈ Ia := Finset.mem_image.mpr ⟨a.max, a.max_mem, rfl⟩
  have hmb_mem : mb ∈ Ib := Finset.mem_image.mpr ⟨b.min, b.min_mem, rfl⟩
  have hIa_le : ∀ k ∈ Ia, k ≤ ma := fun k hk ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    exact hidx (a.le_max hx)
  have hIb_ge : ∀ k ∈ Ib, mb ≤ k := fun k hk ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
    exact hidx (b.min_le hy)
  have hma_Ra : ma ∈ Ra := Finset.mem_filter.mpr ⟨hma_mem, fun h ↦ by
    have := hIa_le (ma + 1) h; omega⟩
  have hunion : (a.union b).1.image idx = Ia ∪ Ib := by
    rw [FinNat.coe_union, Finset.image_union]
  have hfilter : (Ia ∪ Ib).filter (fun k ↦ k + 1 ∉ Ia ∪ Ib) = Ra.erase ma ∪ Rb := by
    ext k
    simp only [Ra, Rb, Finset.mem_filter, Finset.mem_union, Finset.mem_erase, not_or]
    constructor
    · rintro ⟨hkIa | hkIb, hna, hnb⟩
      · by_cases hkma : k = ma
        · subst hkma
          have heq : ma = mb := by
            by_contra hne
            have hmb_eq : mb = ma + 1 := by omega
            exact hnb (hmb_eq ▸ hmb_mem)
          exact Or.inr ⟨heq ▸ hmb_mem, hnb⟩
        · exact Or.inl ⟨hkma, hkIa, hna⟩
      · exact Or.inr ⟨hkIb, hnb⟩
    · rintro (⟨hkne, hkIa, hna⟩ | ⟨hkIb, hnb⟩)
      · refine ⟨Or.inl hkIa, hna, fun hkIb ↦ ?_⟩
        have h1 := hIa_le k hkIa
        have h2 := hIb_ge (k + 1) hkIb
        have hkeq : k + 1 = ma := by omega
        exact hna (hkeq ▸ hma_mem)
      · refine ⟨Or.inr hkIb, fun hkIa ↦ ?_, hnb⟩
        have h1 := hIb_ge k hkIb
        have h2 := hIa_le (k + 1) hkIa
        omega
  have hdisj : Disjoint (Ra.erase ma) Rb := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have hkne := (Finset.mem_erase.mp hk1).1
    have h1 := hIa_le k (Finset.mem_filter.mp (Finset.mem_erase.mp hk1).2).1
    have h2 := hIb_ge k (Finset.mem_filter.mp hk2).1
    omega
  rw [hunion, hfilter, Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hma_Ra]
  have hpos : 1 ≤ Ra.card := Finset.card_pos.mpr ⟨ma, hma_Ra⟩
  dsimp only [Ra, Rb, Ia, Ib] at hpos ⊢
  omega

/-- **Interval-Gap Property**: for any ordered-union ultrafilter `U`, any `A : FinBlockSeq` with
`A.span ∈ U`, and any function `f : ℕ → ℕ`, there exists `B ≤ A` with `B.span ∈ U` such that
`f (B.maxAt n) < B.minAt (n + 1)` for every `n : ℕ`. -/
theorem IsOrderedUnion.exists_span_mem_lt_gap {U : Ultrafilter FinNat} (hU : IsOrderedUnion U)
    {A : FinBlockSeq} (hA : A.span ∈ U) (f : ℕ → ℕ) :
    ∃ B : FinBlockSeq, B ≤ A ∧ B.span ∈ U ∧ ∀ n : ℕ, f (B.maxAt n) < B.minAt (n + 1) := by
  classical
  let b : ℕ → ℕ := Nat.rec (motive := fun _ ↦ ℕ) 0 fun _ prev ↦
    max (prev + 1) ((Finset.Iic prev).sup f + 1)
  have hb_strict : StrictMono b := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hb_f : ∀ k x : ℕ, x ≤ b k → f x < b (k + 1) := fun k x hx ↦
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := f) (Finset.mem_Iic.mpr hx)))
      (le_max_right _ _)
  have hex_b : ∀ x : ℕ, ∃ k : ℕ, x < b k := fun x ↦
    ⟨x + 1, lt_of_lt_of_le (Nat.lt_succ_self x) (hb_strict.id_le (x + 1))⟩
  let idx : ℕ → ℕ := fun x ↦ @Nat.find (fun k ↦ x < b k) (Classical.decPred _) (hex_b x)
  have hidx_spec : ∀ x : ℕ, x < b (idx x) := fun x ↦
    @Nat.find_spec (fun k ↦ x < b k) (Classical.decPred _) (hex_b x)
  have hidx_min : ∀ {x k : ℕ}, k < idx x → b k ≤ x := fun {x k} hk ↦
    not_lt.mp (@Nat.find_min (fun m ↦ x < b m) (Classical.decPred _) (hex_b x) k hk)
  have hidx_mono : Monotone idx := fun x y hxy ↦
    @Nat.find_min' (fun k ↦ x < b k) (Classical.decPred _) (hex_b x) (idx y)
      (lt_of_le_of_lt hxy (hidx_spec y))
  have hidx_gap : ∀ {x y : ℕ}, idx x + 1 < idx y → f x < y := by
    intro x y hgap
    have hx_lt : x < b (idx x) := hidx_spec x
    have hfx_lt : f x < b (idx x + 1) := hb_f (idx x) x hx_lt.le
    have hy_ge : b (idx x + 1) ≤ y := hidx_min hgap
    exact hfx_lt.trans_le hy_ge
  have hnot_eq : {a : FinNat | idx a.min = idx a.max}ᶜ ∈ U := by
    refine _root_.Ultrafilter.compl_mem_iff_notMem.mpr fun hmem ↦ ?_
    obtain ⟨C, _, _, hCsub⟩ := hU.exists_span_mem_le hA hmem
    let N : ℕ := b (idx (C.minAt 0)) + 1
    let s : FinNat := (C.blockFinNat 0).union (C.blockFinNat N)
    have hs_mem : s ∈ C.span := ⟨{0, N}, ⟨0, by simp⟩, by
      simp [s, FinNat.coe_union, Finset.biUnion_insert]⟩
    have hs_min : s.min = C.minAt 0 := by
      rw [FinNat.min_union, ← FinBlockSeq.minAt_def, ← FinBlockSeq.minAt_def]
      exact min_eq_left (C.strictMono_minAt.monotone (Nat.zero_le N))
    have hs_max : s.max = C.maxAt N := by
      rw [FinNat.max_union, ← FinBlockSeq.maxAt_def, ← FinBlockSeq.maxAt_def]
      exact max_eq_right (C.strictMono_maxAt.monotone (Nat.zero_le N))
    have hs_eq : idx s.min = idx s.max := hCsub hs_mem
    have hgt : b (idx (C.minAt 0)) < s.max := by
      have hN_le : N ≤ C.minAt N := C.le_minAt N
      have hmin_max : C.minAt N ≤ C.maxAt N := C.minAt_le_maxAt N
      rw [hs_max]
      omega
    have hlt : s.max < b (idx s.max) := hidx_spec s.max
    rw [← hs_eq, hs_min] at hlt
    exact hlt.not_gt hgt
  have hlt_mem : {a : FinNat | idx a.min < idx a.max} ∈ U := by
    refine Filter.mem_of_superset hnot_eq fun a ha ↦ ?_
    exact lt_of_le_of_ne (hidx_mono a.min_le_max) ha
  obtain ⟨A₁, hA₁A, hA₁U, hA₁sub⟩ := hU.exists_span_mem_le hA hlt_mem
  let runs : FinNat → ℕ := fun a ↦
    ((a.1.image idx).filter (fun k ↦ k + 1 ∉ a.1.image idx)).card
  let E : Set FinNat := {a : FinNat | runs a % 2 = 0}
  obtain ⟨B, hBA₁, hBU, hBmono⟩ := hU.exists_le_monochromatic hA₁U E
  refine ⟨B, hBA₁.trans hA₁A, hBU, fun n ↦ hidx_gap ?_⟩
  rcases hBmono with hBeven | hBodd
  · let a : FinNat := B.blockFinNat n
    let c : FinNat := B.blockFinNat (n + 1)
    have ha_span : a ∈ B.span := B.blockFinNat_mem_span n
    have hc_span : c ∈ B.span := B.blockFinNat_mem_span (n + 1)
    have hac_span : a.union c ∈ B.span := ⟨{n, n + 1}, ⟨n, by simp⟩, by
      simp [a, c, FinNat.coe_union, Finset.biUnion_insert]⟩
    have ha_ev : runs a % 2 = 0 := hBeven ha_span
    have hc_ev : runs c % 2 = 0 := hBeven hc_span
    have hac_ev : runs (a.union c) % 2 = 0 := hBeven hac_span
    have hle_ac : idx a.max ≤ idx c.min := by
      apply hidx_mono
      have hmax : a.max = B.maxAt n := rfl
      have hmin : c.min = B.minAt (n + 1) := rfl
      rw [hmax, hmin]
      exact (B.maxAt_lt_minAt (Nat.lt_succ_self n)).le
    by_contra! hnot
    have hadj : runs (a.union c) = runs a + runs c - 1 :=
      runs_union_of_adj hidx_mono hle_ac hnot
    have hpos_a : 1 ≤ runs a := runs_nonempty_pos idx a
    have hpos_c : 1 ≤ runs c := runs_nonempty_pos idx c
    rw [hadj] at hac_ev
    omega
  · exfalso
    let a : FinNat := B.blockFinNat 0
    let c : FinNat := B.blockFinNat 3
    have ha_span : a ∈ B.span := B.blockFinNat_mem_span 0
    have hc_span : c ∈ B.span := B.blockFinNat_mem_span 3
    have hac_span : a.union c ∈ B.span := ⟨{0, 3}, ⟨0, by simp⟩, by
      simp [a, c, FinNat.coe_union, Finset.biUnion_insert]⟩
    have h1_lt : idx (B.minAt 1) < idx (B.maxAt 1) :=
      hA₁sub (hBA₁ (B.blockFinNat_mem_span 1))
    have h2_lt : idx (B.minAt 2) < idx (B.maxAt 2) :=
      hA₁sub (hBA₁ (B.blockFinNat_mem_span 2))
    have h01 : idx (B.maxAt 0) ≤ idx (B.minAt 1) :=
      hidx_mono (B.maxAt_lt_minAt (by omega : 0 < 1)).le
    have h12 : idx (B.maxAt 1) ≤ idx (B.minAt 2) :=
      hidx_mono (B.maxAt_lt_minAt (by omega : 1 < 2)).le
    have h23 : idx (B.maxAt 2) ≤ idx (B.minAt 3) :=
      hidx_mono (B.maxAt_lt_minAt (by omega : 2 < 3)).le
    have hgap03 : idx a.max + 1 < idx c.min := by
      have hmax0 : a.max = B.maxAt 0 := rfl
      have hmin3 : c.min = B.minAt 3 := rfl
      rw [hmax0, hmin3]
      omega
    have hsum : runs (a.union c) = runs a + runs c := runs_union_of_gap hidx_mono hgap03
    have ha_odd : runs a % 2 ≠ 0 := fun h ↦ Set.disjoint_left.mp hBodd ha_span h
    have hc_odd : runs c % 2 ≠ 0 := fun h ↦ Set.disjoint_left.mp hBodd hc_span h
    have hac_odd : runs (a.union c) % 2 ≠ 0 := fun h ↦ Set.disjoint_left.mp hBodd hac_span h
    rw [hsum] at hac_odd
    omega

private lemma finBlockPrefix_le_length_of_forall_le {a : FinBlockPrefix} {k : ℕ}
    (ha : ∀ s ∈ a.toList, ∀ x ∈ s, x ≤ k) : a.length ≤ k + 1 := by
  have hle_min : ∀ i : ℕ, ∀ hi : i < a.length, ∀ x ∈ a[i], i ≤ x := by
    intro i hi
    induction i with
    | zero => intro _ _; exact Nat.zero_le _
    | succ d ih =>
      intro x hx
      have hd_lt : d < a.length := Nat.lt_of_succ_lt hi
      obtain ⟨y, hy⟩ := a.block_nonempty d hd_lt
      exact Nat.succ_le_of_lt ((ih hd_lt y hy).trans_lt (a.isFinBlockList.2 d hi y hy x hx))
  rcases Nat.eq_zero_or_pos a.length with h0 | hpos
  · omega
  · have hlast_lt : a.length - 1 < a.length := Nat.sub_lt hpos zero_lt_one
    obtain ⟨x, hx⟩ := a.block_nonempty (a.length - 1) hlast_lt
    have h1 := hle_min (a.length - 1) hlast_lt x hx
    have h2 := ha a[a.length - 1] (List.getElem_mem hlast_lt) x hx
    omega

private lemma finite_finBlockPrefix_forall_le (k : ℕ) :
    {a : FinBlockPrefix | ∀ s ∈ a.toList, ∀ x ∈ s, x ≤ k}.Finite := by
  classical
  let P : Type := {a : FinBlockPrefix // ∀ s ∈ a.toList, ∀ x ∈ s, x ≤ k}
  let Q : Type := Fin (k + 1) → Option {s : Finset ℕ // s ∈ (Finset.Iic k).powerset}
  let φ : P → Q := fun a i ↦
    if hi : i.1 < a.1.length then
      some ⟨a.1[i.1], Finset.mem_powerset.mpr fun x hx ↦
        Finset.mem_Iic.mpr (a.2 a.1[i.1] (List.getElem_mem hi) x hx)⟩
    else none
  have hinj : Function.Injective φ := by
    intro a b hEq
    have hlen : a.1.length = b.1.length := by
      have ha_le := finBlockPrefix_le_length_of_forall_le a.2
      have hb_le := finBlockPrefix_le_length_of_forall_le b.2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hcon := congrFun hEq ⟨a.1.length, Nat.lt_of_lt_of_le hlt hb_le⟩
        simp [φ, dite_eq_right (Nat.lt_irrefl a.1.length), dite_eq_left hlt] at hcon
      · have hcon := congrFun hEq ⟨b.1.length, Nat.lt_of_lt_of_le hgt ha_le⟩
        simp [φ, dite_eq_left hgt, dite_eq_right (Nat.lt_irrefl b.1.length)] at hcon
    apply Subtype.ext
    apply FinBlockPrefix.ext
    refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
    have hi_k : i < k + 1 := Nat.lt_of_lt_of_le hi1 (finBlockPrefix_le_length_of_forall_le a.2)
    have hcon := congrFun hEq ⟨i, hi_k⟩
    have ha_lt : i < a.1.length := hi1
    have hb_lt : i < b.1.length := hi2
    have hsome : some (⟨a.1[i], Finset.mem_powerset.mpr fun x hx ↦
        Finset.mem_Iic.mpr (a.2 a.1[i] (List.getElem_mem ha_lt) x hx)⟩ :
          {s : Finset ℕ // s ∈ (Finset.Iic k).powerset}) =
        some ⟨b.1[i], Finset.mem_powerset.mpr fun x hx ↦
          Finset.mem_Iic.mpr (b.2 b.1[i] (List.getElem_mem hb_lt) x hx)⟩ := by
      simpa [φ, ha_lt, hb_lt] using hcon
    exact congrArg Subtype.val (Option.some.inj hsome)
  have hfinP : Finite P := Finite.of_injective φ hinj
  exact Set.finite_coe_iff.mp hfinP

private lemma maxAt_last_of_mem_span {B : FinBlockSeq} {b : FinNat} (hb : b ∈ B.span) :
    ∃ n : ℕ, b.max = B.maxAt n := by
  obtain ⟨I, hIne, hbI⟩ := FinBlockSeq.mem_span_iff.mp hb
  let n : ℕ := I.max' hIne
  refine ⟨n, _root_.le_antisymm ?_ ?_⟩
  · refine b.max_le fun x hx ↦ ?_
    rw [hbI, Finset.mem_biUnion] at hx
    obtain ⟨i, hiI, hxi⟩ := hx
    exact (B.le_maxAt hxi).trans (B.strictMono_maxAt.monotone (Finset.le_max' I i hiI))
  · refine b.le_max ?_
    rw [hbI]
    exact Finset.mem_biUnion.mpr ⟨n, Finset.max'_mem I hIne, B.maxAt_mem n⟩

private lemma minAt_first_of_mem_span {B : FinBlockSeq} {s : FinNat} (hs : s ∈ B.span) :
    ∃ j : ℕ, s.min = B.minAt j := by
  obtain ⟨J, hJne, hsJ⟩ := FinBlockSeq.mem_span_iff.mp hs
  let j : ℕ := J.min' hJne
  refine ⟨j, _root_.le_antisymm ?_ ?_⟩
  · refine s.min_le ?_
    rw [hsJ]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.min'_mem J hJne, B.minAt_mem j⟩
  · refine s.le_min fun x hx ↦ ?_
    rw [hsJ, Finset.mem_biUnion] at hx
    obtain ⟨i, hiJ, hxi⟩ := hx
    exact (B.strictMono_minAt.monotone (Finset.min'_le J i hiJ)).trans (B.minAt_le hxi)

/-- **Blass's Theorem (Stability $\implies$ Selectivity)**: every stable ordered-union ultrafilter
on `PaperLib.Order.FinNat` is selective (`PaperLib.Ultrafilter.IsSelectiveOrderedUnion`). -/
theorem IsStableOrderedUnion.isSelectiveOrderedUnion {U : Ultrafilter FinNat}
    (hU : IsStableOrderedUnion U) : IsSelectiveOrderedUnion U := by
  classical
  refine ⟨hU.1, fun A hA ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_surjective_nat FinBlockPrefix
  obtain ⟨C, hCU, hCstar⟩ := hU.2 (fun n ↦ A (e n)) fun n ↦ hA (e n)
  have hCstar_all : ∀ a : FinBlockPrefix, C.leStar (A a) := fun a ↦ by
    obtain ⟨n, rfl⟩ := he a
    exact hCstar n
  choose m hm using fun a : FinBlockPrefix ↦ FinBlockSeq.leStar_iff.mp (hCstar_all a)
  let C' : FinBlockSeq := C.tailAfter (m FinBlockPrefix.empty)
  have hC'U : C'.span ∈ U := hU.1.tailAfter_span_mem hCU (m FinBlockPrefix.empty)
  let f : ℕ → ℕ := fun k ↦ (finite_finBlockPrefix_forall_le k).toFinset.sup m
  obtain ⟨B, hBC', hBU, hBgap⟩ := hU.1.exists_span_mem_lt_gap hC'U f
  refine ⟨B, hBU, fun a ha ↦ ?_⟩
  by_cases ha_empty : a.toList = []
  · have ha_eq : a = FinBlockPrefix.empty := FinBlockPrefix.ext ha_empty
    subst ha_eq
    rw [FinBlockSeq.tailAfterPrefix_empty]
    exact hBC'.trans (hm FinBlockPrefix.empty)
  · have hlen_pos : 0 < a.length := List.length_pos_iff.mpr ha_empty
    let idxLast : ℕ := a.length - 1
    have hidxLast : idxLast < a.length := Nat.sub_lt hlen_pos zero_lt_one
    let bLast : FinNat := a.blockFinNat idxLast hidxLast
    have hbLast_span : bLast ∈ B.span := FinBlockPrefix.leSeq_iff.mp ha idxLast hidxLast
    obtain ⟨n, hn_eq⟩ := maxAt_last_of_mem_span hbLast_span
    have ha_le_last : ∀ t ∈ a.toList, ∀ x ∈ t, x ≤ bLast.max := by
      intro t ht x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
      rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hlt | heq
      · have hmax_mem : bLast.max ∈ a[idxLast] := by
          rw [← FinBlockPrefix.coe_blockFinNat a idxLast hidxLast]
          exact bLast.max_mem
        exact (a.lt_of_lt hlt hidxLast hx hmax_mem).le
      · have hi_eq : i = idxLast := by
          change i = a.length - 1
          rw [FinBlockPrefix.length_def]
          exact heq
        subst hi_eq
        have hx' : x ∈ bLast.1 := by
          rw [FinBlockPrefix.coe_blockFinNat, FinBlockPrefix.getElem_eq_getElem_toList]
          exact hx
        exact bLast.le_max hx'
    have ha_in_fin : a ∈ (finite_finBlockPrefix_forall_le (B.maxAt n)).toFinset :=
      (finite_finBlockPrefix_forall_le (B.maxAt n)).mem_toFinset.mpr fun t ht x hx ↦
        (ha_le_last t ht x hx).trans_eq hn_eq
    have hm_lt : m a < B.minAt (n + 1) :=
      (Finset.le_sup (f := m) ha_in_fin).trans_lt (hBgap n)
    intro s hs
    obtain ⟨hsB, hs_gt⟩ := FinBlockSeq.mem_span_tailAfterPrefix_iff.mp hs
    obtain ⟨j, hj_eq⟩ := minAt_first_of_mem_span hsB
    have hlast_lt_s : B.maxAt n < B.minAt j := by
      rw [← hn_eq, ← hj_eq]
      exact hs_gt bLast.1 (by
        simpa [bLast, FinBlockPrefix.coe_blockFinNat, FinBlockPrefix.getElem_eq_getElem_toList]
          using List.getElem_mem hidxLast)
        bLast.max bLast.max_mem s.min s.min_mem
    have hnj : n < j := by
      by_contra hle
      exact hlast_lt_s.not_ge
        ((B.minAt_le_maxAt j).trans (B.strictMono_maxAt.monotone (not_lt.mp hle)))
    have hma_lt_s : m a < s.min := by
      rw [hj_eq]
      exact hm_lt.trans_le (B.strictMono_minAt.monotone (Nat.succ_le_of_lt hnj))
    have hsC : s ∈ C.span := (hBC'.trans (C.tailAfter_le _)) hsB
    exact hm a (C.mem_span_tailAfter_iff_lt_min.mpr ⟨hsC, hma_lt_s⟩)

/-- Every selective ordered-union ultrafilter on `PaperLib.Order.FinNat` is stable
(`PaperLib.Ultrafilter.IsStableOrderedUnion`). -/
theorem IsSelectiveOrderedUnion.isStableOrderedUnion {U : Ultrafilter FinNat}
    (hU : IsSelectiveOrderedUnion U) : IsStableOrderedUnion U := by
  refine ⟨hU.1, fun X hX ↦ ?_⟩
  obtain ⟨B, hBU, hsel⟩ := hU.2 (fun a ↦ X a.length) fun a ↦ hX a.length
  refine ⟨B, hBU, fun n ↦ FinBlockSeq.leStar_iff_eventually_mem_span.mpr ⟨n, fun k hk ↦ ?_⟩⟩
  have hleSeq : (B.take n).leSeq B := (FinBlockPrefix.take_isPrefixOf B n).leSeq
  have hsub : B.tailAfterPrefix (B.take n) ≤ X (B.take n).length := hsel (B.take n) hleSeq
  rw [FinBlockSeq.tailAfterPrefix_take, FinBlockSeq.length_take] at hsub
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hblk : (B.drop n).blockFinNat i = B.blockFinNat (n + i) := by
    apply Subtype.ext
    simp [FinBlockSeq.drop_apply]
  exact hsub (hblk ▸ (B.drop n).blockFinNat_mem_span i)

/-- On `PaperLib.Order.FinNat`, an ordered-union ultrafilter is stable if and only if it is
selective. -/
theorem isStableOrderedUnion_iff_isSelectiveOrderedUnion {U : Ultrafilter FinNat} :
    IsStableOrderedUnion U ↔ IsSelectiveOrderedUnion U :=
  ⟨IsStableOrderedUnion.isSelectiveOrderedUnion, IsSelectiveOrderedUnion.isStableOrderedUnion⟩

end StabilitySelectivity

/-! ### 3. Min and Max Projections to `Ultrafilter ℕ` -/

section MinMaxMaps

/-- Pushforward of an ultrafilter `U` on `FinNat` under `FinNat.min`. -/
@[expose] def minMap (U : Ultrafilter FinNat) : Ultrafilter ℕ := U.map FinNat.min

lemma minMap_def (U : Ultrafilter FinNat) : minMap U = U.map FinNat.min := rfl

@[simp, grind =]
lemma mem_minMap_iff {U : Ultrafilter FinNat} {S : Set ℕ} :
    S ∈ minMap U ↔ FinNat.min ⁻¹' S ∈ U := Iff.rfl

/-- Pushforward of an ultrafilter `U` on `FinNat` under `FinNat.max`. -/
@[expose] def maxMap (U : Ultrafilter FinNat) : Ultrafilter ℕ := U.map FinNat.max

lemma maxMap_def (U : Ultrafilter FinNat) : maxMap U = U.map FinNat.max := rfl

@[simp, grind =]
lemma mem_maxMap_iff {U : Ultrafilter FinNat} {S : Set ℕ} :
    S ∈ maxMap U ↔ FinNat.max ⁻¹' S ∈ U := Iff.rfl

private lemma IsOrderedUnion.minMap_le_cofinite {U : Ultrafilter FinNat}
    (hU : IsOrderedUnion U) : (minMap U : Filter ℕ) ≤ Filter.cofinite := by
  classical
  intro S hS
  have hfin : Sᶜ.Finite := Filter.mem_cofinite.mp hS
  let M : ℕ := hfin.toFinset.sup id
  rw [_root_.Ultrafilter.mem_coe, mem_minMap_iff]
  refine Filter.mem_of_superset (hU.eventually_lt_min_mem M) fun a ha ↦ ?_
  by_contra haS
  have haM : a.min ≤ M := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr haS)
  exact ha.not_ge haM

private lemma IsOrderedUnion.maxMap_le_cofinite {U : Ultrafilter FinNat}
    (hU : IsOrderedUnion U) : (maxMap U : Filter ℕ) ≤ Filter.cofinite := by
  classical
  intro S hS
  have hfin : Sᶜ.Finite := Filter.mem_cofinite.mp hS
  let M : ℕ := hfin.toFinset.sup id
  rw [_root_.Ultrafilter.mem_coe, mem_maxMap_iff]
  refine Filter.mem_of_superset (hU.eventually_lt_min_mem M) fun a ha ↦ ?_
  by_contra haS
  have haM : a.max ≤ M := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr haS)
  exact (ha.trans_le a.min_le_max).not_ge haM

private lemma IsOrderedUnion.exists_gap_of_finitePartition {U : Ultrafilter FinNat}
    (hU : IsOrderedUnion U) {I : ℕ → Set ℕ} (hI : Filter.IsFiniteNatPartition I) :
    ∃ (B : FinBlockSeq) (f : ℕ → ℕ), B.span ∈ U ∧ Monotone f ∧
      (∀ k x y : ℕ, x ∈ I k → y ∈ I k → y ≤ f x) ∧ (∀ n : ℕ, f (B.maxAt n) < B.minAt (n + 1)) := by
  classical
  rcases Filter.isFiniteNatPartition_iff.mp hI with ⟨hIfin, hIdisj, hIcov⟩
  have hex : ∀ x : ℕ, ∃ m : ℕ, x ∈ I m := fun x ↦
    Set.mem_iUnion.mp (hIcov ▸ Set.mem_univ x)
  let g : ℕ → ℕ := fun x ↦ (hIfin (Nat.find (hex x))).toFinset.sup id
  let f : ℕ → ℕ := fun n ↦ (Finset.Iic n).sup g
  have hf_bound : ∀ k x y : ℕ, x ∈ I k → y ∈ I k → y ≤ f x := fun k x y hx hy ↦ by
    have hk_eq : Nat.find (hex x) = k := by
      by_contra hne
      exact Set.disjoint_left.mp (hIdisj hne) (Nat.find_spec (hex x)) hx
    exact (Finset.le_sup (f := id) ((hIfin (Nat.find (hex x))).mem_toFinset.mpr
      (hk_eq ▸ hy))).trans (Finset.le_sup (f := g) (Finset.mem_Iic.mpr le_rfl))
  have hf_mono : Monotone f := fun _ _ hmn ↦ Finset.sup_mono (Finset.Iic_subset_Iic.mpr hmn)
  have hsing : FinBlockSeq.singletons.span ∈ U := by
    rw [FinBlockSeq.span_singletons]
    exact Filter.univ_mem
  obtain ⟨B, _, hBU, hBgap⟩ := hU.exists_span_mem_lt_gap hsing f
  exact ⟨B, f, hBU, hf_mono, hf_bound, hBgap⟩

/-- For any ordered-union ultrafilter `U` on `FinNat`, `minMap U` is a $q$-point on `ℕ`. -/
theorem IsOrderedUnion.isQPoint_minMap {U : Ultrafilter FinNat} (hU : IsOrderedUnion U) :
    (minMap U).IsQPoint := by
  rw [isQPoint_iff_forall_finite_partition_selector]
  refine ⟨hU.minMap_le_cofinite, fun I hI ↦ ?_⟩
  have hIfin := (Filter.isFiniteNatPartition_iff.mp hI).1
  obtain ⟨B, f, hBU, hf_mono, hf_bound, hBgap⟩ := hU.exists_gap_of_finitePartition hI
  let X : Set ℕ := Set.range B.minAt
  have hXU : X ∈ minMap U := by
    rw [mem_minMap_iff]
    refine Filter.mem_of_superset hBU fun s hs ↦ ?_
    obtain ⟨j, hj⟩ := minAt_first_of_mem_span hs
    exact ⟨j, hj.symm⟩
  refine ⟨X, hXU, fun k ↦ (Set.ncard_le_one_iff ((hIfin k).inter_of_right _)).mpr ?_⟩
  rintro x y ⟨⟨i, rfl⟩, hxi⟩ ⟨⟨j, rfl⟩, hyj⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · have h1 : B.minAt j ≤ f (B.minAt i) := hf_bound k _ _ hxi hyj
    have h2 : f (B.minAt i) < B.minAt j :=
      (hf_mono (B.minAt_le_maxAt i)).trans_lt
        ((hBgap i).trans_le (B.strictMono_minAt.monotone hij))
    omega
  · rfl
  · have h1 : B.minAt i ≤ f (B.minAt j) := hf_bound k _ _ hyj hxi
    have h2 : f (B.minAt j) < B.minAt i :=
      (hf_mono (B.minAt_le_maxAt j)).trans_lt
        ((hBgap j).trans_le (B.strictMono_minAt.monotone hij))
    omega

/-- For any ordered-union ultrafilter `U` on `FinNat`, `maxMap U` is a $q$-point on `ℕ`. -/
theorem IsOrderedUnion.isQPoint_maxMap {U : Ultrafilter FinNat} (hU : IsOrderedUnion U) :
    (maxMap U).IsQPoint := by
  rw [isQPoint_iff_forall_finite_partition_selector]
  refine ⟨hU.maxMap_le_cofinite, fun I hI ↦ ?_⟩
  have hIfin := (Filter.isFiniteNatPartition_iff.mp hI).1
  obtain ⟨B, f, hBU, _, hf_bound, hBgap⟩ := hU.exists_gap_of_finitePartition hI
  let X : Set ℕ := Set.range B.maxAt
  have hXU : X ∈ maxMap U := by
    rw [mem_maxMap_iff]
    refine Filter.mem_of_superset hBU fun s hs ↦ ?_
    obtain ⟨j, hj⟩ := maxAt_last_of_mem_span hs
    exact ⟨j, hj.symm⟩
  refine ⟨X, hXU, fun k ↦ (Set.ncard_le_one_iff ((hIfin k).inter_of_right _)).mpr ?_⟩
  rintro x y ⟨⟨i, rfl⟩, hxi⟩ ⟨⟨j, rfl⟩, hyj⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · have h1 : B.maxAt j ≤ f (B.maxAt i) := hf_bound k _ _ hxi hyj
    have h2 : f (B.maxAt i) < B.maxAt j :=
      (hBgap i).trans_le ((B.strictMono_minAt.monotone hij).trans (B.minAt_le_maxAt j))
    omega
  · rfl
  · have h1 : B.maxAt i ≤ f (B.maxAt j) := hf_bound k _ _ hyj hxi
    have h2 : f (B.maxAt j) < B.maxAt i :=
      (hBgap j).trans_le ((B.strictMono_minAt.monotone hij).trans (B.minAt_le_maxAt i))
    omega

/-- For any ordered-union ultrafilter `U` on `FinNat`, `minMap U` is spread on `ℕ`. -/
theorem IsOrderedUnion.isSpread_minMap {U : Ultrafilter FinNat} (hU : IsOrderedUnion U) :
    IsSpread (minMap U) :=
  IsQPoint.isSpread hU.isQPoint_minMap

/-- For any ordered-union ultrafilter `U` on `FinNat`, `maxMap U` is spread on `ℕ`. -/
theorem IsOrderedUnion.isSpread_maxMap {U : Ultrafilter FinNat} (hU : IsOrderedUnion U) :
    IsSpread (maxMap U) :=
  IsQPoint.isSpread hU.isQPoint_maxMap

/-- For any ordered-union ultrafilter `U` on `FinNat`, `minMap U` and `maxMap U` are distinct. -/
theorem IsOrderedUnion.minMap_ne_maxMap {U : Ultrafilter FinNat} (hU : IsOrderedUnion U) :
    minMap U ≠ maxMap U := by
  have hnsing : {a : FinNat | a.min < a.max} ∈ U := by
    rcases U.mem_or_compl_mem {a : FinNat | a.min < a.max} with hmem | hcompl
    · exact hmem
    · obtain ⟨A, _, hAsub⟩ := hU _ hcompl
      let s : FinNat := (A.blockFinNat 0).union (A.blockFinNat 1)
      have hs_mem : s ∈ A.span := ⟨{0, 1}, ⟨0, by simp⟩, by
        simp [s, FinNat.coe_union, Finset.biUnion_insert]⟩
      have hs_lt : s.min < s.max := by
        have hmin : s.min = A.minAt 0 := by
          rw [FinNat.min_union, ← FinBlockSeq.minAt_def, ← FinBlockSeq.minAt_def]
          exact min_eq_left (A.strictMono_minAt (Nat.zero_lt_one)).le
        have hmax : s.max = A.maxAt 1 := by
          rw [FinNat.max_union, ← FinBlockSeq.maxAt_def, ← FinBlockSeq.maxAt_def]
          exact max_eq_right (A.strictMono_maxAt (Nat.zero_lt_one)).le
        rw [hmin, hmax]
        exact (A.minAt_le_maxAt 0).trans_lt ((A.maxAt_lt_minAt Nat.zero_lt_one).trans_le
          (A.minAt_le_maxAt 1))
      exact False.elim (hAsub hs_mem hs_lt)
  obtain ⟨A, hAU, hAsub⟩ := hU _ hnsing
  have hmin_mem : Set.range A.minAt ∈ minMap U := by
    rw [mem_minMap_iff]
    refine Filter.mem_of_superset hAU fun s hs ↦ ?_
    obtain ⟨j, hj⟩ := minAt_first_of_mem_span hs
    exact ⟨j, hj.symm⟩
  have hmax_mem : Set.range A.maxAt ∈ maxMap U := by
    rw [mem_maxMap_iff]
    refine Filter.mem_of_superset hAU fun s hs ↦ ?_
    obtain ⟨j, hj⟩ := maxAt_last_of_mem_span hs
    exact ⟨j, hj.symm⟩
  have hdisj : Disjoint (Set.range A.minAt) (Set.range A.maxAt) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hlt : A.minAt i < A.maxAt j :=
        (A.minAt_le_maxAt i).trans_lt ((A.maxAt_lt_minAt hij).trans_le (A.minAt_le_maxAt j))
      exact hlt.ne hj.symm
    · have hlt : A.minAt i < A.maxAt i := hAsub (A.blockFinNat_mem_span i)
      exact hlt.ne hj.symm
    · have hlt : A.maxAt j < A.minAt i := A.maxAt_lt_minAt hij
      exact hlt.ne hj
  intro hEq
  rw [hEq] at hmin_mem
  exact (maxMap U).empty_notMem (hdisj.inter_eq ▸ Filter.inter_mem hmin_mem hmax_mem)

private lemma union_mem_span_of_mem {B : FinBlockSeq} {a b : FinNat} (ha : a ∈ B.span)
    (hb : b ∈ B.span) : a.union b ∈ B.span := by
  rw [FinBlockSeq.mem_span_iff] at ha hb ⊢
  obtain ⟨I, hIne, haI⟩ := ha
  obtain ⟨J, hJne, hbJ⟩ := hb
  exact ⟨I ∪ J, hIne.mono Finset.subset_union_left, by
    rw [FinNat.coe_union, haI, hbJ, Finset.union_biUnion]⟩

/-- **Blass's Theorem (`max` selectivity)**: for any ordered-union ultrafilter `U` on `FinNat`,
`maxMap U` is a selective ultrafilter on `ℕ` (Blass, 1987 `[MR891244]`, Theorem 3.3). -/
theorem IsOrderedUnion.isSelective_maxMap {U : Ultrafilter FinNat}
    (hU : IsOrderedUnion U) : (maxMap U).IsSelective := by
  rw [isSelective_iff_isPPoint_and_isQPoint]
  refine ⟨isPPoint_iff.mpr ⟨hU.maxMap_le_cofinite, fun g ↦ ?_⟩, hU.isQPoint_maxMap⟩
  let C : Set FinNat := {s : FinNat | s.min ≤ g s.max}
  have hsing : FinBlockSeq.singletons.span ∈ U :=
    FinBlockSeq.span_singletons ▸ Filter.univ_mem
  obtain ⟨B, _, hBU, hBmono⟩ := hU.exists_le_monochromatic hsing C
  rcases hBmono with hsub | hdisj
  · refine Or.inr (Filter.isAlmostInjMod_iff.mpr ⟨Set.range B.maxAt, ?_, fun k ↦ ?_⟩)
    · rw [_root_.Ultrafilter.mem_coe, mem_maxMap_iff]
      refine Filter.mem_of_superset hBU fun s hs ↦ ?_
      obtain ⟨j, hj⟩ := maxAt_last_of_mem_span hs
      exact ⟨j, hj.symm⟩
    · refine ((Finset.Iic k).finite_toSet.image B.maxAt).subset ?_
      rintro _ ⟨⟨m, rfl⟩, hgm⟩
      have hmin_le : B.minAt m ≤ g (B.maxAt m) := hsub (B.blockFinNat_mem_span m)
      have hmk : m ≤ k := (B.le_minAt m).trans (hmin_le.trans_eq hgm)
      exact ⟨m, Finset.mem_coe.mpr (Finset.mem_Iic.mpr hmk), rfl⟩
  · refine Or.inl (Filter.isBoundedMod_iff.mpr ⟨B.minAt 0, ?_⟩)
    rw [Filter.Eventually, _root_.Ultrafilter.mem_coe, mem_maxMap_iff]
    refine Filter.mem_of_superset (hU.tailAfter_span_mem hBU (B.maxAt 0)) fun s hs ↦ ?_
    obtain ⟨hsB, hlt⟩ := B.mem_span_tailAfter_iff_lt_min.mp hs
    let u : FinNat := (B.blockFinNat 0).union s
    have hu_span : u ∈ B.span := union_mem_span_of_mem (B.blockFinNat_mem_span 0) hsB
    have hu_notC : ¬ (u.min ≤ g u.max) := Set.disjoint_left.mp hdisj hu_span
    have hu_min : u.min = B.minAt 0 := by
      rw [FinNat.min_union, ← FinBlockSeq.minAt_def]
      exact min_eq_left ((B.minAt_le_maxAt 0).trans hlt.le)
    have hu_max : u.max = s.max := by
      rw [FinNat.max_union, ← FinBlockSeq.maxAt_def]
      exact max_eq_right (hlt.le.trans s.min_le_max)
    rw [hu_min, hu_max] at hu_notC
    change g s.max ≤ B.minAt 0
    omega

private def adjCount (g : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if g b ≤ a then 1 else 0) + adjCount g (b :: t)

private lemma adjCount_append (g : ℕ → ℕ) :
    ∀ (l₁ l₂ : List ℕ) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
      adjCount g (l₁ ++ l₂) =
        adjCount g l₁ + adjCount g l₂ +
          (if g (l₂.head h₂) ≤ l₁.getLast h₁ then 1 else 0)
  | [], _, h₁, _ => absurd rfl h₁
  | [a], [], _, h₂ => absurd rfl h₂
  | [a], c :: t, _, _ => by
    change (if g c ≤ a then 1 else 0) + adjCount g (c :: t) =
      0 + adjCount g (c :: t) + (if g c ≤ a then 1 else 0)
    rw [Nat.zero_add, Nat.add_comm]
  | a :: b :: t, l₂, _, h₂ => by
    have hbt : b :: t ≠ [] := List.cons_ne_nil b t
    have ih := adjCount_append g (b :: t) l₂ hbt h₂
    have hlast : (a :: b :: t).getLast (List.cons_ne_nil a _) = (b :: t).getLast hbt :=
      List.getLast_cons hbt
    change (if g b ≤ a then 1 else 0) + adjCount g ((b :: t) ++ l₂) =
      ((if g b ≤ a then 1 else 0) + adjCount g (b :: t)) + adjCount g l₂ +
        (if g (l₂.head h₂) ≤ (a :: b :: t).getLast (List.cons_ne_nil a _) then 1 else 0)
    rw [ih, hlast]
    omega

private lemma head_le_of_pairwise :
    ∀ {l : List ℕ} (hl : l ≠ []), l.Pairwise (· ≤ ·) → ∀ x ∈ l, l.head hl ≤ x
  | [], hl, _, _, _ => absurd rfl hl
  | a :: t, _, hp, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact le_rfl
    · exact (List.pairwise_cons.mp hp).1 x hxt

private lemma le_getLast_of_pairwise :
    ∀ {l : List ℕ} (hl : l ≠ []), l.Pairwise (· ≤ ·) → ∀ x ∈ l, x ≤ l.getLast hl
  | [], hl, _, _, _ => absurd rfl hl
  | [a], _, _, x, hx => by
    rcases List.mem_singleton.mp hx with rfl
    exact le_rfl
  | a :: b :: t, _, hp, x, hx => by
    have hbt : b :: t ≠ [] := List.cons_ne_nil b t
    rw [List.getLast_cons hbt]
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact ((List.pairwise_cons.mp hp).1 b (List.mem_cons_self ..)).trans
        (le_getLast_of_pairwise hbt (List.pairwise_cons.mp hp).2 b (List.mem_cons_self ..))
    · exact le_getLast_of_pairwise hbt (List.pairwise_cons.mp hp).2 x hxt

private lemma sort_ne_nil_of_finNat (s : FinNat) : s.1.sort (· ≤ ·) ≠ [] :=
  List.ne_nil_of_length_pos (by rw [Finset.length_sort]; exact Finset.card_pos.mpr s.2)

private lemma head_sort_eq_min (s : FinNat) :
    (s.1.sort (· ≤ ·)).head (sort_ne_nil_of_finNat s) = s.min := by
  refine Nat.le_antisymm ?_ ?_
  · exact head_le_of_pairwise (sort_ne_nil_of_finNat s) (s.1.pairwise_sort (· ≤ ·))
      s.min ((s.1.mem_sort (· ≤ ·)).mpr s.min_mem)
  · exact s.min_le ((s.1.mem_sort (· ≤ ·)).mp (List.head_mem (sort_ne_nil_of_finNat s)))

private lemma getLast_sort_eq_max (s : FinNat) :
    (s.1.sort (· ≤ ·)).getLast (sort_ne_nil_of_finNat s) = s.max := by
  refine Nat.le_antisymm ?_ ?_
  · exact s.le_max ((s.1.mem_sort (· ≤ ·)).mp (List.getLast_mem (sort_ne_nil_of_finNat s)))
  · exact le_getLast_of_pairwise (sort_ne_nil_of_finNat s) (s.1.pairwise_sort (· ≤ ·))
      s.max ((s.1.mem_sort (· ≤ ·)).mpr s.max_mem)

private lemma sort_union_eq_append {a b : FinNat} (hab : a.lt b) :
    (a.union b).1.sort (· ≤ ·) = a.1.sort (· ≤ ·) ++ b.1.sort (· ≤ ·) := by
  classical
  have hnodup : (a.1.sort (· ≤ ·) ++ b.1.sort (· ≤ ·)).Nodup := by
    refine List.nodup_append.mpr
      ⟨a.1.sort_nodup (· ≤ ·), b.1.sort_nodup (· ≤ ·), fun x hx y hy ↦ ?_⟩
    exact (FinNat.lt_iff_forall.mp hab x ((a.1.mem_sort (· ≤ ·)).mp hx)
      y ((b.1.mem_sort (· ≤ ·)).mp hy)).ne
  have hpair : (a.1.sort (· ≤ ·) ++ b.1.sort (· ≤ ·)).Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr
      ⟨a.1.pairwise_sort (· ≤ ·), b.1.pairwise_sort (· ≤ ·), fun x hx y hy ↦ ?_⟩
    exact (FinNat.lt_iff_forall.mp hab x ((a.1.mem_sort (· ≤ ·)).mp hx)
      y ((b.1.mem_sort (· ≤ ·)).mp hy)).le
  have hfin : (a.1.sort (· ≤ ·) ++ b.1.sort (· ≤ ·)).toFinset = (a.union b).1 := by
    rw [List.toFinset_append, a.1.sort_toFinset (· ≤ ·), b.1.sort_toFinset (· ≤ ·),
      FinNat.coe_union]
  rw [← hfin]
  exact (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair

private lemma adjCount_sort_union (g : ℕ → ℕ) {a b : FinNat} (hab : a.lt b) :
    adjCount g ((a.union b).1.sort (· ≤ ·)) =
      adjCount g (a.1.sort (· ≤ ·)) + adjCount g (b.1.sort (· ≤ ·)) +
        (if g b.min ≤ a.max then 1 else 0) := by
  rw [sort_union_eq_append hab,
    adjCount_append g (a.1.sort (· ≤ ·)) (b.1.sort (· ≤ ·))
      (sort_ne_nil_of_finNat a) (sort_ne_nil_of_finNat b),
    head_sort_eq_min b, getLast_sort_eq_max a]

/-- **Blass's Theorem (`min` selectivity)**: for any ordered-union ultrafilter `U` on `FinNat`,
`minMap U` is a selective ultrafilter on `ℕ` (Blass, 1987 `[MR891244]`, Theorem 3.3). -/
theorem IsOrderedUnion.isSelective_minMap {U : Ultrafilter FinNat}
    (hU : IsOrderedUnion U) : (minMap U).IsSelective := by
  rw [isSelective_iff_isPPoint_and_isQPoint]
  refine ⟨isPPoint_iff.mpr ⟨hU.minMap_le_cofinite, fun g ↦ ?_⟩, hU.isQPoint_minMap⟩
  let Φ : FinNat → ℕ := fun s ↦ adjCount g (s.1.sort (· ≤ ·))
  let C : Set FinNat := {s : FinNat | Even (Φ s)}
  have hsing : FinBlockSeq.singletons.span ∈ U :=
    FinBlockSeq.span_singletons ▸ Filter.univ_mem
  obtain ⟨B, _, hBU, hBmono⟩ := hU.exists_le_monochromatic hsing C
  rcases hBmono with hsub | hdisj
  · refine Or.inr (Filter.isAlmostInjMod_iff.mpr ⟨Set.range B.minAt, ?_, fun k ↦ ?_⟩)
    · rw [_root_.Ultrafilter.mem_coe, mem_minMap_iff]
      refine Filter.mem_of_superset hBU fun s hs ↦ ?_
      obtain ⟨j, hj⟩ := minAt_first_of_mem_span hs
      exact ⟨j, hj.symm⟩
    · refine ((Finset.Iic k).finite_toSet.image B.minAt).subset ?_
      rintro _ ⟨⟨m, rfl⟩, hgm⟩
      have hgm' : g (B.minAt m) = k := hgm
      have hmk : m ≤ k := by
        cases m with
        | zero => exact Nat.zero_le k
        | succ d =>
          let a : FinNat := B.blockFinNat d
          let b : FinNat := B.blockFinNat (d + 1)
          have hab : a.lt b := FinNat.lt_iff.mpr (B.maxAt_lt_minAt (Nat.lt_succ_self d))
          have ha_ev : Even (Φ a) := hsub (B.blockFinNat_mem_span d)
          have hb_ev : Even (Φ b) := hsub (B.blockFinNat_mem_span (d + 1))
          have hab_ev : Even (Φ (a.union b)) :=
            hsub (union_mem_span_of_mem (B.blockFinNat_mem_span d)
              (B.blockFinNat_mem_span (d + 1)))
          have hadd : Φ (a.union b) = Φ a + Φ b + (if g b.min ≤ a.max then 1 else 0) :=
            adjCount_sort_union g hab
          have hnot_le : ¬ (g b.min ≤ a.max) := by
            intro hle
            rw [ite_eq_left hle] at hadd
            obtain ⟨ra, hra⟩ := ha_ev
            obtain ⟨rb, hrb⟩ := hb_ev
            obtain ⟨rab, hrab⟩ := hab_ev
            omega
          have hgt : B.maxAt d < g (B.minAt (d + 1)) := by
            change a.max < g b.min
            exact not_le.mp hnot_le
          have hd_le : d ≤ B.maxAt d := (B.le_minAt d).trans (B.minAt_le_maxAt d)
          omega
      exact ⟨m, Finset.mem_coe.mpr (Finset.mem_Iic.mpr hmk), rfl⟩
  · refine Or.inl (Filter.isBoundedMod_iff.mpr ⟨B.maxAt 0, ?_⟩)
    rw [Filter.Eventually, _root_.Ultrafilter.mem_coe, mem_minMap_iff]
    have hbound_pos : ∀ j : ℕ, 1 ≤ j → g (B.minAt j) ≤ B.maxAt 0 := fun j hj ↦ by
      let a : FinNat := B.blockFinNat 0
      let b : FinNat := B.blockFinNat j
      have hab : a.lt b := FinNat.lt_iff.mpr (B.maxAt_lt_minAt hj)
      have ha_nev : ¬ Even (Φ a) := Set.disjoint_left.mp hdisj (B.blockFinNat_mem_span 0)
      have hb_nev : ¬ Even (Φ b) := Set.disjoint_left.mp hdisj (B.blockFinNat_mem_span j)
      have hab_nev : ¬ Even (Φ (a.union b)) :=
        Set.disjoint_left.mp hdisj
          (union_mem_span_of_mem (B.blockFinNat_mem_span 0) (B.blockFinNat_mem_span j))
      have hadd : Φ (a.union b) = Φ a + Φ b + (if g b.min ≤ a.max then 1 else 0) :=
        adjCount_sort_union g hab
      change g b.min ≤ a.max
      by_contra hnot_le
      rw [ite_eq_right hnot_le, Nat.add_zero] at hadd
      rw [Nat.even_iff] at ha_nev hb_nev hab_nev
      omega
    refine Filter.mem_of_superset (hU.tailAfter_span_mem hBU (B.maxAt 0)) fun s hs ↦ ?_
    obtain ⟨hsB, hlt⟩ := B.mem_span_tailAfter_iff_lt_min.mp hs
    obtain ⟨j, hj_eq⟩ := minAt_first_of_mem_span hsB
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      subst hj0
      exact hlt.not_ge (hj_eq ▸ B.minAt_le_maxAt 0)
    change g s.min ≤ B.maxAt 0
    rw [hj_eq]
    exact hbound_pos j hj_pos

/-- For any stable ordered-union ultrafilter `U` on `FinNat`, `minMap U` is selective on `ℕ`. -/
theorem IsStableOrderedUnion.isSelective_minMap {U : Ultrafilter FinNat}
    (hU : IsStableOrderedUnion U) : (minMap U).IsSelective :=
  hU.1.isSelective_minMap

/-- For any stable ordered-union ultrafilter `U` on `FinNat`, `maxMap U` is selective on `ℕ`. -/
theorem IsStableOrderedUnion.isSelective_maxMap {U : Ultrafilter FinNat}
    (hU : IsStableOrderedUnion U) : (maxMap U).IsSelective :=
  hU.1.isSelective_maxMap

end MinMaxMaps

/-! ### 4. Existence Under the Continuum Hypothesis (`𝔠 = ℵ₁`) -/

section CHExistence

private lemma exists_leStar_of_leStar_chain {ι : Type*} [Countable ι] [LinearOrder ι]
    (F : ι → FinBlockSeq) (hchain : ∀ a b : ι, a ≤ b → (F b).leStar (F a)) :
    ∃ C : FinBlockSeq, ∀ i : ι, C.leStar (F i) := by
  classical
  by_cases hne : Nonempty ι
  · obtain ⟨seq, hsurj⟩ := exists_surjective_nat ι
    let M : ℕ → ι := Nat.rec (seq 0) fun k prev ↦ max prev (seq (k + 1))
    have hM_mono : Monotone M := monotone_nat_of_le_succ fun k ↦ le_max_left _ _
    have hseq_le_M : ∀ k : ℕ, seq k ≤ M k := fun k ↦ by
      cases k with
      | zero => exact le_rfl
      | succ k => exact le_max_right _ _
    let D : ℕ → FinBlockSeq := fun k ↦ F (M k)
    have hD_chain : ∀ j k : ℕ, j ≤ k → (D k).leStar (D j) := fun j k hjk ↦
      hchain (M j) (M k) (hM_mono hjk)
    choose tailN htailN using fun (k j : ℕ) (hjk : j ≤ k) ↦
      FinBlockSeq.leStar_iff.mp (hD_chain j k hjk)
    let bound (k : ℕ) : ℕ :=
      (Finset.Iic k).sup fun j ↦ if h : j ≤ k then tailN k j h else (0 : ℕ)
    let c : ℕ → FinNat := Nat.rec ((D 0).blockFinNat 0) fun k prev ↦
      ((D (k + 1)).tailAfter (max prev.max (bound (k + 1)))).blockFinNat 0
    have hc_lt : ∀ k : ℕ, (c k).max < (c (k + 1)).min := fun k ↦ by
      have hmem : (c (k + 1)).min ∈
          (D (k + 1)).tailAfter (max (c k).max (bound (k + 1))) 0 :=
        FinNat.min_mem _
      have hgt := (D (k + 1)).lt_of_mem_tailAfter (max (c k).max (bound (k + 1))) 0 hmem
      exact (le_max_left _ _).trans_lt hgt
    have hc_mem : ∀ j k : ℕ, j ≤ k → c k ∈ (D j).span := fun j k hjk ↦ by
      cases k with
      | zero =>
        have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjk
        subst hj0
        exact (D 0).blockFinNat_mem_span 0
      | succ d =>
        have htail_le_bound : tailN (d + 1) j hjk ≤ bound (d + 1) := by
          have h1 : tailN (d + 1) j hjk =
              if h : j ≤ d + 1 then tailN (d + 1) j h else (0 : ℕ) := (dite_eq_left hjk).symm
          rw [h1]
          exact Finset.le_sup
            (f := fun j ↦ if h : j ≤ d + 1 then tailN (d + 1) j h else (0 : ℕ))
            (Finset.mem_Iic.mpr hjk)
        have hle_max : tailN (d + 1) j hjk ≤ max (c d).max (bound (d + 1)) :=
          htail_le_bound.trans (le_max_right _ _)
        have hmem_tail : c (d + 1) ∈
            ((D (d + 1)).tailAfter (max (c d).max (bound (d + 1)))).span :=
          ((D (d + 1)).tailAfter (max (c d).max (bound (d + 1)))).blockFinNat_mem_span 0
        exact (htailN (d + 1) j hjk) ((D (d + 1)).tailAfter_antitone hle_max hmem_tail)
    let C : FinBlockSeq :=
      { toFun := fun k ↦ (c k).1
        isFinBlockSeq' := ⟨fun k ↦ (c k).2, fun k x hx y hy ↦
          FinNat.lt_iff_forall.mp (FinNat.lt_iff.mpr (hc_lt k)) x hx y hy⟩ }
    refine ⟨C, fun i ↦ ?_⟩
    obtain ⟨m, rfl⟩ := hsurj i
    have hC_Dm : C.leStar (D m) := by
      refine FinBlockSeq.leStar_iff_eventually_mem_span.mpr ⟨m, fun k hmk ↦ ?_⟩
      have heq : C.blockFinNat k = c k := Subtype.ext rfl
      rw [heq]
      exact hc_mem m k hmk
    exact hC_Dm.trans (hchain (seq m) (M m) (hseq_le_M m))
  · exact ⟨FinBlockSeq.singletons, fun i ↦ (hne ⟨i⟩).elim⟩

/-- Under `𝔠 = ℵ₁`, there exists a stable ordered-union ultrafilter on
`PaperLib.Order.FinNat`. -/
theorem exists_isStableOrderedUnion_of_continuum_eq_aleph_one (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ U : Ultrafilter FinNat, IsStableOrderedUnion U := by
  classical
  let T : Type := (ℵ₁ : Cardinal.{0}).ord.ToType
  have hmk_finNat : #FinNat = ℵ₀ := by
    refine le_antisymm Cardinal.mk_le_aleph0 ?_
    have hinj : Function.Injective FinNat.singleton := fun m n h ↦ by
      have := congrArg FinNat.min h
      simpa using this
    exact (Cardinal.mk_nat ▸ Cardinal.mk_le_of_injective hinj)
  have hcard : #(Set FinNat) = (𝔠 : Cardinal.{0}) := by
    rw [Cardinal.mk_set, hmk_finNat, Cardinal.two_power_aleph0]
  have hout : #T = (ℵ₁ : Cardinal.{0}) := by simp [T]
  obtain ⟨e⟩ := Cardinal.eq.mp ((hcard.trans hCH).trans hout.symm)
  have hcnt : ∀ b : T, (Set.Iio b).Countable := fun b ↦ by
    have hcnt_ord : (Set.Iio (Ordinal.ToType.mk.symm b : Ordinal.{0})).Countable :=
      Cardinal.countable_Iio_of_lt_omega_one (by simpa using (Ordinal.ToType.mk.symm b).2)
    have : Countable (Set.Iio (Ordinal.ToType.mk.symm b : Ordinal.{0})) := hcnt_ord.to_subtype
    let emb : Set.Iio b → Set.Iio (Ordinal.ToType.mk.symm b : Ordinal.{0}) :=
      fun x ↦ ⟨(Ordinal.ToType.mk.symm x.1 : Ordinal.{0}),
        (Ordinal.ToType.mk.symm.lt_iff_lt).mpr x.2⟩
    have hinj : Function.Injective emb := fun x₁ x₂ hEq ↦ by
      have hval : (emb x₁).1 = (emb x₂).1 := congrArg Subtype.val hEq
      exact Subtype.ext (Ordinal.ToType.mk.symm.injective (Subtype.ext hval))
    exact Set.countable_coe_iff.mp hinj.countable
  let GoodChainBelow (b : T) (fam : ∀ a : Set.Iio b, FinBlockSeq) : Prop :=
    ∀ a₁ a₂ : Set.Iio b, a₁ ≤ a₂ → (fam a₂).leStar (fam a₁)
  let step : ∀ (b : T), (∀ a < b, FinBlockSeq) → FinBlockSeq := fun b rec ↦
    let fam : ∀ a : Set.Iio b, FinBlockSeq := fun a ↦ rec a.1 a.2
    if hgood : GoodChainBelow b fam then
      let hdiag := @exists_leStar_of_leStar_chain (Set.Iio b) (hcnt b).to_subtype _ fam hgood
      (hdiag.choose.exists_le_monochromatic (e.symm b)).choose
    else FinBlockSeq.singletons
  let wfT : WellFounded (· < · : T → T → Prop) := IsWellOrder.wf
  let A : T → FinBlockSeq := WellFounded.fix wfT step
  have hchain : ∀ b : T, (∀ a < b, (A b).leStar (A a)) ∧
      ((A b).span ⊆ e.symm b ∨ Disjoint (A b).span (e.symm b)) := fun b ↦
    wfT.induction (C := fun b ↦ (∀ a < b, (A b).leStar (A a)) ∧
      ((A b).span ⊆ e.symm b ∨ Disjoint (A b).span (e.symm b))) b fun b ih ↦ by
      let fam : ∀ a : Set.Iio b, FinBlockSeq := fun a ↦ A a.1
      have hgood : GoodChainBelow b fam := fun a₁ a₂ hle ↦ by
        rcases lt_or_eq_of_le (Subtype.coe_le_coe.mpr hle) with hlt | hEq
        · exact (ih a₂.1 a₂.2).1 a₁.1 hlt
        · rw [show fam a₁ = fam a₂ from congrArg A hEq]
          exact FinBlockSeq.leStar_refl _
      have hstep_b : A b = step b (fun a _ ↦ A a) := WellFounded.fix_eq wfT step b
      dsimp only [step] at hstep_b
      rw [dite_eq_left hgood] at hstep_b
      let hdiag := @exists_leStar_of_leStar_chain (Set.Iio b) (hcnt b).to_subtype _ fam hgood
      let hmono := hdiag.choose.exists_le_monochromatic (e.symm b)
      have hAb : A b = hmono.choose := hstep_b
      rw [hAb]
      refine ⟨fun a hab ↦ ?_, hmono.choose_spec.2⟩
      exact (FinBlockSeq.leStar_of_le hmono.choose_spec.1).trans (hdiag.choose_spec ⟨a, hab⟩)
  have hle_star : ∀ {a b : T}, a ≤ b → (A b).leStar (A a) := fun hab ↦
    (lt_or_eq_of_le hab).elim (fun hlt ↦ (hchain _).1 _ hlt) fun hEq ↦ by
      subst hEq
      exact FinBlockSeq.leStar_refl _
  let F : Filter FinNat := ⨅ p : T × ℕ, Filter.principal ((A p.1).tailAfter p.2).span
  have hF_neBot : F.NeBot := by
    have : Nonempty FinNat := ⟨FinNat.singleton 0⟩
    have hne : Nonempty (T × ℕ) := ⟨(e Set.univ, 0)⟩
    have hdir : Directed (· ≥ ·) (fun p : T × ℕ ↦ Filter.principal ((A p.1).tailAfter p.2).span) :=
      fun p₁ p₂ ↦ by
        let b : T := max p₁.1 p₂.1
        obtain ⟨k₁, hk₁⟩ := FinBlockSeq.leStar_iff.mp (hle_star (le_max_left p₁.1 p₂.1))
        obtain ⟨k₂, hk₂⟩ := FinBlockSeq.leStar_iff.mp (hle_star (le_max_right p₁.1 p₂.1))
        let N : ℕ := max (max k₁ k₂) (max p₁.2 p₂.2)
        refine ⟨(b, N), ?_, ?_⟩
        · change Filter.principal ((A b).tailAfter N).span ≤
            Filter.principal ((A p₁.1).tailAfter p₁.2).span
          refine Filter.principal_mono.mpr fun s hs ↦ ?_
          obtain ⟨hsb, hsN⟩ := FinBlockSeq.mem_span_tailAfter_iff_lt_min.mp hs
          exact (A p₁.1).mem_span_tailAfter_iff_lt_min.mpr
            ⟨hk₁ ((A b).mem_span_tailAfter_iff_lt_min.mpr ⟨hsb, by omega⟩), by omega⟩
        · change Filter.principal ((A b).tailAfter N).span ≤
            Filter.principal ((A p₂.1).tailAfter p₂.2).span
          refine Filter.principal_mono.mpr fun s hs ↦ ?_
          obtain ⟨hsb, hsN⟩ := FinBlockSeq.mem_span_tailAfter_iff_lt_min.mp hs
          exact (A p₂.1).mem_span_tailAfter_iff_lt_min.mpr
            ⟨hk₂ ((A b).mem_span_tailAfter_iff_lt_min.mpr ⟨hsb, by omega⟩), by omega⟩
    exact Filter.iInf_neBot_of_directed hdir fun p ↦
      Filter.principal_neBot_iff.mpr ⟨((A p.1).tailAfter p.2).blockFinNat 0,
        ((A p.1).tailAfter p.2).blockFinNat_mem_span 0⟩
  obtain ⟨U, hUF⟩ := _root_.Ultrafilter.exists_le F
  have hAb_mem : ∀ b : T, (A b).span ∈ U := fun b ↦
    Filter.mem_of_superset (hUF (iInf_le (fun p : T × ℕ ↦
      Filter.principal ((A p.1).tailAfter p.2).span) (b, 0) (Filter.mem_principal_self _)))
      ((A b).tailAfter_le 0)
  have hOU : IsOrderedUnion U := fun S hSU ↦ by
    let b : T := e S
    have hAbU : (A b).span ∈ U := hAb_mem b
    rcases (hchain b).2 with hsub | hdisj
    · exact ⟨A b, hAbU, by simpa [b] using hsub⟩
    · exfalso
      have hsub : (A b).span ⊆ Sᶜ := Set.subset_compl_iff_disjoint_right.mpr
        (by simpa [b] using hdisj)
      exact U.empty_notMem (Set.inter_compl_self S ▸
        Filter.inter_mem hSU (Filter.mem_of_superset hAbU hsub))
  have hbdd_T : ∀ f : ℕ → T, ∃ b : T, ∀ n : ℕ, f n ≤ b := fun f ↦ by
    by_contra! hnot
    have hcov : (Set.univ : Set T) ⊆ ⋃ n : ℕ, Set.Iio (f n) := fun x _ ↦
      let ⟨n, hn⟩ := hnot x
      Set.mem_iUnion.mpr ⟨n, hn⟩
    have hcnt_T : Countable T :=
      Set.countable_univ_iff.mp (Set.Countable.mono hcov (Set.countable_iUnion fun n ↦ hcnt (f n)))
    have hle_aleph0 : #T ≤ ℵ₀ := Cardinal.mk_le_aleph0
    rw [hout] at hle_aleph0
    exact (Cardinal.aleph0_lt_aleph_one).not_ge hle_aleph0
  refine ⟨U, hOU, fun X hX ↦ ?_⟩
  let b : ℕ → T := fun n ↦ e (X n).span
  have hAb_le_X : ∀ n : ℕ, A (b n) ≤ X n := fun n ↦ by
    rcases (hchain (b n)).2 with hsub | hdisj
    · exact FinBlockSeq.le_iff_span_subset.mpr (by simpa [b] using hsub)
    · exfalso
      have hsub : (A (b n)).span ⊆ (X n).spanᶜ := Set.subset_compl_iff_disjoint_right.mpr
        (by simpa [b] using hdisj)
      exact U.empty_notMem (Set.inter_compl_self (X n).span ▸
        Filter.inter_mem (hX n) (Filter.mem_of_superset (hAb_mem (b n)) hsub))
  obtain ⟨b_star, hb_star⟩ := hbdd_T b
  exact ⟨A b_star, hAb_mem b_star, fun n ↦
    (hle_star (hb_star n)).trans (FinBlockSeq.leStar_of_le (hAb_le_X n))⟩

/-- Under `𝔠 = ℵ₁`, there exists a selective ordered-union ultrafilter on
`PaperLib.Order.FinNat`. -/
theorem exists_isSelectiveOrderedUnion_of_continuum_eq_aleph_one
    (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ U : Ultrafilter FinNat, IsSelectiveOrderedUnion U :=
  let ⟨U, hU⟩ := exists_isStableOrderedUnion_of_continuum_eq_aleph_one hCH
  ⟨U, hU.isSelectiveOrderedUnion⟩

/-- Under `𝔠 = ℵ₁`, there exists an ordered-union ultrafilter on `PaperLib.Order.FinNat`. -/
theorem exists_isOrderedUnion_of_continuum_eq_aleph_one (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ U : Ultrafilter FinNat, IsOrderedUnion U :=
  let ⟨U, hU⟩ := exists_isStableOrderedUnion_of_continuum_eq_aleph_one hCH
  ⟨U, hU.isOrderedUnion⟩

/-- Under `Cardinal.ContinuumHypothesis`, there exists a stable ordered-union ultrafilter on
`PaperLib.Order.FinNat`. -/
theorem exists_isStableOrderedUnion_of_continuumHypothesis
    (hCH : Cardinal.ContinuumHypothesis) :
    ∃ U : Ultrafilter FinNat, IsStableOrderedUnion U :=
  exists_isStableOrderedUnion_of_continuum_eq_aleph_one
    (Cardinal.continuumHypothesis_iff.mp hCH)

end CHExistence

end PaperLib.Ultrafilter
