/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SetFamily.LexInitialSegment

import PaperLib.Combinatorics.SetFamily.LovaszShadow
import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-!
# Disjoint Shadows, Asymmetric Hilton Lemma, and Füredi–Griggs–Mörs Theorem

This module develops the disjoint shadow `𝒟_ℓ(ℱ)` of a finite set family, establishes Hilton's
asymmetric lexicographic-initial-segment theorem for cross-intersecting families of arbitrary
uniformities `k + ℓ ≤ n`, and proves the Füredi–Griggs–Mörs minimum shadow bound together with its
exact principal-star rigidity characterization. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Finset.disjointShadow`: the `ℓ`-uniform disjoint shadow of a family `ℱ`, collecting all
  `ℓ`-element subsets of the ground type disjoint from at least one member of `ℱ`.

## Main results

* `PaperLib.Finset.disjointShadow_def`, `PaperLib.Finset.mem_disjointShadow`,
  `PaperLib.Finset.disjointShadow_empty`, `PaperLib.Finset.disjointShadow_mono`,
  `PaperLib.Finset.sized_disjointShadow`,
  `PaperLib.Finset.crossIntersecting_iff_disjoint_disjointShadow`,
  `PaperLib.Finset.card_add_card_disjointShadow_le_choose`,
  `PaperLib.Finset.card_le_choose_sub_card_disjointShadow_of_crossIntersecting`,
  `PaperLib.Finset.card_disjointShadow_filter_subset`,
  `PaperLib.Finset.disjointShadow_eq_shadow_iterate_compls`: basic API for `disjointShadow`,
  cross-intersection equivalence, exact evaluation on `r`-element principal stars, and
  identification with the iterated complement shadow `∂^[Fintype.card α - k - ℓ] (ℱᶜˢ)`.
* `PaperLib.Finset.lexInitSeg_crossIntersecting_of_add_le`,
  `PaperLib.Finset.IsLexInitSeg.crossIntersecting_of_add_le`,
  `PaperLib.Finset.exists_isLexInitSeg_crossIntersecting_of_add_le`: Hilton's asymmetric lemma on
  `Fin n` and arbitrary finite linearly ordered ground types for `k + ℓ ≤ n`.
* `PaperLib.Finset.choose_le_card_disjointShadow`,
  `PaperLib.Finset.exists_subset_eq_powersetCard_filter_of_card_disjointShadow_eq`,
  `PaperLib.Finset.card_disjointShadow_eq_choose_iff`,
  `PaperLib.Finset.choose_lt_card_disjointShadow_of_not_forall_subset`: Füredi–Griggs–Mörs minimum
  disjoint-shadow theorem and exact principal-star equality characterization for `1 ≤ ℓ`,
  `k + ℓ < n`, and `r ≤ k`.

## References

* A. J. W. Hilton, *An intersection theorem for a collection of families of subsets of a finite
  set*, J. London Math. Soc. (2) **15** (1977), 369–376, `doi:10.1112/jlms/s2-15.3.369`.
* Z. Füredi, J. R. Griggs, and M. Mörs, personal communication cited in K. Engel, *Sperner
  Theory*, Encyclopedia of Mathematics and its Applications **65**, Cambridge University Press,
  Cambridge, 1997, `doi:10.1017/cbo9780511574719`.
* S. Jukna, *Extremal Combinatorics*, 2nd ed., Texts in Theoretical Computer Science,
  Springer, Heidelberg, 2011, `doi:10.1007/978-3-642-17364-6`.

## Tags

extremal set theory, disjoint shadow, Kruskal–Katona theorem, cross-intersecting families
-/

public section

open _root_.Finset

open scoped FinsetFamily

namespace PaperLib.Finset

/-! ### 1. Disjoint shadow operator and basic API -/

section DisjointShadowAPI

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The `ℓ`-uniform *disjoint shadow* `𝒟_ℓ(ℱ)` of a family `ℱ : Finset (Finset α)`, consisting of
all `ℓ`-element subsets `D ⊆ Finset.univ` that are disjoint from at least one member `F ∈ ℱ`. -/
@[expose]
def disjointShadow (ℓ : ℕ) (ℱ : Finset (Finset α)) : Finset (Finset α) :=
  (univ.powersetCard ℓ).filter fun D ↦ ∃ F ∈ ℱ, Disjoint D F

/-- Definitional unfolding of `PaperLib.Finset.disjointShadow`. -/
theorem disjointShadow_def (ℓ : ℕ) (ℱ : Finset (Finset α)) :
    disjointShadow ℓ ℱ = (univ.powersetCard ℓ).filter fun D ↦ ∃ F ∈ ℱ, Disjoint D F := rfl

/-- Membership characterization for `PaperLib.Finset.disjointShadow`. -/
@[simp, grind =] theorem mem_disjointShadow {ℓ : ℕ} {ℱ : Finset (Finset α)} {D : Finset α} :
    D ∈ disjointShadow ℓ ℱ ↔ #D = ℓ ∧ ∃ F ∈ ℱ, Disjoint D F := by
  simp [disjointShadow_def]

/-- The disjoint shadow of the empty family is empty. -/
@[simp] theorem disjointShadow_empty (ℓ : ℕ) :
    disjointShadow ℓ (∅ : Finset (Finset α)) = ∅ := by
  ext D; simp

/-- Monotonicity of `PaperLib.Finset.disjointShadow` under family inclusion. -/
@[gcongr] theorem disjointShadow_mono {ℓ : ℕ} {ℱ₁ ℱ₂ : Finset (Finset α)} (h : ℱ₁ ⊆ ℱ₂) :
    disjointShadow ℓ ℱ₁ ⊆ disjointShadow ℓ ℱ₂ := by
  intro D hD
  obtain ⟨hDℓ, F, hF, hdisj⟩ := mem_disjointShadow.mp hD
  exact mem_disjointShadow.mpr ⟨hDℓ, F, h hF, hdisj⟩

/-- Every member of `disjointShadow ℓ ℱ` has cardinality `ℓ`. -/
theorem sized_disjointShadow (ℓ : ℕ) (ℱ : Finset (Finset α)) :
    (disjointShadow ℓ ℱ : Set (Finset α)).Sized ℓ :=
  fun _D hD ↦ (mem_disjointShadow.mp hD).1

/-- For an `ℓ`-sized family `𝒢`, `ℱ` and `𝒢` are cross-intersecting iff `𝒢` and
`disjointShadow ℓ ℱ` are disjoint. -/
theorem crossIntersecting_iff_disjoint_disjointShadow {ℓ : ℕ} {ℱ 𝒢 : Finset (Finset α)}
    (h𝒢 : (𝒢 : Set (Finset α)).Sized ℓ) :
    Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α)) ↔
      Disjoint 𝒢 (disjointShadow ℓ ℱ) := by
  rw [disjoint_left]
  refine ⟨fun hcross G hG hD ↦ ?_, fun hdisj F hF G hG hFG ↦ ?_⟩
  · obtain ⟨_, F, hF, hDF⟩ := mem_disjointShadow.mp hD
    exact hcross hF hG hDF.symm
  · exact hdisj hG (mem_disjointShadow.mpr ⟨h𝒢 hG, F, hF, hFG.symm⟩)

/-- Cardinality bound for an `ℓ`-sized family `𝒢` cross-intersecting with `ℱ`:
`#𝒢 + #(disjointShadow ℓ ℱ) ≤ (Fintype.card α).choose ℓ`. -/
theorem card_add_card_disjointShadow_le_choose {ℓ : ℕ} {ℱ 𝒢 : Finset (Finset α)}
    (h𝒢 : (𝒢 : Set (Finset α)).Sized ℓ)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    #𝒢 + #(disjointShadow ℓ ℱ) ≤ (Fintype.card α).choose ℓ := by
  have hdisj : Disjoint 𝒢 (disjointShadow ℓ ℱ) :=
    (crossIntersecting_iff_disjoint_disjointShadow h𝒢).mp hcross
  have hunion : ((𝒢 ∪ disjointShadow ℓ ℱ : Finset (Finset α)) : Set (Finset α)).Sized ℓ := by
    rw [coe_union, Set.sized_union]
    exact ⟨h𝒢, sized_disjointShadow ℓ ℱ⟩
  rw [← card_union_of_disjoint hdisj]
  exact hunion.card_le

/-- Equivalent subtraction form of `card_add_card_disjointShadow_le_choose`. -/
theorem card_le_choose_sub_card_disjointShadow_of_crossIntersecting {ℓ : ℕ}
    {ℱ 𝒢 : Finset (Finset α)} (h𝒢 : (𝒢 : Set (Finset α)).Sized ℓ)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    #𝒢 ≤ (Fintype.card α).choose ℓ - #(disjointShadow ℓ ℱ) :=
  Nat.le_sub_of_add_le (card_add_card_disjointShadow_le_choose h𝒢 hcross)

/-- Exact evaluation of `disjointShadow` on a `k`-uniform principal `r`-star
`{F ∈ univ.powersetCard k | R ⊆ F}`: when `k + ℓ ≤ Fintype.card α` and `#R ≤ k`, its `ℓ`-uniform
disjoint shadow consists of all `ℓ`-subsets disjoint from `R`, so its cardinality equals
`(Fintype.card α - #R).choose ℓ`. -/
theorem card_disjointShadow_filter_subset {k ℓ : ℕ} (hkl : k + ℓ ≤ Fintype.card α)
    {R : Finset α} (hRk : #R ≤ k) :
    #(disjointShadow ℓ ((univ.powersetCard k).filter (R ⊆ ·))) =
      (Fintype.card α - #R).choose ℓ := by
  have heq : disjointShadow ℓ ((univ.powersetCard k).filter (R ⊆ ·)) =
      (univ \ R).powersetCard ℓ := by
    ext D
    simp only [mem_disjointShadow, mem_filter, mem_powersetCard, subset_univ, true_and,
      subset_sdiff]
    constructor
    · rintro ⟨hDℓ, F, ⟨-, hRF⟩, hDF⟩
      exact ⟨hDF.mono_right hRF, hDℓ⟩
    · rintro ⟨hDR, hDℓ⟩
      have hkR_le : k - #R ≤ #(univ \ (R ∪ D)) := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, card_union_of_disjoint hDR.symm, hDℓ]
        omega
      obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hkR_le
      have hTu : Disjoint T (R ∪ D) := disjoint_sdiff_self_left.mono_left hTsub
      have hTR : Disjoint T R := hTu.mono_right subset_union_left
      have hTD : Disjoint T D := hTu.mono_right subset_union_right
      refine ⟨hDℓ, R ∪ T, ?_, disjoint_union_right.mpr ⟨hDR, hTD.symm⟩⟩
      refine ⟨?_, subset_union_left⟩
      rw [card_union_of_disjoint hTR.symm, hTcard, Nat.add_sub_of_le hRk]
  rw [heq, card_powersetCard, card_sdiff_of_subset (subset_univ R), card_univ]

/-- For any `k`-sized family `ℱ` with `k + ℓ ≤ Fintype.card α`, `disjointShadow ℓ ℱ` coincides
with the iterated lower shadow `∂^[Fintype.card α - k - ℓ] (ℱᶜˢ)`. -/
theorem disjointShadow_eq_shadow_iterate_compls {k ℓ : ℕ} (hkl : k + ℓ ≤ Fintype.card α)
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized k) :
    disjointShadow ℓ ℱ = ∂^[Fintype.card α - k - ℓ] (ℱᶜˢ) := by
  ext D
  rw [mem_disjointShadow, mem_shadow_iterate_iff_exists_sdiff]
  constructor
  · rintro ⟨hDℓ, F, hF, hDF⟩
    refine ⟨Fᶜ, mem_compls.mpr (by simpa [compl_compl] using hF),
      subset_compl_iff_disjoint_right.mpr hDF, ?_⟩
    rw [card_sdiff_of_subset (subset_compl_iff_disjoint_right.mpr hDF), card_compl, hℱ hF, hDℓ]
  · rintro ⟨C, hC, hDC, hdiff⟩
    have hFc : Cᶜ ∈ ℱ := by
      simpa [compl_compl] using mem_compls.mp hC
    have hD_card : #D = ℓ := by
      have hsub := card_sdiff_of_subset hDC
      have hC_card : #C = Fintype.card α - k := by
        rw [← compl_compl C, card_compl, hℱ hFc]
      have hDC_le : #D ≤ #C := card_le_card hDC
      omega
    exact ⟨hD_card, Cᶜ, hFc, disjoint_compl_right.mono_left hDC⟩

end DisjointShadowAPI

/-! ### 2. Asymmetric Hilton's lemma on lexicographic initial segments -/

section AsymmetricHilton

private lemma mem_image_revCompl' {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {A : Finset (Fin n)} :
    A ∈ 𝒜.image revCompl ↔ revCompl A ∈ 𝒜 :=
  mem_image.trans ⟨fun ⟨_, hB, hBA⟩ ↦ by rwa [← hBA, revCompl_revCompl],
    fun h ↦ ⟨revCompl A, h, revCompl_revCompl A⟩⟩

private lemma mem_image_revSet' {n : ℕ} {𝒜 : Finset (Finset (Fin n))} {A : Finset (Fin n)} :
    A ∈ 𝒜.image revSet ↔ revSet A ∈ 𝒜 :=
  mem_image.trans ⟨fun ⟨_, hB, hBA⟩ ↦ by rwa [← hBA, revSet_revSet],
    fun h ↦ ⟨revSet A, h, revSet_revSet A⟩⟩

private lemma image_revCompl_eq_compls_image_revSet' {n : ℕ} (𝒜 : Finset (Finset (Fin n))) :
    𝒜.image revCompl = (𝒜.image revSet)ᶜˢ := by
  ext A; rw [mem_image_revCompl', mem_compls, mem_image_revSet', revCompl_eq_compl_revSet,
    revSet_compl]

private lemma crossIntersecting_image_revSet' {n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (h : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) (ℬ : Set (Finset (Fin n)))) :
    Set.CrossIntersecting ((𝒜.image revSet : Finset (Finset (Fin n))) : Set (Finset (Fin n)))
      ((ℬ.image revSet : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := fun A hA B hB ↦ by
  rw [mem_coe, mem_image_revSet'] at hA hB; rw [← revSet_disjoint_iff]; exact h hA hB

private lemma isInitSeg_shadow_iterate' {n d r : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h : Colex.IsInitSeg 𝒜 r) : Colex.IsInitSeg (∂^[d] 𝒜) (r - d) := by
  induction d generalizing r 𝒜 with
  | zero => simpa using h
  | succ d ih =>
    rw [Function.iterate_succ_apply, show r - (d + 1) = r - 1 - d by omega]
    exact ih h.shadow

private lemma isInitSeg_powersetCard_sdiff_image_revSet' {n k : ℕ}
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : IsLexInitSeg 𝒜 k) :
    Colex.IsInitSeg (((univ : Finset (Fin n)).powersetCard k) \ 𝒜.image revSet) k := by
  refine ⟨fun B hB ↦ mem_powersetCard_univ.mp (mem_sdiff.mp hB).1, fun B C hB ⟨hlt, hCcard⟩ ↦ ?_⟩
  rcases mem_sdiff.mp hB with ⟨hBk, hBnot⟩
  refine mem_sdiff.mpr ⟨mem_powersetCard_univ.mpr hCcard, fun hCmem ↦ hBnot ?_⟩
  rw [mem_image_revSet'] at hCmem ⊢
  exact h𝒜.mem_of_lexLt hCmem (by rw [card_revSet, mem_powersetCard_univ.mp hBk])
    (by rwa [lexLt_iff_toColex_revSet, revSet_revSet, revSet_revSet])

/-- **Asymmetric Hilton's Lemma (1976)** on `Fin n`: if `k + ℓ ≤ n` and `ℱ, 𝒢` are
cross-intersecting `k`-sized and `ℓ`-sized families on `Fin n`, then the lexicographic initial
segments `lexInitSeg n k #ℱ` and `lexInitSeg n ℓ #𝒢` of the same cardinalities are also
cross-intersecting. -/
theorem lexInitSeg_crossIntersecting_of_add_le {n k ℓ : ℕ} (hkl : k + ℓ ≤ n)
    {ℱ 𝒢 : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized k)
    (h𝒢 : (𝒢 : Set (Finset (Fin n))).Sized ℓ)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset (Fin n))) (𝒢 : Set (Finset (Fin n)))) :
    Set.CrossIntersecting (lexInitSeg n k #ℱ : Set (Finset (Fin n)))
      (lexInitSeg n ℓ #𝒢 : Set (Finset (Fin n))) := by
  -- Step 1: Handle empty families and normalize `ℒ` and `ℒ'` to `Colex.IsInitSeg` via `revCompl`.
  rcases eq_empty_or_nonempty ℱ with rfl | _
  · simp
  rcases eq_empty_or_nonempty 𝒢 with rfl | _
  · simp
  have hkn : k ≤ n := by omega
  set ℒ := lexInitSeg n k #ℱ
  set ℒ' := lexInitSeg n ℓ #𝒢
  have hℒ_card : #ℒ = #ℱ := card_lexInitSeg_of_le (by simpa [Fintype.card_fin] using hℱ.card_le)
  have hℒ'_card : #ℒ' = #𝒢 := card_lexInitSeg_of_le (by simpa [Fintype.card_fin] using h𝒢.card_le)
  have h𝒞 : Colex.IsInitSeg (ℒ.image revCompl) (n - k) :=
    (isLexInitSeg_iff_colex_image_revCompl hkn).mp (isLexInitSeg_lexInitSeg n k #ℱ)
  have hℱ_rev :
      ((ℱ.image revCompl : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Sized (n - k) :=
    fun C hC ↦ by rcases mem_image.mp (mem_coe.mp hC) with ⟨A, hA, rfl⟩; rw [card_revCompl, hℱ hA]
  have hcard_eq : #(ℒ.image revCompl) = #(ℱ.image revCompl) := by
    rw [card_image_of_injective _ revCompl_injective,
      card_image_of_injective _ revCompl_injective, hℒ_card]
  -- Step 2: Apply iterated Kruskal–Katona and compare `∂^[n - k - ℓ] (ℒ.image revCompl)` with
  -- `(univ.powersetCard ℓ) \ ℒ'.image revSet` in `Colex` initial-segment order.
  have hkk : #(∂^[n - k - ℓ] (ℒ.image revCompl)) ≤ #(∂^[n - k - ℓ] (ℱ.image revCompl)) :=
    iterated_kk hℱ_rev hcard_eq.le h𝒞
  have hsum_ℱ : #𝒢 + #(∂^[n - k - ℓ] (ℱ.image revCompl)) ≤ n.choose ℓ := by
    have hsz₁ : ((ℱ.image revSet : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Sized k :=
      fun C hC ↦ by rcases mem_image.mp (mem_coe.mp hC) with ⟨A, hA, rfl⟩; rw [card_revSet, hℱ hA]
    have hsz₂ : ((𝒢.image revSet : Finset (Finset (Fin n))) : Set (Finset (Fin n))).Sized ℓ :=
      fun C hC ↦ by rcases mem_image.mp (mem_coe.mp hC) with ⟨A, hA, rfl⟩; rw [card_revSet, h𝒢 hA]
    have htot := card_add_card_shadow_iterate_compls_le_choose_fin hkl hsz₁ hsz₂
      (crossIntersecting_image_revSet' hcross)
    rwa [← image_revCompl_eq_compls_image_revSet', card_image_of_injective _ revSet_injective]
      at htot
  set 𝒮 := ∂^[n - k - ℓ] (ℒ.image revCompl)
  set 𝒟 := ((univ : Finset (Fin n)).powersetCard ℓ) \ ℒ'.image revSet
  have h𝒮_init : Colex.IsInitSeg 𝒮 ℓ := by
    simpa [𝒮, show n - k - (n - k - ℓ) = ℓ by omega] using
      isInitSeg_shadow_iterate' (d := n - k - ℓ) h𝒞
  have h𝒟_init : Colex.IsInitSeg 𝒟 ℓ :=
    isInitSeg_powersetCard_sdiff_image_revSet' (isLexInitSeg_lexInitSeg n ℓ #𝒢)
  have hℒ'_sub : ℒ'.image revSet ⊆ (univ : Finset (Fin n)).powersetCard ℓ := fun C hC ↦ by
    rcases mem_image.mp hC with ⟨B, hB, rfl⟩
    exact mem_powersetCard_univ.mpr ((card_revSet B).trans (sized_lexInitSeg n ℓ #𝒢 hB))
  have h𝒟_card : #𝒟 = n.choose ℓ - #𝒢 := by
    rw [card_sdiff_of_subset hℒ'_sub, card_powersetCard, card_univ, Fintype.card_fin,
      card_image_of_injective _ revSet_injective, hℒ'_card]
  have hsub : 𝒮 ⊆ 𝒟 := (h𝒮_init.total h𝒟_init).elim id fun h2 ↦
    (eq_of_subset_of_card_le h2 (by omega : #𝒮 ≤ #𝒟)).symm.subset
  -- Step 3: Deduce cross-intersection of `ℒ` and `ℒ'` from `𝒮 ⊆ 𝒟`.
  intro A hA B hB hdisj
  have hBrev_sub : revSet B ⊆ revCompl A := fun x hx ↦
    mem_revCompl.mpr (disjoint_right.mp hdisj (mem_revSet.mp hx))
  have hB_shad : revSet B ∈ 𝒮 := mem_shadow_iterate_iff_exists_sdiff.mpr
    ⟨revCompl A, mem_image_of_mem revCompl hA, hBrev_sub, by
      rw [card_sdiff_of_subset hBrev_sub, card_revCompl, card_revSet,
        sized_lexInitSeg n k #ℱ hA, sized_lexInitSeg n ℓ #𝒢 hB]⟩
  exact (mem_sdiff.mp (hsub hB_shad)).2 (mem_image_of_mem revSet hB)

private lemma lexLt_image_orderIso' {α β : Type*} [LinearOrder α] [LinearOrder β] (e : α ≃o β)
    {A B : Finset α} : lexLt (A.image e) (B.image e) ↔ lexLt A B := by
  rw [lexLt_iff_exists_mem_notMem_forall_lt, lexLt_iff_exists_mem_notMem_forall_lt]
  constructor
  · rintro ⟨y, hyA, hyB, hpre⟩
    rcases mem_image.mp hyA with ⟨a, haA, rfl⟩
    refine ⟨a, haA, fun haB ↦ hyB (mem_image_of_mem e haB), fun b hba ↦ ?_⟩
    simpa [e.injective.eq_iff] using hpre (e b) (e.lt_iff_lt.mpr hba)
  · rintro ⟨a, haA, haB, hpre⟩
    refine ⟨e a, mem_image_of_mem e haA, ?_, fun y hya ↦ ?_⟩
    · rintro hyB; rcases mem_image.mp hyB with ⟨a', ha'B, heq⟩
      exact haB (e.injective heq ▸ ha'B)
    · obtain ⟨b, rfl⟩ : ∃ b, e b = y := ⟨e.symm y, e.apply_symm_apply y⟩
      simpa [e.injective.eq_iff] using hpre b (e.lt_iff_lt.mp hya)

private lemma isLexInitSeg_image_orderIso' {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) {k : ℕ} {𝒜 : Finset (Finset α)} (h𝒜 : IsLexInitSeg 𝒜 k) :
    IsLexInitSeg (𝒜.image fun A ↦ A.image e) k := by
  refine ⟨fun C hC ↦ ?_, fun C D hC hDk hlt ↦ ?_⟩
  · rcases mem_image.mp (mem_coe.mp hC) with ⟨A, hA, rfl⟩
    rw [card_image_of_injective A e.injective, h𝒜.sized hA]
  · rcases mem_image.mp hC with ⟨A, hA, rfl⟩
    let B : Finset α := D.image e.symm
    have hBD : B.image e = D := by ext y; simp [B]
    have hBk : #B = k := by rw [← hDk, ← hBD, card_image_of_injective B e.injective]
    rw [← hBD] at hlt ⊢
    exact mem_image_of_mem (fun S ↦ S.image e)
      (h𝒜.mem_of_lexLt hA hBk ((lexLt_image_orderIso' e).mp hlt))

/-- `IsLexInitSeg` formulation of **Asymmetric Hilton's Lemma** on any finite linearly ordered
ground type `α`: if `k + ℓ ≤ Fintype.card α`, `ℱ, 𝒢` are cross-intersecting `k`-sized and
`ℓ`-sized families, and `ℒ, ℒ'` are `k`- and `ℓ`-uniform lexicographic initial segments with
`#ℒ ≤ #ℱ` and `#ℒ' ≤ #𝒢`, then `ℒ` and `ℒ'` are cross-intersecting. -/
theorem IsLexInitSeg.crossIntersecting_of_add_le {α : Type*} [LinearOrder α] [Fintype α]
    {k ℓ : ℕ} (hkl : k + ℓ ≤ Fintype.card α) {ℱ 𝒢 ℒ ℒ' : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k) (h𝒢 : (𝒢 : Set (Finset α)).Sized ℓ)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α)))
    (hℒ : IsLexInitSeg ℒ k) (hℒ' : IsLexInitSeg ℒ' ℓ)
    (hle : #ℒ ≤ #ℱ) (hle' : #ℒ' ≤ #𝒢) :
    Set.CrossIntersecting (ℒ : Set (Finset α)) (ℒ' : Set (Finset α)) := by
  set n := Fintype.card α
  let e : α ≃o Fin n := (Fintype.orderIsoFinOfCardEq (α := α) rfl).symm
  let mapSet : Finset α → Finset (Fin n) := fun A ↦ A.image e
  have hmap_inj : Function.Injective mapSet := fun A B h ↦ by
    ext x; simpa [mapSet, e.injective.eq_iff] using Finset.ext_iff.mp h (e x)
  set ℱ₁ := ℱ.image mapSet
  set 𝒢₁ := 𝒢.image mapSet
  have hℱ₁_sz : (ℱ₁ : Set (Finset (Fin n))).Sized k := fun C hC ↦ by
    rcases mem_image.mp (mem_coe.mp hC) with ⟨A, hA, rfl⟩
    rw [card_image_of_injective A e.injective, hℱ hA]
  have h𝒢₁_sz : (𝒢₁ : Set (Finset (Fin n))).Sized ℓ := fun C hC ↦ by
    rcases mem_image.mp (mem_coe.mp hC) with ⟨A, hA, rfl⟩
    rw [card_image_of_injective A e.injective, h𝒢 hA]
  have hcross₁ :
      Set.CrossIntersecting (ℱ₁ : Set (Finset (Fin n))) (𝒢₁ : Set (Finset (Fin n))) := by
    intro C hC D hD hdisj
    rcases mem_image.mp (mem_coe.mp hC) with ⟨A, hA, rfl⟩
    rcases mem_image.mp (mem_coe.mp hD) with ⟨B, hB, rfl⟩
    exact hcross hA hB (disjoint_left.mpr fun x hxA hxB ↦
      disjoint_left.mp hdisj (mem_image_of_mem e hxA) (mem_image_of_mem e hxB))
  have hhilton := lexInitSeg_crossIntersecting_of_add_le hkl hℱ₁_sz h𝒢₁_sz hcross₁
  have hsub₁ : ℒ.image mapSet ⊆ lexInitSeg n k #ℱ₁ := by
    rw [isLexInitSeg_iff_eq_lexInitSeg.mp (isLexInitSeg_image_orderIso' e hℒ)]
    refine lexInitSeg_mono ?_
    rwa [card_image_of_injective _ hmap_inj, card_image_of_injective _ hmap_inj]
  have hsub₁' : ℒ'.image mapSet ⊆ lexInitSeg n ℓ #𝒢₁ := by
    rw [isLexInitSeg_iff_eq_lexInitSeg.mp (isLexInitSeg_image_orderIso' e hℒ')]
    refine lexInitSeg_mono ?_
    rwa [card_image_of_injective _ hmap_inj, card_image_of_injective _ hmap_inj]
  intro A hA B hB hdisj
  refine hhilton (hsub₁ (mem_image_of_mem mapSet hA)) (hsub₁' (mem_image_of_mem mapSet hB)) ?_
  rw [disjoint_left]
  rintro y hyA hyB
  rcases mem_image.mp hyA with ⟨a, haA, rfl⟩
  rcases mem_image.mp hyB with ⟨b, hbB, heq⟩
  exact disjoint_left.mp hdisj haA (e.injective heq ▸ hbB)

/-- Existence of cross-intersecting lexicographic initial segments of the same cardinalities for
distinct uniformities `k + ℓ ≤ Fintype.card α` on any finite linearly ordered type `α`. -/
theorem exists_isLexInitSeg_crossIntersecting_of_add_le {α : Type*} [LinearOrder α] [Fintype α]
    {k ℓ : ℕ} (hkl : k + ℓ ≤ Fintype.card α) {ℱ 𝒢 : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k) (h𝒢 : (𝒢 : Set (Finset α)).Sized ℓ)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    ∃ ℒ ℒ' : Finset (Finset α),
      IsLexInitSeg ℒ k ∧ IsLexInitSeg ℒ' ℓ ∧ #ℒ = #ℱ ∧ #ℒ' = #𝒢 ∧
        Set.CrossIntersecting (ℒ : Set (Finset α)) (ℒ' : Set (Finset α)) := by
  set n := Fintype.card α
  let e : α ≃o Fin n := (Fintype.orderIsoFinOfCardEq (α := α) rfl).symm
  have hunmap_inj : Function.Injective (fun C : Finset (Fin n) ↦ C.image e.symm) := fun C D h ↦ by
    ext x; simpa [e.symm.injective.eq_iff] using Finset.ext_iff.mp h (e.symm x)
  set ℒ := (lexInitSeg n k #ℱ).image fun C ↦ C.image e.symm
  set ℒ' := (lexInitSeg n ℓ #𝒢).image fun C ↦ C.image e.symm
  have hℒ_card : #ℒ = #ℱ :=
    (card_image_of_injective _ hunmap_inj).trans (card_lexInitSeg_of_le hℱ.card_le)
  have hℒ'_card : #ℒ' = #𝒢 :=
    (card_image_of_injective _ hunmap_inj).trans (card_lexInitSeg_of_le h𝒢.card_le)
  have hℒ_init : IsLexInitSeg ℒ k :=
    isLexInitSeg_image_orderIso' e.symm (isLexInitSeg_lexInitSeg n k #ℱ)
  have hℒ'_init : IsLexInitSeg ℒ' ℓ :=
    isLexInitSeg_image_orderIso' e.symm (isLexInitSeg_lexInitSeg n ℓ #𝒢)
  exact ⟨ℒ, ℒ', hℒ_init, hℒ'_init, hℒ_card, hℒ'_card,
    IsLexInitSeg.crossIntersecting_of_add_le hkl hℱ h𝒢 hcross hℒ_init hℒ'_init
      hℒ_card.le hℒ'_card.le⟩

end AsymmetricHilton

/-! ### 3. Füredi–Griggs–Mörs minimum disjoint shadow theorem -/

section FurediGriggsMors

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma card_compls_eq_choose {k r : ℕ} (hkn : k ≤ Fintype.card α) (hrk : r ≤ k)
    {ℱ : Finset (Finset α)} (hcard : #ℱ = (Fintype.card α - r).choose (k - r)) :
    #(ℱᶜˢ) = (Fintype.card α - r).choose (Fintype.card α - k) := by
  rw [card_compls, hcard, ← Nat.choose_symm (by omega : k - r ≤ Fintype.card α - r)]
  congr 1; omega

/-- **Füredi–Griggs–Mörs Lower Bound (1985/1986)**: if `k + ℓ ≤ Fintype.card α`, `r ≤ k`, and
`ℱ : Finset (Finset α)` is `k`-sized of cardinality `(Fintype.card α - r).choose (k - r)`, then
`#(disjointShadow ℓ ℱ) ≥ (Fintype.card α - r).choose ℓ`. -/
theorem choose_le_card_disjointShadow {k ℓ r : ℕ} (hkl : k + ℓ ≤ Fintype.card α) (hrk : r ≤ k)
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized k)
    (hcard : #ℱ = (Fintype.card α - r).choose (k - r)) :
    (Fintype.card α - r).choose ℓ ≤ #(disjointShadow ℓ ℱ) := by
  set n := Fintype.card α
  rw [disjointShadow_eq_shadow_iterate_compls hkl hℱ]
  have hℱc_sz : (ℱᶜˢ : Set (Finset α)).Sized (n - k) := hℱ.compls
  have hcard_c : #(ℱᶜˢ) = (n - r).choose (n - k) :=
    card_compls_eq_choose (by omega) hrk hcard
  have hreal : Ring.choose ((n - r : ℕ) : ℝ) ℓ ≤ (#(∂^[n - k - ℓ] (ℱᶜˢ)) : ℝ) := by
    have hlov := choose_sub_le_card_shadow_iterate (r := n - k) (k := n - k - ℓ)
      (by omega) (by exact_mod_cast (by omega : n - k ≤ n - r) :
        ((n - k : ℕ) : ℝ) ≤ ((n - r : ℕ) : ℝ)) hℱc_sz
      (by rw [Ring.choose_natCast, hcard_c])
    rwa [show n - k - (n - k - ℓ) = ℓ by omega] at hlov
  rw [Ring.choose_natCast] at hreal
  exact_mod_cast hreal

/-- **Füredi–Griggs–Mörs Equality Rigidity**: if `1 ≤ ℓ`, `k + ℓ < Fintype.card α`, `r ≤ k`,
`ℱ` is `k`-sized of cardinality `(Fintype.card α - r).choose (k - r)`, and
`#(disjointShadow ℓ ℱ) = (Fintype.card α - r).choose ℓ`, then `ℱ` is the full `k`-uniform star
containing some `r`-element subset `R : Finset α`. -/
theorem exists_subset_eq_powersetCard_filter_of_card_disjointShadow_eq {k ℓ r : ℕ}
    (hℓ : 1 ≤ ℓ) (hkl : k + ℓ < Fintype.card α) (hrk : r ≤ k) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k) (hcard : #ℱ = (Fintype.card α - r).choose (k - r))
    (heq : #(disjointShadow ℓ ℱ) = (Fintype.card α - r).choose ℓ) :
    ∃ R : Finset α, #R = r ∧ ℱ = (univ.powersetCard k).filter (R ⊆ ·) := by
  set n := Fintype.card α
  rcases eq_or_lt_of_le hrk with heq_rk | hrk_lt
  · -- Step 1: When `r = k`, `ℱ` is a singleton `{R}`, which coincides with its principal `r`-star.
    subst heq_rk
    rw [Nat.sub_self, Nat.choose_zero_right] at hcard
    obtain ⟨R, rfl⟩ := card_eq_one.mp hcard
    have hRk : #R = r := hℱ (mem_singleton_self R)
    refine ⟨R, hRk, ?_⟩
    ext F
    simp only [mem_singleton, mem_filter, mem_powersetCard, subset_univ, true_and]
    exact ⟨fun h ↦ ⟨h ▸ hRk, h ▸ Subset.rfl⟩,
      fun ⟨_hFk, hRF⟩ ↦ (eq_of_subset_of_card_le hRF (by omega)).symm⟩
  · -- Step 2: When `r < k`, pass to `ℱᶜˢ` and show `#(∂ (ℱᶜˢ)) = (n - r).choose (n - k - 1)`.
    have hnk_ge : 2 ≤ n - k := by omega
    have hnk_le : n - k ≤ n - r := by omega
    rw [disjointShadow_eq_shadow_iterate_compls hkl.le hℱ] at heq
    have hℱc_sz : (ℱᶜˢ : Set (Finset α)).Sized (n - k) := hℱ.compls
    have hcard_c : #(ℱᶜˢ) = (n - r).choose (n - k) :=
      card_compls_eq_choose (by omega) hrk hcard
    have hshad1_ge : (n - r).choose (n - k - 1) ≤ #(∂ (ℱᶜˢ)) := by
      have hlov := choose_pred_le_card_shadow (by omega : 1 ≤ n - k)
        (by exact_mod_cast hnk_le : ((n - k : ℕ) : ℝ) ≤ ((n - r : ℕ) : ℝ)) hℱc_sz
        (by rw [Ring.choose_natCast, hcard_c])
      rw [Ring.choose_natCast] at hlov
      exact_mod_cast hlov
    have hshad1_eq : #(∂ (ℱᶜˢ)) = (n - r).choose (n - k - 1) := by
      by_contra hne
      have hlt : (n - r).choose (n - k - 1) < #(∂ (ℱᶜˢ)) := lt_of_le_of_ne hshad1_ge (Ne.symm hne)
      obtain ⟨t, ht_lo, ht_eq⟩ := Ring.exists_choose_real_eq (r := n - k - 1) (by omega)
        (show (0 : ℝ) ≤ (#(∂ (ℱᶜˢ)) : ℝ) by positivity)
      have hnr_lt_t : ((n - r : ℕ) : ℝ) < t := by
        by_contra! ht_le
        have hch := (Ring.strictMonoOn_choose_real (r := n - k - 1) (by omega)).monotoneOn
          (Set.mem_Ici.mpr ht_lo)
          (Set.mem_Ici.mpr (by exact_mod_cast (by omega : n - k - 1 - 1 ≤ n - r))) ht_le
        rw [ht_eq, Ring.choose_natCast] at hch
        have hltR : ((n - r).choose (n - k - 1) : ℝ) < (#(∂ (ℱᶜˢ)) : ℝ) := by exact_mod_cast hlt
        linarith
      have hlov2 := choose_sub_le_card_shadow_iterate (r := n - k - 1) (k := n - k - 1 - ℓ)
        (by omega) ((by exact_mod_cast (by omega : n - k - 1 ≤ n - r) :
          ((n - k - 1 : ℕ) : ℝ) ≤ ((n - r : ℕ) : ℝ)).trans hnr_lt_t.le)
        (hℱc_sz.shadow) ht_eq.le
      rw [show n - k - 1 - (n - k - 1 - ℓ) = ℓ by omega,
        ← Function.iterate_succ_apply shadow (n - k - 1 - ℓ) (ℱᶜˢ), Nat.succ_eq_add_one,
        show n - k - 1 - ℓ + 1 = n - k - ℓ by omega] at hlov2
      have hstrict := Ring.strictMonoOn_choose_real hℓ
        (Set.mem_Ici.mpr (by exact_mod_cast (by omega : ℓ - 1 ≤ n - r)))
        (Set.mem_Ici.mpr ((by exact_mod_cast (by omega : ℓ - 1 ≤ n - r) :
          ((ℓ - 1 : ℕ) : ℝ) ≤ ((n - r : ℕ) : ℝ)).trans hnr_lt_t.le)) hnr_lt_t
      dsimp only at hstrict
      rw [Ring.choose_natCast] at hstrict
      have heqR : (#(∂^[n - k - ℓ] (ℱᶜˢ)) : ℝ) = ((n - r).choose ℓ : ℝ) := by exact_mod_cast heq
      linarith
    -- Step 3: Apply Kruskal–Katona equality rigidity to `ℱᶜˢ` and take complements to get `R = Mᶜ`.
    obtain ⟨M, hMcard, hMpow⟩ := exists_eq_powersetCard_of_card_shadow_eq (by omega : 1 ≤ n - k)
      hnk_le hℱc_sz hcard_c hshad1_eq
    refine ⟨Mᶜ, by rw [card_compl, hMcard]; have := M.card_le_univ; omega, ?_⟩
    ext F
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    constructor
    · intro hF
      have hFc : Fᶜ ∈ M.powersetCard (n - k) :=
        hMpow ▸ mem_compls.mpr (by simpa [compl_compl] using hF)
      rw [mem_powersetCard] at hFc
      refine ⟨hℱ hF, fun x hxM ↦ ?_⟩
      by_contra hxF
      exact (mem_compl.mp hxM) (hFc.1 (mem_compl.mpr hxF))
    · rintro ⟨hFk, hMF⟩
      have hFc : Fᶜ ∈ ℱᶜˢ := by
        rw [hMpow, mem_powersetCard]
        refine ⟨fun x hxF ↦ ?_, by rw [card_compl, hFk]⟩
        by_contra hxM
        exact mem_compl.mp hxF (hMF (mem_compl.mpr hxM))
      simpa [compl_compl] using mem_compls.mp hFc

/-- **Füredi–Griggs–Mörs Theorem**: for `1 ≤ ℓ`, `k + ℓ < Fintype.card α`, `r ≤ k`, and any
`k`-sized family `ℱ` of size `(Fintype.card α - r).choose (k - r)`, equality
`#(disjointShadow ℓ ℱ) = (Fintype.card α - r).choose ℓ` holds iff `ℱ` is the full `k`-uniform
principal star around some `r`-element subset `R`. -/
theorem card_disjointShadow_eq_choose_iff {k ℓ r : ℕ} (hℓ : 1 ≤ ℓ)
    (hkl : k + ℓ < Fintype.card α) (hrk : r ≤ k) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k) (hcard : #ℱ = (Fintype.card α - r).choose (k - r)) :
    #(disjointShadow ℓ ℱ) = (Fintype.card α - r).choose ℓ ↔
      ∃ R : Finset α, #R = r ∧ ℱ = (univ.powersetCard k).filter (R ⊆ ·) := by
  refine ⟨exists_subset_eq_powersetCard_filter_of_card_disjointShadow_eq hℓ hkl hrk hℱ hcard, ?_⟩
  rintro ⟨R, rfl, rfl⟩
  exact card_disjointShadow_filter_subset hkl.le hrk

/-- Strict inequality form of the Füredi–Griggs–Mörs theorem when `ℱ` is not a principal
`r`-star. -/
theorem choose_lt_card_disjointShadow_of_not_forall_subset {k ℓ r : ℕ} (hℓ : 1 ≤ ℓ)
    (hkl : k + ℓ < Fintype.card α) (hrk : r ≤ k) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k) (hcard : #ℱ = (Fintype.card α - r).choose (k - r))
    (hnot : ∀ R : Finset α, #R = r → ℱ ≠ (univ.powersetCard k).filter (R ⊆ ·)) :
    (Fintype.card α - r).choose ℓ < #(disjointShadow ℓ ℱ) :=
  lt_of_le_of_ne (choose_le_card_disjointShadow hkl.le hrk hℱ hcard) fun heq ↦
    let ⟨R, hR, hℱeq⟩ :=
      exists_subset_eq_powersetCard_filter_of_card_disjointShadow_eq hℓ hkl hrk hℱ hcard heq.symm
    hnot R hR hℱeq

end FurediGriggsMors

/-! ### 4. Non-vacuity and sharpness examples -/

section Witnesses

/-- Concrete `[Nontrivial]` attainment and strict-inequality examples for
`PaperLib.Finset.disjointShadow` on `Fin 5` (`k = 2`, `ℓ = 2`, `r = 1`): the principal star
`{F ∈ powersetCard 2 univ | {0} ⊆ F}` of size `4 = (5 - 1).choose (2 - 1)` has disjoint shadow size
`6 = (5 - 1).choose 2`, whereas a non-star family of size `4` has strictly larger disjoint shadow
size `8 > 6`. -/
private theorem exists_disjointShadow_witness_fin_five :
    let starF : Finset (Finset (Fin 5)) := (univ.powersetCard 2).filter ({0} ⊆ ·)
    let nonStarF : Finset (Finset (Fin 5)) := {{0, 1}, {0, 2}, {1, 2}, {0, 3}}
    Nontrivial (Fin 5) ∧
      (starF : Set (Finset (Fin 5))).Sized 2 ∧ #starF = Nat.choose 4 1 ∧
      #(disjointShadow 2 starF) = Nat.choose 4 2 ∧
      (nonStarF : Set (Finset (Fin 5))).Sized 2 ∧ #nonStarF = Nat.choose 4 1 ∧
      #(disjointShadow 2 nonStarF) = 8 ∧ Nat.choose 4 2 < #(disjointShadow 2 nonStarF) := by
  dsimp only
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F hF; exact (mem_powersetCard.mp (mem_filter.mp hF).1).2
  · decide
  · decide
  · intro F hF
    simp only [mem_coe, mem_insert, mem_singleton] at hF
    rcases hF with rfl | rfl | rfl | rfl <;> decide
  · decide
  · decide
  · decide

/-- Concrete `[Nontrivial]` boundary example showing necessity of `1 ≤ ℓ` in the
Füredi–Griggs–Mörs equality characterization (`Fin 5`, `k = 2`, `r = 1`, `ℓ = 0`): a non-star
`2`-uniform family of size `4 = (5 - 1).choose 1` still satisfies
`#(disjointShadow 0 ℱ) = 1 = (5 - 1).choose 0`. -/
private theorem exists_disjointShadow_zero_counterexample_fin_five :
    let nonStarF : Finset (Finset (Fin 5)) := {{0, 1}, {0, 2}, {1, 2}, {0, 3}}
    Nontrivial (Fin 5) ∧ (nonStarF : Set (Finset (Fin 5))).Sized 2 ∧
      #nonStarF = Nat.choose 4 1 ∧ #(disjointShadow 0 nonStarF) = Nat.choose 4 0 ∧
      ∀ R : Finset (Fin 5), #R = 1 → nonStarF ≠ (univ.powersetCard 2).filter (R ⊆ ·) := by
  dsimp only
  refine ⟨inferInstance, ?_, by decide, by decide, ?_⟩
  · intro F hF
    simp only [mem_coe, mem_insert, mem_singleton] at hF
    rcases hF with rfl | rfl | rfl | rfl <;> decide
  · intro R hR heq
    have h12 : ({1, 2} : Finset (Fin 5)) ∈ (univ.powersetCard 2).filter (R ⊆ ·) := by
      rw [← heq]; simp
    have h03 : ({0, 3} : Finset (Fin 5)) ∈ (univ.powersetCard 2).filter (R ⊆ ·) := by
      rw [← heq]; simp
    have hdisj : Disjoint ({1, 2} : Finset (Fin 5)) {0, 3} := by decide
    have hRsub : R ⊆ ({1, 2} : Finset (Fin 5)) ∩ {0, 3} :=
      subset_inter (mem_filter.mp h12).2 (mem_filter.mp h03).2
    rw [disjoint_iff_inter_eq_empty.mp hdisj] at hRsub
    have hR0 : #R = 0 := card_eq_zero.mpr (subset_empty.mp hRsub)
    omega

end Witnesses

end PaperLib.Finset
