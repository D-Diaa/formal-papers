/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Matroid.TruncationInf

/-!
# Nearly Finitary and $k$-Nearly Finitary Matroids

This module develops nearly finitary and $k$-nearly finitary matroids
`PaperLib.Matroid.IsNearlyFinitary` and `PaperLib.Matroid.IsKNearlyFinitary` on arbitrary
(possibly infinite) matroids `M : Matroid α`, via base containment between `M` and its
finitarization `M.finitarization`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Matroid.IsNearlyFinitary`: every base `F` of `M.finitarization` containing a base `B`
  of `M` has finite difference `F \ B`.
* `PaperLib.Matroid.IsKNearlyFinitary`: every base `F` of `M.finitarization` containing a base `B`
  of `M` satisfies `(F \ B).encard ≤ k`.

## Main results

* Characterizations and monotonicity: `PaperLib.Matroid.isNearlyFinitary_def`,
  `PaperLib.Matroid.isKNearlyFinitary_def`,
  `PaperLib.Matroid.IsKNearlyFinitary.isNearlyFinitary`,
  `PaperLib.Matroid.IsKNearlyFinitary.mono`,
  `PaperLib.Matroid.isNearlyFinitary_of_finitary`,
  `PaperLib.Matroid.isKNearlyFinitary_zero_iff_finitary`,
  `PaperLib.Matroid.isNearlyFinitary_iff_forall_finitarization_isBase`,
  `PaperLib.Matroid.isKNearlyFinitary_iff_forall_finitarization_isBase`.
* Isomorphism invariance: `PaperLib.Matroid.mapEquiv_isNearlyFinitary_iff`,
  `PaperLib.Matroid.mapEquiv_isKNearlyFinitary_iff`.
* Uniform-dual benchmarks: `PaperLib.Matroid.unifOn_univ_dual_isKNearlyFinitary`,
  `PaperLib.Matroid.unifOn_univ_dual_isNearlyFinitary`,
  `PaperLib.Matroid.unifOn_univ_dual_not_isKNearlyFinitary`.
* Closure under infinite truncation, direct sums, deletion, and coloop contraction:
  `PaperLib.Matroid.IsNearlyFinitary.truncationInf`,
  `PaperLib.Matroid.IsKNearlyFinitary.truncationInf`,
  `PaperLib.Matroid.IsKNearlyFinitary.of_truncationInf`,
  `PaperLib.Matroid.IsNearlyFinitary.sum`,
  `PaperLib.Matroid.IsKNearlyFinitary.sum`,
  `PaperLib.Matroid.IsKNearlyFinitary.of_sum_left`,
  `PaperLib.Matroid.IsKNearlyFinitary.of_sum_right`,
  `PaperLib.Matroid.IsNearlyFinitary.disjointSum`,
  `PaperLib.Matroid.IsKNearlyFinitary.disjointSum`,
  `PaperLib.Matroid.IsKNearlyFinitary.of_disjointSum_left`,
  `PaperLib.Matroid.IsKNearlyFinitary.of_disjointSum_right`,
  `PaperLib.Matroid.IsNearlyFinitary.delete`,
  `PaperLib.Matroid.IsKNearlyFinitary.delete`,
  `PaperLib.Matroid.IsKNearlyFinitary.of_delete_of_finite`,
  `PaperLib.Matroid.isNearlyFinitary_contract_iff_of_subset_coloops`,
  `PaperLib.Matroid.isKNearlyFinitary_contract_iff_of_subset_coloops`.

## References

* Elad Aigner-Horev, Johannes Carmesin, and Jan-Oliver Fröhlich,
  *On the intersection of infinite matroids*, Discrete Mathematics **341** (2018), no. 6,
  1582–1596, DOI: 10.1016/j.disc.2018.02.018.
* Henning Bruhn, Reinhard Diestel, Matthias Kriesell, Rudi Pendavingh, and Paul Wollan,
  *Axioms for infinite matroids*, Advances in Mathematics **239** (2013), 18–46,
  DOI: 10.1016/j.aim.2013.01.011.
* Henning Bruhn and Reinhard Diestel, *Infinite matroids in graphs*, Discrete Mathematics
  **311** (2011), no. 15, 1461–1471, DOI: 10.1016/j.disc.2010.12.015.
* James G. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011,
  DOI: 10.1093/acprof:oso/9780198566946.001.0001.

## Tags

matroid, infinite matroid, finitarization, nearly finitary, truncation, direct sum
-/

public section

open Set Matroid

namespace PaperLib.Matroid

/-! ### 1. Definitions and Base-Containment Characterizations -/

section NearlyFinitary

variable {α β : Type*} {M : Matroid α} {N : Matroid β} {k k₁ k₂ n : ℕ}

/-- A matroid `M : Matroid α` is *nearly finitary* if whenever a base `F` of `M.finitarization`
contains a base `B` of `M`, the difference `F \ B` is finite. -/
@[expose] def IsNearlyFinitary (M : Matroid α) : Prop :=
  ∀ ⦃B F : Set α⦄, M.IsBase B → M.finitarization.IsBase F → B ⊆ F → (F \ B).Finite

/-- Unfolded characterization of `PaperLib.Matroid.IsNearlyFinitary`. -/
lemma isNearlyFinitary_def (M : Matroid α) :
    IsNearlyFinitary M ↔
      ∀ ⦃B F : Set α⦄, M.IsBase B → M.finitarization.IsBase F → B ⊆ F → (F \ B).Finite :=
  Iff.rfl

/-- A matroid `M : Matroid α` is *`k`-nearly finitary* if whenever a base `F` of
`M.finitarization` contains a base `B` of `M`, the difference `F \ B` has `ℕ∞`-cardinality at
most `k`. -/
@[expose] def IsKNearlyFinitary (M : Matroid α) (k : ℕ) : Prop :=
  ∀ ⦃B F : Set α⦄, M.IsBase B → M.finitarization.IsBase F → B ⊆ F → (F \ B).encard ≤ k

/-- Unfolded characterization of `PaperLib.Matroid.IsKNearlyFinitary`. -/
lemma isKNearlyFinitary_def (M : Matroid α) (k : ℕ) :
    IsKNearlyFinitary M k ↔
      ∀ ⦃B F : Set α⦄, M.IsBase B → M.finitarization.IsBase F → B ⊆ F → (F \ B).encard ≤ k :=
  Iff.rfl

/-- Every `k`-nearly finitary matroid is nearly finitary. -/
theorem IsKNearlyFinitary.isNearlyFinitary (h : IsKNearlyFinitary M k) : IsNearlyFinitary M :=
  fun _ _ hB hF hBF ↦ finite_of_encard_le_coe (h hB hF hBF)

/-- If `M` is `k₁`-nearly finitary and `k₁ ≤ k₂`, then `M` is `k₂`-nearly finitary. -/
theorem IsKNearlyFinitary.mono (hk : k₁ ≤ k₂) (h : IsKNearlyFinitary M k₁) :
    IsKNearlyFinitary M k₂ :=
  fun _ _ hB hF hBF ↦ (h hB hF hBF).trans (Nat.cast_le.mpr hk)

/-- Every finitary matroid is `0`-nearly finitary, and conversely every `0`-nearly finitary matroid
is finitary. -/
theorem isKNearlyFinitary_zero_iff_finitary (M : Matroid α) :
    IsKNearlyFinitary M 0 ↔ M.Finitary := by
  constructor
  · intro h0
    refine ⟨fun I hI ↦ ?_⟩
    have hIfin : M.finitarization.Indep I := hI
    obtain ⟨F, hF, hIF⟩ := hIfin.exists_isBase_superset
    obtain ⟨B, hB, hBF⟩ := finitarization_isBase_exists_isBase_subset hF
    have hzero : F ⊆ B := by simpa [sdiff_eq_empty] using h0 hB hF hBF
    exact hB.indep.subset (hIF.trans hzero)
  · intro hfin B F hB hF hBF
    have hF' : M.IsBase F := by rwa [← finitarization_eq_self M]
    simp [hB.eq_of_subset_indep hF'.indep hBF]

/-- Every finitary matroid is nearly finitary. -/
theorem isNearlyFinitary_of_finitary (M : Matroid α) [M.Finitary] : IsNearlyFinitary M :=
  ((isKNearlyFinitary_zero_iff_finitary M).mpr ‹M.Finitary›).isNearlyFinitary

/-- A matroid `M` is nearly finitary if and only if every base `F` of `M.finitarization` contains
at least one base `B` of `M` with `F \ B` finite. -/
theorem isNearlyFinitary_iff_forall_finitarization_isBase (M : Matroid α) :
    IsNearlyFinitary M ↔
      ∀ F, M.finitarization.IsBase F → ∃ B, M.IsBase B ∧ B ⊆ F ∧ (F \ B).Finite := by
  refine ⟨fun h F hF ↦ ?_, fun h B F hB hF hBF ↦ ?_⟩
  · obtain ⟨B, hB, hBF⟩ := finitarization_isBase_exists_isBase_subset hF
    exact ⟨B, hB, hBF, h hB hF hBF⟩
  · obtain ⟨B₀, hB₀, hB₀F, hfin⟩ := h F hF
    have heq := hB.encard_sdiff_eq_of_superset hB₀ hBF hB₀F
    exact encard_lt_top_iff.mp (heq ▸ hfin.encard_lt_top)

/-- A matroid `M` is `k`-nearly finitary if and only if every base `F` of `M.finitarization`
contains at least one base `B` of `M` with `(F \ B).encard ≤ k`. -/
theorem isKNearlyFinitary_iff_forall_finitarization_isBase (M : Matroid α) (k : ℕ) :
    IsKNearlyFinitary M k ↔
      ∀ F, M.finitarization.IsBase F → ∃ B, M.IsBase B ∧ B ⊆ F ∧ (F \ B).encard ≤ k := by
  refine ⟨fun h F hF ↦ ?_, fun h B F hB hF hBF ↦ ?_⟩
  · obtain ⟨B, hB, hBF⟩ := finitarization_isBase_exists_isBase_subset hF
    exact ⟨B, hB, hBF, h hB hF hBF⟩
  · obtain ⟨B₀, hB₀, hB₀F, hle⟩ := h F hF
    rwa [hB.encard_sdiff_eq_of_superset hB₀ hBF hB₀F]

/-! ### 2. Isomorphism Invariance and Uniform-Dual Benchmarks -/

/-- Near finitariness is invariant under `Matroid.mapEquiv`. -/
theorem mapEquiv_isNearlyFinitary_iff (M : Matroid α) (e : α ≃ β) :
    IsNearlyFinitary (M.mapEquiv e) ↔ IsNearlyFinitary M := by
  constructor
  · intro h B F hB hF hBF
    have hB' : (M.mapEquiv e).IsBase (e '' B) := mapEquiv_isBase_iff.mpr (by simpa)
    have hF' : (M.mapEquiv e).finitarization.IsBase (e '' F) := by
      rw [finitarization_mapEquiv, mapEquiv_isBase_iff]
      simpa using hF
    have hfin := h hB' hF' (image_mono hBF)
    rw [← image_sdiff e.injective] at hfin
    exact hfin.of_finite_image e.injective.injOn
  · intro h B F hB hF hBF
    rw [mapEquiv_isBase_iff] at hB
    rw [finitarization_mapEquiv, mapEquiv_isBase_iff] at hF
    have hfin := h hB hF (image_mono hBF)
    rw [← image_sdiff e.symm.injective] at hfin
    exact hfin.of_finite_image e.symm.injective.injOn

/-- `k`-near finitariness is invariant under `Matroid.mapEquiv`. -/
theorem mapEquiv_isKNearlyFinitary_iff (M : Matroid α) (e : α ≃ β) (k : ℕ) :
    IsKNearlyFinitary (M.mapEquiv e) k ↔ IsKNearlyFinitary M k := by
  constructor
  · intro h B F hB hF hBF
    have hB' : (M.mapEquiv e).IsBase (e '' B) := mapEquiv_isBase_iff.mpr (by simpa)
    have hF' : (M.mapEquiv e).finitarization.IsBase (e '' F) := by
      rw [finitarization_mapEquiv, mapEquiv_isBase_iff]
      simpa using hF
    have hle := h hB' hF' (image_mono hBF)
    rwa [← image_sdiff e.injective, e.injective.encard_image] at hle
  · intro h B F hB hF hBF
    rw [mapEquiv_isBase_iff] at hB
    rw [finitarization_mapEquiv, mapEquiv_isBase_iff] at hF
    have hle := h hB hF (image_mono hBF)
    rwa [← image_sdiff e.symm.injective, e.symm.injective.encard_image] at hle

private lemma natCast_le_univ_encard (α : Type*) [Infinite α] (k : ℕ) :
    (k : ℕ∞) ≤ (univ : Set α).encard := by
  rw [infinite_univ.encard_eq]
  exact le_top

/-- On an infinite ground type `α`, the dual `(unifOn univ k)✶` is `k`-nearly finitary. -/
theorem unifOn_univ_dual_isKNearlyFinitary (α : Type*) [Infinite α] (k : ℕ) :
    IsKNearlyFinitary ((unifOn (univ : Set α) k)✶) k := by
  intro B F hB hF hBF
  rw [unifOn_univ_dual_finitarization, freeOn_isBase_iff] at hF
  subst hF
  rw [dual_isBase_iff, unifOn_ground] at hB
  rw [unifOn_isBase_iff_of_le (natCast_le_univ_encard α k)] at hB
  exact hB.2.le

/-- On an infinite ground type `α`, the dual `(unifOn univ k)✶` is nearly finitary. -/
theorem unifOn_univ_dual_isNearlyFinitary (α : Type*) [Infinite α] (k : ℕ) :
    IsNearlyFinitary ((unifOn (univ : Set α) k)✶) :=
  (unifOn_univ_dual_isKNearlyFinitary α k).isNearlyFinitary

/-- On an infinite ground type `α`, `(unifOn univ k)✶` is not `n`-nearly finitary for any `n < k`.
-/
theorem unifOn_univ_dual_not_isKNearlyFinitary (α : Type*) [Infinite α] {k n : ℕ} (hnk : n < k) :
    ¬ IsKNearlyFinitary ((unifOn (univ : Set α) k)✶) n := by
  intro h
  have hk_univ := natCast_le_univ_encard α k
  obtain ⟨C, -, hCcard⟩ := exists_subset_encard_eq hk_univ
  have hB : ((unifOn (univ : Set α) k)✶).IsBase (univ \ C) := by
    rw [dual_isBase_iff, unifOn_ground, sdiff_sdiff_eq_self (subset_univ C),
      unifOn_isBase_iff_of_le hk_univ]
    exact ⟨subset_univ C, hCcard⟩
  have hF : ((unifOn (univ : Set α) k)✶).finitarization.IsBase (univ : Set α) := by
    rw [unifOn_univ_dual_finitarization, freeOn_isBase_iff]
  have hle := h hB hF (subset_univ _)
  rw [sdiff_sdiff_eq_self (subset_univ C), hCcard] at hle
  exact absurd (Nat.cast_le.mp hle) (by omega)

/-! ### 3. Truncation, Direct Sums, Deletion, and Coloop Contraction -/

private lemma sdiff_subset_sdiff_union_sdiff {A B C : Set α} :
    A \ C ⊆ (A \ B) ∪ (B \ C) := fun x ⟨hxA, hxC⟩ ↦ by
  by_cases hxB : x ∈ B
  · exact Or.inr ⟨hxB, hxC⟩
  · exact Or.inl ⟨hxA, hxB⟩

/-- If `M` is nearly finitary, then its `k`-truncation `M.truncationInf k` is also nearly finitary.
-/
theorem IsNearlyFinitary.truncationInf (hM : IsNearlyFinitary M) (k : ℕ) :
    IsNearlyFinitary (M.truncationInf k) := by
  by_cases hrf : M.RankFinite
  · rwa [truncationInf_eq_self M k]
  · have hri : M.RankInfinite := (not_rankFinite_iff M).mp hrf
    intro B F hB hF hBF
    rw [truncationInf_finitarization] at hF
    obtain ⟨B₀, hB₀, hB₀F⟩ := finitarization_isBase_exists_isBase_subset hF
    have hBM : M.Indep B := hB.indep.of_truncationInf
    obtain ⟨B₁, hB₁, hBB₁, hB₁sub⟩ := hBM.exists_isBase_subset_union_isBase hB₀
    have hB₁F : B₁ ⊆ F := hB₁sub.trans (union_subset hBF hB₀F)
    have hfin₁ : (F \ B₁).Finite := hM hB₁ hF hB₁F
    have hcard₂ : (B₁ \ B).encard = k := hB₁.encard_sdiff_eq_of_truncationInf_isBase hB hBB₁
    have hfin₂ : (B₁ \ B).Finite := finite_of_encard_eq_coe hcard₂
    exact (hfin₁.union hfin₂).subset sdiff_subset_sdiff_union_sdiff

/-- If `M` is `n`-nearly finitary, then `M.truncationInf k` is `(n + k)`-nearly finitary. -/
theorem IsKNearlyFinitary.truncationInf (hM : IsKNearlyFinitary M n) (k : ℕ) :
    IsKNearlyFinitary (M.truncationInf k) (n + k) := by
  by_cases hrf : M.RankFinite
  · rw [truncationInf_eq_self M k]
    exact hM.mono (Nat.le_add_right n k)
  · have hri : M.RankInfinite := (not_rankFinite_iff M).mp hrf
    intro B F hB hF hBF
    rw [truncationInf_finitarization] at hF
    obtain ⟨B₀, hB₀, hB₀F⟩ := finitarization_isBase_exists_isBase_subset hF
    obtain ⟨B₁, hB₁, hBB₁, hB₁sub⟩ :=
      hB.indep.of_truncationInf.exists_isBase_subset_union_isBase hB₀
    have hB₁F : B₁ ⊆ F := hB₁sub.trans (union_subset hBF hB₀F)
    have hle := (encard_mono (sdiff_subset_sdiff_union_sdiff (B := B₁))).trans
      (encard_union_le (F \ B₁) (B₁ \ B))
    rw [hB₁.encard_sdiff_eq_of_truncationInf_isBase hB hBB₁] at hle
    exact hle.trans (by
      rw [Nat.cast_add]
      exact add_le_add (hM hB₁ hF hB₁F) le_rfl)

/-- If `M.truncationInf k` is `n`-nearly finitary, then `M` itself is `n`-nearly finitary. -/
theorem IsKNearlyFinitary.of_truncationInf (h : IsKNearlyFinitary (M.truncationInf k) n) :
    IsKNearlyFinitary M n := by
  by_cases hrf : M.RankFinite
  · rwa [truncationInf_eq_self M k] at h
  · have hri : M.RankInfinite := (not_rankFinite_iff M).mp hrf
    intro B₁ F hB₁ hF hB₁F
    have hB₁inf : B₁.Infinite := hB₁.infinite
    have hk_le : (k : ℕ∞) ≤ B₁.encard := by rw [hB₁inf.encard_eq]; exact le_top
    obtain ⟨K, hKB₁, hKcard⟩ := exists_subset_encard_eq hk_le
    have hKfin : K.Finite := finite_of_encard_eq_coe hKcard
    have hBinf : (B₁ \ K).Infinite := hB₁inf.sdiff hKfin
    have hB_sdiff : B₁ \ (B₁ \ K) = K := by
      ext x
      simp only [mem_sdiff, not_and, not_not]
      exact ⟨fun ⟨hxB, h'⟩ ↦ h' hxB, fun hxK ↦ ⟨hKB₁ hxK, fun _ ↦ hxK⟩⟩
    have hB : (M.truncationInf k).IsBase (B₁ \ K) :=
      truncationInf_isBase_iff.mpr
        ⟨hB₁.indep.subset sdiff_subset, hBinf, B₁, hB₁, sdiff_subset, by rw [hB_sdiff, hKcard]⟩
    have hF' : (M.truncationInf k).finitarization.IsBase F := by
      rwa [truncationInf_finitarization]
    have hle := h hB hF' (sdiff_subset.trans hB₁F)
    exact (encard_mono (sdiff_subset_sdiff_right sdiff_subset)).trans hle

private lemma sum_sdiff_eq {B F : Set (α ⊕ β)} :
    F \ B =
      (Sum.inl '' (Sum.inl ⁻¹' F \ Sum.inl ⁻¹' B)) ∪
        (Sum.inr '' (Sum.inr ⁻¹' F \ Sum.inr ⁻¹' B)) := by
  ext x
  rcases x with a | b <;> simp

private lemma sum_base_pair_build {M : Matroid α} {N : Matroid β} {B_M F_M : Set α}
    {B_N F_N : Set β} (hBM : M.IsBase B_M) (hFM : M.finitarization.IsBase F_M)
    (hBN : N.IsBase B_N) (hFN : N.finitarization.IsBase F_N) :
    (M.sum N).IsBase (Sum.inl '' B_M ∪ Sum.inr '' B_N) ∧
      (M.sum N).finitarization.IsBase (Sum.inl '' F_M ∪ Sum.inr '' F_N) := by
  refine ⟨?_, ?_⟩
  · rw [sum_isBase_iff]
    exact ⟨by simpa [Sum.inl_injective.preimage_image] using hBM,
      by simpa [Sum.inr_injective.preimage_image] using hBN⟩
  · rw [finitarization_sum, sum_isBase_iff]
    exact ⟨by simpa [Sum.inl_injective.preimage_image] using hFM,
      by simpa [Sum.inr_injective.preimage_image] using hFN⟩

/-- If `M` and `N` are both nearly finitary, then their binary sum `M.sum N` is nearly finitary.
-/
theorem IsNearlyFinitary.sum {N : Matroid β} (hM : IsNearlyFinitary M)
    (hN : IsNearlyFinitary N) : IsNearlyFinitary (M.sum N) := by
  intro B F hB hF hBF
  rw [finitarization_sum, sum_isBase_iff] at hF
  rw [sum_isBase_iff] at hB
  have hfin₁ : (Sum.inl ⁻¹' F \ Sum.inl ⁻¹' B).Finite :=
    hM hB.1 hF.1 (preimage_mono hBF)
  have hfin₂ : (Sum.inr ⁻¹' F \ Sum.inr ⁻¹' B).Finite :=
    hN hB.2 hF.2 (preimage_mono hBF)
  rw [sum_sdiff_eq]
  exact (hfin₁.image Sum.inl).union (hfin₂.image Sum.inr)

/-- If `M` is `k₁`-nearly finitary and `N` is `k₂`-nearly finitary, then `M.sum N` is
`(k₁ + k₂)`-nearly finitary. -/
theorem IsKNearlyFinitary.sum {N : Matroid β} (hM : IsKNearlyFinitary M k₁)
    (hN : IsKNearlyFinitary N k₂) : IsKNearlyFinitary (M.sum N) (k₁ + k₂) := by
  intro B F hB hF hBF
  rw [finitarization_sum, sum_isBase_iff] at hF
  rw [sum_isBase_iff] at hB
  rw [sum_sdiff_eq]
  refine (encard_union_le _ _).trans ?_
  rw [Sum.inl_injective.encard_image, Sum.inr_injective.encard_image, Nat.cast_add]
  exact add_le_add (hM hB.1 hF.1 (preimage_mono hBF)) (hN hB.2 hF.2 (preimage_mono hBF))

/-- If `M.sum N` is `k`-nearly finitary, then `M` is `k`-nearly finitary. -/
theorem IsKNearlyFinitary.of_sum_left {N : Matroid β}
    (h : IsKNearlyFinitary (M.sum N) k) : IsKNearlyFinitary M k := by
  intro B_M F_M hBM hFM hsub
  obtain ⟨B_N, hBN⟩ := N.exists_isBase
  obtain ⟨F_N, hFN, hBFN⟩ := isBase_exists_finitarization_isBase_superset hBN
  obtain ⟨hB, hF⟩ := sum_base_pair_build hBM hFM hBN hFN
  have hBF : Sum.inl '' B_M ∪ Sum.inr '' B_N ⊆ Sum.inl '' F_M ∪ Sum.inr '' F_N :=
    union_subset_union (image_mono hsub) (image_mono hBFN)
  have himg_sub :
      Sum.inl '' (F_M \ B_M) ⊆
        (Sum.inl '' F_M ∪ Sum.inr '' F_N) \ (Sum.inl '' B_M ∪ Sum.inr '' B_N) := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨Or.inl ⟨a, ha.1, rfl⟩, ?_⟩
    rintro (⟨a', ha', heq⟩ | ⟨b, _, heq⟩)
    · exact ha.2 (Sum.inl.inj heq ▸ ha')
    · cases heq
  have hle := (encard_mono himg_sub).trans (h hB hF hBF)
  rwa [Sum.inl_injective.encard_image] at hle

/-- If `M.sum N` is `k`-nearly finitary, then `N` is `k`-nearly finitary. -/
theorem IsKNearlyFinitary.of_sum_right {N : Matroid β}
    (h : IsKNearlyFinitary (M.sum N) k) : IsKNearlyFinitary N k := by
  intro B_N F_N hBN hFN hsub
  obtain ⟨B_M, hBM⟩ := M.exists_isBase
  obtain ⟨F_M, hFM, hBFM⟩ := isBase_exists_finitarization_isBase_superset hBM
  obtain ⟨hB, hF⟩ := sum_base_pair_build hBM hFM hBN hFN
  have hBF : Sum.inl '' B_M ∪ Sum.inr '' B_N ⊆ Sum.inl '' F_M ∪ Sum.inr '' F_N :=
    union_subset_union (image_mono hBFM) (image_mono hsub)
  have himg_sub :
      Sum.inr '' (F_N \ B_N) ⊆
        (Sum.inl '' F_M ∪ Sum.inr '' F_N) \ (Sum.inl '' B_M ∪ Sum.inr '' B_N) := by
    rintro _ ⟨b, hb, rfl⟩
    refine ⟨Or.inr ⟨b, hb.1, rfl⟩, ?_⟩
    rintro (⟨a, _, heq⟩ | ⟨b', hb', heq⟩)
    · cases heq
    · exact hb.2 (Sum.inr.inj heq ▸ hb')
  have hle := (encard_mono himg_sub).trans (h hB hF hBF)
  rwa [Sum.inr_injective.encard_image] at hle

private lemma disjointSum_sdiff_subset {M N : Matroid α} {B F : Set α}
    (hF : F ⊆ M.E ∪ N.E) :
    F \ B ⊆ ((F ∩ M.E) \ (B ∩ M.E)) ∪ ((F ∩ N.E) \ (B ∩ N.E)) := fun x ⟨hxF, hxB⟩ ↦ by
  rcases hF hxF with hxM | hxN
  · exact Or.inl ⟨⟨hxF, hxM⟩, fun hmem ↦ hxB hmem.1⟩
  · exact Or.inr ⟨⟨hxF, hxN⟩, fun hmem ↦ hxB hmem.1⟩

/-- If `M` and `N` are both nearly finitary on disjoint ground sets, then `M.disjointSum N h` is
nearly finitary. -/
theorem IsNearlyFinitary.disjointSum {N : Matroid α} (hdj : Disjoint M.E N.E)
    (hM : IsNearlyFinitary M) (hN : IsNearlyFinitary N) :
    IsNearlyFinitary (M.disjointSum N hdj) := by
  intro B F hB hF hBF
  rw [finitarization_disjointSum, disjointSum_isBase_iff,
    finitarization_ground, finitarization_ground] at hF
  rw [disjointSum_isBase_iff] at hB
  have hfin₁ : ((F ∩ M.E) \ (B ∩ M.E)).Finite :=
    hM hB.1 hF.1 (inter_subset_inter_left M.E hBF)
  have hfin₂ : ((F ∩ N.E) \ (B ∩ N.E)).Finite :=
    hN hB.2.1 hF.2.1 (inter_subset_inter_left N.E hBF)
  exact (hfin₁.union hfin₂).subset (disjointSum_sdiff_subset hF.2.2)

/-- If `M` is `k₁`-nearly finitary and `N` is `k₂`-nearly finitary on disjoint ground sets, then
`M.disjointSum N h` is `(k₁ + k₂)`-nearly finitary. -/
theorem IsKNearlyFinitary.disjointSum {N : Matroid α} (hdj : Disjoint M.E N.E)
    (hM : IsKNearlyFinitary M k₁) (hN : IsKNearlyFinitary N k₂) :
    IsKNearlyFinitary (M.disjointSum N hdj) (k₁ + k₂) := by
  intro B F hB hF hBF
  rw [finitarization_disjointSum, disjointSum_isBase_iff,
    finitarization_ground, finitarization_ground] at hF
  rw [disjointSum_isBase_iff] at hB
  refine ((encard_mono (disjointSum_sdiff_subset hF.2.2)).trans (encard_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  exact add_le_add (hM hB.1 hF.1 (inter_subset_inter_left M.E hBF))
    (hN hB.2.1 hF.2.1 (inter_subset_inter_left N.E hBF))

/-- If `M.disjointSum N hdj` is `k`-nearly finitary, then `M` is `k`-nearly finitary. -/
theorem IsKNearlyFinitary.of_disjointSum_left {N : Matroid α} {hdj : Disjoint M.E N.E}
    (h : IsKNearlyFinitary (M.disjointSum N hdj) k) : IsKNearlyFinitary M k := by
  intro B_M F_M hBM hFM hsub
  obtain ⟨B_N, hBN⟩ := N.exists_isBase
  obtain ⟨F_N, hFN, hBFN⟩ := isBase_exists_finitarization_isBase_superset hBN
  have hBM_E : B_M ⊆ M.E := hBM.subset_ground
  have hFM_E : F_M ⊆ M.E := hFM.subset_ground
  have hBN_E : B_N ⊆ N.E := hBN.subset_ground
  have hFN_E : F_N ⊆ N.E := hFN.subset_ground
  have hB : (M.disjointSum N hdj).IsBase (B_M ∪ B_N) := by
    rw [disjointSum_isBase_iff]
    refine ⟨?_, ?_, union_subset_union hBM_E hBN_E⟩
    · rwa [union_inter_distrib_right, (hdj.mono_right hBN_E).symm.inter_eq, union_empty,
        inter_eq_self_of_subset_left hBM_E]
    · rwa [union_inter_distrib_right, (hdj.mono_left hBM_E).inter_eq, empty_union,
        inter_eq_self_of_subset_left hBN_E]
  have hF : (M.disjointSum N hdj).finitarization.IsBase (F_M ∪ F_N) := by
    rw [finitarization_disjointSum, disjointSum_isBase_iff,
      finitarization_ground, finitarization_ground]
    refine ⟨?_, ?_, union_subset_union hFM_E hFN_E⟩
    · rwa [union_inter_distrib_right, (hdj.mono_right hFN_E).symm.inter_eq, union_empty,
        inter_eq_self_of_subset_left hFM_E]
    · rwa [union_inter_distrib_right, (hdj.mono_left hFM_E).inter_eq, empty_union,
        inter_eq_self_of_subset_left hFN_E]
  have hdiff : F_M \ B_M ⊆ (F_M ∪ F_N) \ (B_M ∪ B_N) := fun x ⟨hxFM, hxBM⟩ ↦
    ⟨Or.inl hxFM, fun hmem ↦
      hmem.elim hxBM (fun hxBN ↦ hdj.ne_of_mem (hFM_E hxFM) (hBN_E hxBN) rfl)⟩
  exact (encard_mono hdiff).trans (h hB hF (union_subset_union hsub hBFN))

/-- If `M.disjointSum N hdj` is `k`-nearly finitary, then `N` is `k`-nearly finitary. -/
theorem IsKNearlyFinitary.of_disjointSum_right {N : Matroid α} {hdj : Disjoint M.E N.E}
    (h : IsKNearlyFinitary (M.disjointSum N hdj) k) : IsKNearlyFinitary N k := by
  have h' : IsKNearlyFinitary (N.disjointSum M hdj.symm) k := by
    rwa [disjointSum_comm] at h
  exact h'.of_disjointSum_left

private lemma delete_isBase_diff_subset {S B F : Set α}
    (hB : (M ＼ S).IsBase B) (hF : (M ＼ S).finitarization.IsBase F) (hBF : B ⊆ F) :
    ∃ B_M F_M, M.IsBase B_M ∧ M.finitarization.IsBase F_M ∧ B_M ⊆ F_M ∧ F \ B ⊆ F_M \ B_M := by
  rw [finitarization_delete, delete_isBase_iff, finitarization_ground] at hF
  rw [delete_isBase_iff] at hB
  obtain ⟨F_M, hFM, hFFM⟩ := hF.indep.exists_isBase_superset
  obtain ⟨B₀, hB₀, hB₀FM⟩ := finitarization_isBase_exists_isBase_subset hFM
  obtain ⟨B_M, hBM, hBBM, hBM_sub⟩ := hB.indep.exists_isBase_subset_union_isBase hB₀
  refine ⟨B_M, F_M, hBM, hFM, hBM_sub.trans (union_subset (hBF.trans hFFM) hB₀FM),
    fun x ⟨hxF, hxB⟩ ↦ ⟨hFFM hxF, fun hxBM ↦ hxB
      (hB.mem_of_insert_indep (hF.subset hxF) (hBM.indep.subset (insert_subset hxBM hBBM)))⟩⟩

/-- Deleting any set `S` preserves `IsKNearlyFinitary k`. -/
theorem IsKNearlyFinitary.delete (hM : IsKNearlyFinitary M k) (S : Set α) :
    IsKNearlyFinitary (M ＼ S) k := by
  intro B F hB hF hBF
  obtain ⟨B_M, F_M, hBM, hFM, hBFM, hdiff⟩ := delete_isBase_diff_subset hB hF hBF
  exact (encard_mono hdiff).trans (hM hBM hFM hBFM)

/-- Deleting any set `S` preserves `IsNearlyFinitary`. -/
theorem IsNearlyFinitary.delete (hM : IsNearlyFinitary M) (S : Set α) :
    IsNearlyFinitary (M ＼ S) := by
  intro B F hB hF hBF
  obtain ⟨B_M, F_M, hBM, hFM, hBFM, hdiff⟩ := delete_isBase_diff_subset hB hF hBF
  exact (hM hBM hFM hBFM).subset hdiff

/-- If `S` is finite and `M ＼ S` is `k`-nearly finitary, then `M` is `(k + S.ncard)`-nearly
finitary. -/
theorem IsKNearlyFinitary.of_delete_of_finite {S : Set α} (hS : S.Finite)
    (h : IsKNearlyFinitary (M ＼ S) k) : IsKNearlyFinitary M (k + S.ncard) := by
  intro B_M F_M hBM hFM hBF
  -- Step: extend `F_M \ S` and `B_M \ S` to compatible bases `B₁ ⊆ F₁` of `M ＼ S` and `B₂` of `M`.
  have hFD_ind : (M ＼ S).finitarization.Indep (F_M \ S) := by
    rw [finitarization_delete, delete_indep_iff]
    exact ⟨hFM.indep.subset sdiff_subset, disjoint_sdiff_left⟩
  obtain ⟨F₁, hF₁, hFF₁⟩ := hFD_ind.exists_isBase_superset
  obtain ⟨B₀, hB₀, hB₀F₁⟩ := finitarization_isBase_exists_isBase_subset hF₁
  have hBD_ind : (M ＼ S).Indep (B_M \ S) :=
    delete_indep_iff.mpr ⟨hBM.indep.subset sdiff_subset, disjoint_sdiff_left⟩
  obtain ⟨B₁, hB₁, hBB₁, hB₁sub⟩ := hBD_ind.exists_isBase_subset_union_isBase hB₀
  have hB₁F₁ : B₁ ⊆ F₁ :=
    hB₁sub.trans (union_subset ((sdiff_subset_sdiff_left hBF).trans hFF₁) hB₀F₁)
  obtain ⟨B₂, hB₂, hB₁B₂⟩ := hB₁.indep.of_delete.exists_isBase_superset
  -- Step: split `F_M \ B_M` into `(F₁ \ B₁)`, `(B₁ \ (B_M \ S))`, and `(S \ (B_M ∩ S))`.
  have hsub : F_M \ B_M ⊆ (F₁ \ B₁) ∪ (B₁ \ (B_M \ S)) ∪ (S \ (B_M ∩ S)) := by
    intro x ⟨hxFM, hxBM⟩
    by_cases hxS : x ∈ S
    · exact Or.inr ⟨hxS, fun hmem ↦ hxBM hmem.1⟩
    · have hxF₁ : x ∈ F₁ := hFF₁ ⟨hxFM, hxS⟩
      by_cases hxB₁ : x ∈ B₁
      · exact Or.inl (Or.inr ⟨hxB₁, fun hmem ↦ hxBM hmem.1⟩)
      · exact Or.inl (Or.inl ⟨hxF₁, hxB₁⟩)
  have hle₁ := (encard_mono hsub).trans ((encard_union_le _ _).trans
    (add_le_add (encard_union_le _ _) le_rfl))
  -- Step: bound `B₁ \ (B_M \ S)` by `B_M ∩ S` via shared base-difference equicardinality.
  have hB₂_card : (B₁ \ (B_M \ S)).encard ≤ (B_M ∩ S).encard := by
    have h1 : (B₁ \ (B_M \ S)).encard ≤ (B₂ \ (B_M \ S)).encard :=
      encard_mono (sdiff_subset_sdiff_left hB₁B₂)
    rw [hB₂.encard_sdiff_eq_of_subset hBM (hBB₁.trans hB₁B₂) sdiff_subset] at h1
    have hBM_eq : B_M \ (B_M \ S) = B_M ∩ S := by
      ext x
      simp only [mem_sdiff, mem_inter_iff, not_and, not_not]
      exact ⟨fun ⟨hxBM, h'⟩ ↦ ⟨hxBM, h' hxBM⟩, fun ⟨hxBM, hxS⟩ ↦ ⟨hxBM, fun _ ↦ hxS⟩⟩
    rwa [hBM_eq] at h1
  have hS_sum : (B_M ∩ S).encard + (S \ (B_M ∩ S)).encard = S.ncard := by
    rw [add_comm, encard_sdiff_add_encard_of_subset inter_subset_right, hS.cast_ncard_eq]
  have hle₂ : (F_M \ B_M).encard ≤ (F₁ \ B₁).encard + ((B_M ∩ S).encard + (S \ (B_M ∩ S)).encard) :=
    hle₁.trans (by rw [← add_assoc]; exact add_le_add (add_le_add le_rfl hB₂_card) le_rfl)
  rw [hS_sum] at hle₂
  exact hle₂.trans (by rw [Nat.cast_add]; exact add_le_add (h hB₁ hF₁ hB₁F₁) le_rfl)

private lemma sdiff_sdiff_eq_sdiff_of_subset {B F T : Set α} (hT : T ⊆ B) :
    (F \ T) \ (B \ T) = F \ B := by
  ext x
  simp only [mem_sdiff, not_and, not_not]
  exact ⟨fun ⟨⟨hxF, hxT⟩, h'⟩ ↦ ⟨hxF, fun hxB ↦ hxT (h' hxB)⟩,
    fun ⟨hxF, hxB⟩ ↦ ⟨⟨hxF, fun hxT ↦ hxB (hT hxT)⟩, fun hxB' ↦ absurd hxB' hxB⟩⟩

private lemma union_sdiff_union_eq_of_disjoint {B F T : Set α} (hdj : Disjoint F T) :
    (F ∪ T) \ (B ∪ T) = F \ B := by
  ext x
  simp only [mem_sdiff, mem_union, not_or]
  exact ⟨fun ⟨hx, hxB, hxT⟩ ↦ ⟨hx.resolve_right hxT, hxB⟩,
    fun ⟨hxF, hxB⟩ ↦ ⟨Or.inl hxF, hxB, fun hxT ↦ hdj.ne_of_mem hxF hxT rfl⟩⟩

private lemma contract_coloops_base_diff_down {M : Matroid α} {T B F : Set α}
    (hT : T ⊆ M.coloops) (hB : M.IsBase B) (hF : M.finitarization.IsBase F) (hBF : B ⊆ F) :
    (M ／ T).IsBase (B \ T) ∧ (M ／ T).finitarization.IsBase (F \ T) ∧
      B \ T ⊆ F \ T ∧ (F \ T) \ (B \ T) = F \ B := by
  obtain ⟨B₀, hB₀⟩ := M.exists_isBase
  have hTind : M.Indep T := hB₀.indep.subset (hT.trans hB₀.coloops_subset)
  have hTfin_col : T ⊆ M.finitarization.coloops :=
    hT.trans (coloops_subset_finitarization_coloops M)
  obtain ⟨F₀, hF₀⟩ := M.finitarization.exists_isBase
  have hTfin_ind : M.finitarization.Indep T :=
    hF₀.indep.subset (hTfin_col.trans hF₀.coloops_subset)
  have hTB : T ⊆ B := hT.trans hB.coloops_subset
  have hTF : T ⊆ F := hTfin_col.trans hF.coloops_subset
  refine ⟨hTind.contract_isBase_iff.mpr
      ⟨by rwa [sdiff_union_of_subset hTB], disjoint_sdiff_left⟩, ?_,
    sdiff_subset_sdiff_left hBF, sdiff_sdiff_eq_sdiff_of_subset hTB⟩
  rw [finitarization_contract_of_subset_coloops hT]
  exact hTfin_ind.contract_isBase_iff.mpr ⟨by rwa [sdiff_union_of_subset hTF], disjoint_sdiff_left⟩

private lemma contract_coloops_base_diff_up {M : Matroid α} {T B' F' : Set α}
    (hT : T ⊆ M.coloops) (hB' : (M ／ T).IsBase B') (hF' : (M ／ T).finitarization.IsBase F')
    (hBF' : B' ⊆ F') :
    M.IsBase (B' ∪ T) ∧ M.finitarization.IsBase (F' ∪ T) ∧
      B' ∪ T ⊆ F' ∪ T ∧ (F' ∪ T) \ (B' ∪ T) = F' \ B' := by
  obtain ⟨B₀, hB₀⟩ := M.exists_isBase
  have hTind : M.Indep T := hB₀.indep.subset (hT.trans hB₀.coloops_subset)
  obtain ⟨F₀, hF₀⟩ := M.finitarization.exists_isBase
  have hTfin_ind : M.finitarization.Indep T :=
    hF₀.indep.subset ((hT.trans (coloops_subset_finitarization_coloops M)).trans hF₀.coloops_subset)
  rw [hTind.contract_isBase_iff] at hB'
  rw [finitarization_contract_of_subset_coloops hT, hTfin_ind.contract_isBase_iff] at hF'
  exact ⟨hB'.1, hF'.1, union_subset_union_left T hBF', union_sdiff_union_eq_of_disjoint hF'.2⟩

/-- Contracting any subset `T ⊆ M.coloops` preserves and reflects `IsNearlyFinitary`. -/
theorem isNearlyFinitary_contract_iff_of_subset_coloops {T : Set α} (hT : T ⊆ M.coloops) :
    IsNearlyFinitary (M ／ T) ↔ IsNearlyFinitary M := by
  refine ⟨fun h B F hB hF hBF ↦ ?_, fun h B' F' hB' hF' hBF' ↦ ?_⟩
  · obtain ⟨hBT, hFT, hsub, heq⟩ := contract_coloops_base_diff_down hT hB hF hBF
    simpa [heq] using h hBT hFT hsub
  · obtain ⟨hBT, hFT, hsub, heq⟩ := contract_coloops_base_diff_up hT hB' hF' hBF'
    simpa [heq] using h hBT hFT hsub

/-- Contracting any subset `T ⊆ M.coloops` preserves and reflects `IsKNearlyFinitary k`. -/
theorem isKNearlyFinitary_contract_iff_of_subset_coloops {T : Set α} (hT : T ⊆ M.coloops)
    (k : ℕ) : IsKNearlyFinitary (M ／ T) k ↔ IsKNearlyFinitary M k := by
  refine ⟨fun h B F hB hF hBF ↦ ?_, fun h B' F' hB' hF' hBF' ↦ ?_⟩
  · obtain ⟨hBT, hFT, hsub, heq⟩ := contract_coloops_base_diff_down hT hB hF hBF
    simpa [heq] using h hBT hFT hsub
  · obtain ⟨hBT, hFT, hsub, heq⟩ := contract_coloops_base_diff_up hT hB' hF' hBF'
    simpa [heq] using h hBT hFT hsub

end NearlyFinitary

end PaperLib.Matroid
