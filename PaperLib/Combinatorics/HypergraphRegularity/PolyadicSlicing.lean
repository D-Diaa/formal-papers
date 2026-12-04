module

public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicRegularity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Combinatorics.HypergraphRegularity.PolyadicSampling
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-!
# Polyadic Regularity Calculus and Probabilistic Weighted Hypergraph Slicing

standard Lean axioms `(δ, d, 1)`-polyadic regularity calculus and the probabilistic weighted
Hypergraph
Slicing Lemma (`[RS07]`), extending `PolyadicRegularity` and `PolyadicSampling` without size
thresholds on the algebraic calculus and using product-space Hoeffding concentration for weighted
slicing.

## Main declarations

* Single-sub-base (`r = 1`) regularity API: `TauCeti.isPolyadicRegular_one_iff`,
  `TauCeti.isPolyadicSelfRegular_one_iff`, `TauCeti.relativeDensity_nonneg`,
  `TauCeti.relativeDensity_le_one`, `TauCeti.IsPolyadicRegular.abs_relativeDensity_sub_le`,
  `TauCeti.IsPolyadicRegular.to_selfRegular`.
* Regularity calculus: `TauCeti.IsPolyadicRegular.mono_delta`,
  `TauCeti.IsPolyadicRegular.density_shift`, `TauCeti.IsPolyadicRegular.compl`,
  `TauCeti.IsPolyadicRegular.sdiff`, `TauCeti.isPolyadicRegular_biUnion_sum`,
  `TauCeti.isPolyadicRegular_biUnion`, `TauCeti.isPolyadicSelfRegular_biUnion`,
  `TauCeti.IsPolyadicRegular.union`, `TauCeti.IsPolyadicRegular.slice_one`,
  `TauCeti.IsPolyadicRegular.of_symmDiff_left`, `TauCeti.IsPolyadicRegular.of_symmDiff_left_div`,
  `TauCeti.IsPolyadicRegular.of_subset_sdiff`, `TauCeti.IsPolyadicRegular.of_symmDiff_right`,
  `TauCeti.IsPolyadicRegular.of_symmDiff`.
* Probabilistic hypergraph slicing: `TauCeti.exists_weighted_regular_slicing`,
  `TauCeti.exists_equal_regular_slicing`.
* Concrete witnesses and sharpness: `TauCeti.isPolyadicRegular_calculus_fin4`,
  `TauCeti.exists_equal_regular_slicing_fin132`,
  `TauCeti.not_exists_equal_regular_slicing_disjoint_triangles`.
-/

public section

open Finset

namespace TauCeti

/-! ### Elementary `r = 1` regularity API and relative density bounds -/

section ElementaryRegularity

variable {V : Type*} [DecidableEq V]

private lemma card_inter_div_le_one {α : Type*} [DecidableEq α] (A B : Finset α) :
    (#(A ∩ B) : ℝ) / (#B : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos #B with h0 | hpos
  · simp [h0]
  · refine (div_le_one (Nat.cast_pos.mpr hpos)).mpr ?_
    exact_mod_cast card_le_card inter_subset_right

private lemma abs_div_sub_le_iff {a b d δ : ℝ} (hb : 0 < b) :
    |a / b - d| ≤ δ ↔ |a - d * b| ≤ δ * b := by
  rw [show a / b - d = (a - d * b) / b by field_simp [hb.ne'],
    abs_div, abs_of_pos hb, div_le_iff₀ hb]

private lemma tupleSupportedCliques_subset_of_subset (S : Finset V) (j : ℕ) {r : ℕ}
    {Q : Fin r → Finset (Finset V)} {G : Finset (Finset V)} (hQ : ∀ s, Q s ⊆ G) :
    tupleSupportedCliques S j r Q ⊆ supportedCliques S (j - 1) j G := fun _ hM ↦ by
  rcases mem_tupleSupportedCliques.mp hM with ⟨s, hs⟩
  exact supportedCliques_mono (hQ s) hs

/-- Relative density is always nonnegative. -/
lemma relativeDensity_nonneg (S : Finset V) (j : ℕ) (H G : Finset (Finset V)) :
    0 ≤ relativeDensity S j H G := by rw [relativeDensity_def]; positivity

/-- Relative density is always at most `1`. -/
lemma relativeDensity_le_one (S : Finset V) (j : ℕ) (H G : Finset (Finset V)) :
    relativeDensity S j H G ≤ 1 := by rw [relativeDensity_def]; exact card_inter_div_le_one _ _

/-- Intersecting `H` with `supportedCliques S (j - 1) j G` preserves `relativeDensity`. -/
lemma relativeDensity_inter_supportedCliques (S : Finset V) (j : ℕ) (H G : Finset (Finset V)) :
    relativeDensity S j (H ∩ supportedCliques S (j - 1) j G) G = relativeDensity S j H G := by
  rw [relativeDensity_def, relativeDensity_def, inter_assoc, inter_self]

/-- Two hypergraphs agreeing on `supportedCliques S (j - 1) j G` have equal relative density. -/
lemma relativeDensity_congr_inter {S : Finset V} {j : ℕ} {H H' G : Finset (Finset V)}
    (hEq : H ∩ supportedCliques S (j - 1) j G = H' ∩ supportedCliques S (j - 1) j G) :
    relativeDensity S j H G = relativeDensity S j H' G := by
  rw [relativeDensity_def, relativeDensity_def, hEq]

/-- Clean `r = 1` characterization of `IsPolyadicRegular` without `Fin 1` boilerplate. -/
lemma isPolyadicRegular_one_iff {S : Finset V} {j : ℕ} {δ d : ℝ} {H G : Finset (Finset V)} :
    IsPolyadicRegular S j δ d 1 H G ↔
      ∀ Q ⊆ G, 0 < #(supportedCliques S (j - 1) j Q) →
        δ * (#(supportedCliques S (j - 1) j G) : ℝ) ≤ (#(supportedCliques S (j - 1) j Q) : ℝ) →
        |relativeDensity S j H Q - d| ≤ δ := by
  rw [isPolyadicRegular_iff]
  refine ⟨fun h Q hQ hpos hge ↦ ?_, fun h Q hQ hpos hge ↦ ?_⟩
  · rw [← tupleRelativeDensity_const le_rfl H Q]
    exact h (fun _ ↦ Q) (fun _ ↦ hQ)
      (by rwa [tupleSupportedCliques_const le_rfl]) (by rwa [tupleSupportedCliques_const le_rfl])
  · have hQeq : Q = fun _ ↦ Q 0 := funext fun s ↦ by rw [Fin.eq_zero s]
    rw [hQeq, tupleSupportedCliques_const le_rfl] at hpos hge
    rw [hQeq, tupleRelativeDensity_const le_rfl]
    exact h (Q 0) (hQ 0) hpos hge

/-- Clean `r = 1` characterization of `IsPolyadicSelfRegular` without `Fin 1` boilerplate. -/
lemma isPolyadicSelfRegular_one_iff {S : Finset V} {j : ℕ} {δ : ℝ} {H G : Finset (Finset V)} :
    IsPolyadicSelfRegular S j δ 1 H G ↔
      ∀ Q ⊆ G, 0 < #(supportedCliques S (j - 1) j Q) →
        δ * (#(supportedCliques S (j - 1) j G) : ℝ) ≤ (#(supportedCliques S (j - 1) j Q) : ℝ) →
        |relativeDensity S j H Q - relativeDensity S j H G| ≤ δ := by
  rw [isPolyadicSelfRegular_iff, isPolyadicRegular_one_iff]

/-- Monotonicity of `IsPolyadicRegular` in the error parameter `δ`. -/
lemma IsPolyadicRegular.mono_delta {S : Finset V} {j r : ℕ} {δ₁ δ₂ d : ℝ}
    {H G : Finset (Finset V)} (hreg : IsPolyadicRegular S j δ₁ d r H G) (hδ : δ₁ ≤ δ₂) :
    IsPolyadicRegular S j δ₂ d r H G := by
  rw [isPolyadicRegular_iff] at hreg ⊢
  exact fun Q hQ hpos hge ↦
    (hreg Q hQ hpos ((mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)).trans hge)).trans hδ

/-- Monotonicity of `IsPolyadicSelfRegular` in the error parameter `δ`. -/
lemma IsPolyadicSelfRegular.mono_delta {S : Finset V} {j r : ℕ} {δ₁ δ₂ : ℝ}
    {H G : Finset (Finset V)} (hreg : IsPolyadicSelfRegular S j δ₁ r H G) (hδ : δ₁ ≤ δ₂) :
    IsPolyadicSelfRegular S j δ₂ r H G :=
  isPolyadicSelfRegular_iff.mpr ((isPolyadicSelfRegular_iff.mp hreg).mono_delta hδ)

/-- Every hypergraph is vacuously polyadic-regular over a base with no supported cliques. -/
lemma IsPolyadicRegular.of_empty {S : Finset V} {j r : ℕ} {δ d : ℝ} {H G : Finset (Finset V)}
    (hG : supportedCliques S (j - 1) j G = ∅) : IsPolyadicRegular S j δ d r H G := by
  rw [isPolyadicRegular_iff]; intro Q hQ hpos _
  rw [subset_empty.mp ((tupleSupportedCliques_subset_of_subset S j hQ).trans_eq hG),
    card_empty] at hpos
  exact (lt_irrefl 0 hpos).elim

/-- Polyadic regularity depends only on `H ∩ supportedCliques S (j - 1) j G`. -/
lemma IsPolyadicRegular.congr_inter {S : Finset V} {j r : ℕ} {δ d : ℝ}
    {H H' G : Finset (Finset V)}
    (hEq : H ∩ supportedCliques S (j - 1) j G = H' ∩ supportedCliques S (j - 1) j G) :
    IsPolyadicRegular S j δ d r H G ↔ IsPolyadicRegular S j δ d r H' G := by
  have htr : ∀ Q : Fin r → Finset (Finset V), (∀ s, Q s ⊆ G) →
      tupleRelativeDensity S j r H Q = tupleRelativeDensity S j r H' Q := fun Q hQ ↦ by
    have hsub := tupleSupportedCliques_subset_of_subset S j hQ
    rw [tupleRelativeDensity_def, tupleRelativeDensity_def,
      show H ∩ tupleSupportedCliques S j r Q =
          (H ∩ supportedCliques S (j - 1) j G) ∩ tupleSupportedCliques S j r Q by
        rw [inter_assoc, inter_eq_right.mpr hsub], hEq, inter_assoc, inter_eq_right.mpr hsub]
  simp only [isPolyadicRegular_iff]
  exact ⟨fun h Q hQ hpos hge ↦ htr Q hQ ▸ h Q hQ hpos hge,
    fun h Q hQ hpos hge ↦ (htr Q hQ).symm ▸ h Q hQ hpos hge⟩

/-- The empty hypergraph is `(δ, 0, r)`-regular for any `0 ≤ δ`. -/
lemma isPolyadicRegular_empty {S : Finset V} {j r : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (G : Finset (Finset V)) : IsPolyadicRegular S j δ 0 r ∅ G := by
  rw [isPolyadicRegular_iff]; intro Q _ _ _
  rw [tupleRelativeDensity_def, empty_inter, card_empty, Nat.cast_zero, zero_div, sub_zero,
    abs_zero]; exact hδ

/-- The full supported clique family is `(δ, 1, r)`-regular for any `0 ≤ δ`. -/
lemma isPolyadicRegular_supportedCliques {S : Finset V} {j r : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (G : Finset (Finset V)) :
    IsPolyadicRegular S j δ 1 r (supportedCliques S (j - 1) j G) G := by
  rw [isPolyadicRegular_iff]; intro Q hQ hpos _
  rw [tupleRelativeDensity_def, inter_eq_right.mpr (tupleSupportedCliques_subset_of_subset S j hQ),
    div_self (Nat.cast_pos.mpr hpos).ne', sub_self, abs_zero]; exact hδ

/-- **Sharp density closeness (`r = 1`, no `0 < δ` threshold)**: if `H` is `(δ, d, 1)`-regular
with respect to `G`, `supportedCliques S (j - 1) j G` is nonempty, and `δ ≤ 1`, then
`|relativeDensity S j H G - d| ≤ δ`. -/
theorem IsPolyadicRegular.abs_relativeDensity_sub_le {S : Finset V} {j : ℕ} {δ d : ℝ}
    {H G : Finset (Finset V)} (hreg : IsPolyadicRegular S j δ d 1 H G)
    (hK : (supportedCliques S (j - 1) j G).Nonempty) (hδ1 : δ ≤ 1) :
    |relativeDensity S j H G - d| ≤ δ :=
  isPolyadicRegular_one_iff.mp hreg G Subset.rfl (card_pos.mpr hK) <| by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg _)

/-- Every `(δ, d, 1)`-regular hypergraph (`0 ≤ δ ≤ 1`, nonempty supported cliques) is
`(2 * δ, 1)`-self-regular. -/
theorem IsPolyadicRegular.to_selfRegular {S : Finset V} {j : ℕ} {δ d : ℝ}
    {H G : Finset (Finset V)} (hreg : IsPolyadicRegular S j δ d 1 H G)
    (hK : (supportedCliques S (j - 1) j G).Nonempty) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsPolyadicSelfRegular S j (2 * δ) 1 H G := by
  have hdG := hreg.abs_relativeDensity_sub_le hK hδ1
  rw [isPolyadicSelfRegular_one_iff]; intro Q hQ hpos hge
  have hQ' := isPolyadicRegular_one_iff.mp hreg Q hQ hpos <|
    (mul_le_mul_of_nonneg_right (by linarith : δ ≤ 2 * δ) (Nat.cast_nonneg _)).trans hge
  linarith [abs_sub_le (relativeDensity S j H Q) d (relativeDensity S j H G),
    abs_sub_comm d (relativeDensity S j H G)]

end ElementaryRegularity

/-! ### Algebraic calculus of polyadic regularity -/

section RegularityCalculus

variable {V : Type*} [DecidableEq V]

/-- **Density shift**: shifting `d` to `d'` within distance `η ≥ 0` yields `(δ + η, d', r)`-
regularity. -/
theorem IsPolyadicRegular.density_shift {S : Finset V} {j r : ℕ} {δ d d' η : ℝ}
    {H G : Finset (Finset V)} (hreg : IsPolyadicRegular S j δ d r H G)
    (hη : 0 ≤ η) (hdd' : |d - d'| ≤ η) : IsPolyadicRegular S j (δ + η) d' r H G := by
  rw [isPolyadicRegular_iff] at hreg ⊢; intro Q hQ hpos hge
  have hQ' := hreg Q hQ hpos <|
    (mul_le_mul_of_nonneg_right (by linarith : δ ≤ δ + η) (Nat.cast_nonneg _)).trans hge
  linarith [abs_sub_le (tupleRelativeDensity S j r H Q) d d']

/-- **Complement regularity**: if `H` is `(δ, d, r)`-regular with respect to `G`, then
`supportedCliques S (j - 1) j G \ H` is `(δ, 1 - d, r)`-regular with respect to `G`. -/
theorem IsPolyadicRegular.compl {S : Finset V} {j r : ℕ} {δ d : ℝ}
    {H G : Finset (Finset V)} (hreg : IsPolyadicRegular S j δ d r H G) :
    IsPolyadicRegular S j δ (1 - d) r (supportedCliques S (j - 1) j G \ H) G := by
  set KG := supportedCliques S (j - 1) j G
  rw [isPolyadicRegular_iff] at hreg ⊢; intro Q hQ hpos hge
  set KQ := tupleSupportedCliques S j r Q
  have hsub : KQ ⊆ KG := tupleSupportedCliques_subset_of_subset S j hQ
  have hinter : (KG \ H) ∩ KQ = KQ \ (H ∩ KQ) := by
    ext e; simp only [mem_inter, mem_sdiff]
    exact ⟨fun ⟨⟨_, hnH⟩, hQ'⟩ ↦ ⟨hQ', fun ⟨hH, _⟩ ↦ hnH hH⟩,
      fun ⟨hQ', hn⟩ ↦ ⟨⟨hsub hQ', fun hH ↦ hn ⟨hH, hQ'⟩⟩, hQ'⟩⟩
  have hcardR : (#((KG \ H) ∩ KQ) : ℝ) + (#(H ∩ KQ) : ℝ) = (#KQ : ℝ) := by
    exact_mod_cast (by rw [hinter, card_sdiff_add_card_eq_card inter_subset_right])
  have hposR : (0 : ℝ) < (#KQ : ℝ) := Nat.cast_pos.mpr hpos
  have hdens : tupleRelativeDensity S j r (KG \ H) Q = 1 - tupleRelativeDensity S j r H Q := by
    rw [tupleRelativeDensity_def, tupleRelativeDensity_def,
      show (#((KG \ H) ∩ KQ) : ℝ) = (#KQ : ℝ) - (#(H ∩ KQ) : ℝ) by linarith,
      sub_div, div_self hposR.ne']
  rw [hdens, show 1 - tupleRelativeDensity S j r H Q - (1 - d) =
      -(tupleRelativeDensity S j r H Q - d) by ring, abs_neg]
  exact hreg Q hQ hpos hge

/-- **Set difference / subset regularity**: if `H₁ ∩ K_j(G) ⊆ H₂ ∩ K_j(G)`, `H₁` is
`(δ₁, d₁, r)`-regular (`0 ≤ δ₁`), and `H₂` is `(δ₂, d₂, r)`-regular (`0 ≤ δ₂`), then `H₂ \ H₁`
is `(δ₁ + δ₂, d₂ - d₁, r)`-regular with respect to `G`. -/
theorem IsPolyadicRegular.sdiff {S : Finset V} {j r : ℕ} {δ₁ δ₂ d₁ d₂ : ℝ}
    {H₁ H₂ G : Finset (Finset V)}
    (hsub : H₁ ∩ supportedCliques S (j - 1) j G ⊆ H₂ ∩ supportedCliques S (j - 1) j G)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hreg₁ : IsPolyadicRegular S j δ₁ d₁ r H₁ G)
    (hreg₂ : IsPolyadicRegular S j δ₂ d₂ r H₂ G) :
    IsPolyadicRegular S j (δ₁ + δ₂) (d₂ - d₁) r (H₂ \ H₁) G := by
  rw [isPolyadicRegular_iff] at hreg₁ hreg₂ ⊢; intro Q hQ hpos hge
  set KQ := tupleSupportedCliques S j r Q
  have hQsub := tupleSupportedCliques_subset_of_subset S j hQ
  have h12 : H₁ ∩ KQ ⊆ H₂ ∩ KQ := fun e he ↦
    let ⟨h1, hQ'⟩ := mem_inter.mp he
    mem_inter.mpr ⟨(mem_inter.mp (hsub (mem_inter.mpr ⟨h1, hQsub hQ'⟩))).1, hQ'⟩
  have hinter : (H₂ \ H₁) ∩ KQ = (H₂ ∩ KQ) \ (H₁ ∩ KQ) := by
    ext e; simp only [mem_inter, mem_sdiff]; tauto
  have hcardR : (#((H₂ \ H₁) ∩ KQ) : ℝ) + (#(H₁ ∩ KQ) : ℝ) = (#(H₂ ∩ KQ) : ℝ) := by
    exact_mod_cast (by rw [hinter, card_sdiff_add_card_eq_card h12])
  have hdens : tupleRelativeDensity S j r (H₂ \ H₁) Q =
      tupleRelativeDensity S j r H₂ Q - tupleRelativeDensity S j r H₁ Q := by
    rw [tupleRelativeDensity_def, tupleRelativeDensity_def, tupleRelativeDensity_def,
      show (#((H₂ \ H₁) ∩ KQ) : ℝ) = (#(H₂ ∩ KQ) : ℝ) - (#(H₁ ∩ KQ) : ℝ) by linarith, sub_div]
  have hb₁ := hreg₁ Q hQ hpos <|
    (mul_le_mul_of_nonneg_right (by linarith : δ₁ ≤ δ₁ + δ₂) (Nat.cast_nonneg _)).trans hge
  have hb₂ := hreg₂ Q hQ hpos <|
    (mul_le_mul_of_nonneg_right (by linarith : δ₂ ≤ δ₁ + δ₂) (Nat.cast_nonneg _)).trans hge
  rw [hdens, show tupleRelativeDensity S j r H₂ Q - tupleRelativeDensity S j r H₁ Q - (d₂ - d₁) =
      (tupleRelativeDensity S j r H₂ Q - d₂) - (tupleRelativeDensity S j r H₁ Q - d₁) by ring]
  exact (abs_sub _ _).trans (by linarith)

/-- **Disjoint union regularity (variable errors)**: if `{H i}_{i ∈ I}` are pairwise disjoint on
`supportedCliques S (j - 1) j G` and each `H i` is `(δ i, d i, r)`-regular (`0 ≤ δ i`), then
`I.biUnion H` is `(∑ i ∈ I, δ i, ∑ i ∈ I, d i, r)`-regular with respect to `G`. -/
theorem isPolyadicRegular_biUnion_sum {ι : Type*} {S : Finset V} {j r : ℕ}
    {I : Finset ι} {δ d : ι → ℝ} {H : ι → Finset (Finset V)} {G : Finset (Finset V)}
    (hdisj : (I : Set ι).PairwiseDisjoint fun i ↦ H i ∩ supportedCliques S (j - 1) j G)
    (hδ : ∀ i ∈ I, 0 ≤ δ i)
    (hreg : ∀ i ∈ I, IsPolyadicRegular S j (δ i) (d i) r (H i) G) :
    IsPolyadicRegular S j (∑ i ∈ I, δ i) (∑ i ∈ I, d i) r (I.biUnion H) G := by
  rw [isPolyadicRegular_iff]; intro Q hQ hpos hge
  set KQ := tupleSupportedCliques S j r Q
  have hQsub := tupleSupportedCliques_subset_of_subset S j hQ
  have hinter : I.biUnion H ∩ KQ = I.biUnion fun i ↦ H i ∩ KQ := by
    ext e; simp only [mem_inter, mem_biUnion]
    exact ⟨fun ⟨⟨i, hi, hH⟩, hQ'⟩ ↦ ⟨i, hi, hH, hQ'⟩, fun ⟨i, hi, hH, hQ'⟩ ↦ ⟨⟨i, hi, hH⟩, hQ'⟩⟩
  have hdisjQ : (I : Set ι).PairwiseDisjoint fun i ↦ H i ∩ KQ := fun _ hi₁ _ hi₂ hne ↦
    (hdisj hi₁ hi₂ hne).mono (inter_subset_inter_left hQsub) (inter_subset_inter_left hQsub)
  have hdens : tupleRelativeDensity S j r (I.biUnion H) Q =
      ∑ i ∈ I, tupleRelativeDensity S j r (H i) Q := by
    rw [tupleRelativeDensity_def, hinter, card_biUnion hdisjQ, Nat.cast_sum, sum_div]
    simp_rw [tupleRelativeDensity_def]; rfl
  rw [hdens, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
  exact isPolyadicRegular_iff.mp (hreg i hi) Q hQ hpos <|
    (mul_le_mul_of_nonneg_right (single_le_sum hδ hi) (Nat.cast_nonneg _)).trans hge

/-- **Disjoint union regularity (uniform error)**: if `{H i}_{i ∈ I}` are pairwise disjoint on
`supportedCliques S (j - 1) j G` and each `H i` is `(δ, d i, r)`-regular (`0 ≤ δ`), then
`I.biUnion H` is `((#I : ℝ) * δ, ∑ i ∈ I, d i, r)`-regular with respect to `G`. -/
theorem isPolyadicRegular_biUnion {ι : Type*} {S : Finset V} {j r : ℕ}
    {I : Finset ι} {δ : ℝ} {d : ι → ℝ} {H : ι → Finset (Finset V)} {G : Finset (Finset V)}
    (hdisj : (I : Set ι).PairwiseDisjoint fun i ↦ H i ∩ supportedCliques S (j - 1) j G)
    (hδ : 0 ≤ δ) (hreg : ∀ i ∈ I, IsPolyadicRegular S j δ (d i) r (H i) G) :
    IsPolyadicRegular S j ((#I : ℝ) * δ) (∑ i ∈ I, d i) r (I.biUnion H) G := by
  simpa only [sum_const, nsmul_eq_mul] using
    isPolyadicRegular_biUnion_sum hdisj (fun _ _ ↦ hδ) hreg

/-- **Disjoint union self-regularity**: if `{H i}_{i ∈ I}` are pairwise disjoint on
`supportedCliques S (j - 1) j G` and each `H i` is `(δ, r)`-self-regular (`0 ≤ δ`), then
`I.biUnion H` is `((#I : ℝ) * δ, r)`-self-regular with respect to `G`. -/
theorem isPolyadicSelfRegular_biUnion {ι : Type*} {S : Finset V} {j r : ℕ}
    {I : Finset ι} {δ : ℝ} {H : ι → Finset (Finset V)} {G : Finset (Finset V)}
    (hdisj : (I : Set ι).PairwiseDisjoint fun i ↦ H i ∩ supportedCliques S (j - 1) j G)
    (hδ : 0 ≤ δ) (hreg : ∀ i ∈ I, IsPolyadicSelfRegular S j δ r (H i) G) :
    IsPolyadicSelfRegular S j ((#I : ℝ) * δ) r (I.biUnion H) G := by
  have hd_eq : relativeDensity S j (I.biUnion H) G = ∑ i ∈ I, relativeDensity S j (H i) G := by
    have hinter : I.biUnion H ∩ supportedCliques S (j - 1) j G =
        I.biUnion fun i ↦ H i ∩ supportedCliques S (j - 1) j G := by
      ext e; simp only [mem_inter, mem_biUnion]
      exact ⟨fun ⟨⟨i, hi, hH⟩, hK⟩ ↦ ⟨i, hi, hH, hK⟩, fun ⟨i, hi, hH, hK⟩ ↦ ⟨⟨i, hi, hH⟩, hK⟩⟩
    rw [relativeDensity_def, hinter, card_biUnion hdisj, Nat.cast_sum, sum_div]
    simp_rw [relativeDensity_def]
  rw [isPolyadicSelfRegular_iff, hd_eq]
  exact isPolyadicRegular_biUnion hdisj hδ fun i hi ↦ isPolyadicSelfRegular_iff.mp (hreg i hi)

/-- **Binary disjoint union regularity**: if `H₁` and `H₂` are disjoint on
`supportedCliques S (j - 1) j G`, `H₁` is `(δ₁, d₁, r)`-regular (`0 ≤ δ₁`), and `H₂` is
`(δ₂, d₂, r)`-regular (`0 ≤ δ₂`), then `H₁ ∪ H₂` is `(δ₁ + δ₂, d₁ + d₂, r)`-regular. -/
theorem IsPolyadicRegular.union {S : Finset V} {j r : ℕ} {δ₁ δ₂ d₁ d₂ : ℝ}
    {H₁ H₂ G : Finset (Finset V)}
    (hdisj : Disjoint (H₁ ∩ supportedCliques S (j - 1) j G)
      (H₂ ∩ supportedCliques S (j - 1) j G))
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hreg₁ : IsPolyadicRegular S j δ₁ d₁ r H₁ G)
    (hreg₂ : IsPolyadicRegular S j δ₂ d₂ r H₂ G) :
    IsPolyadicRegular S j (δ₁ + δ₂) (d₁ + d₂) r (H₁ ∪ H₂) G := by
  rw [isPolyadicRegular_iff] at hreg₁ hreg₂ ⊢; intro Q hQ hpos hge
  have hQsub := tupleSupportedCliques_subset_of_subset S j hQ
  have hdj : Disjoint (H₁ ∩ tupleSupportedCliques S j r Q) (H₂ ∩ tupleSupportedCliques S j r Q) :=
    hdisj.mono (inter_subset_inter_left hQsub) (inter_subset_inter_left hQsub)
  have hdens : tupleRelativeDensity S j r (H₁ ∪ H₂) Q =
      tupleRelativeDensity S j r H₁ Q + tupleRelativeDensity S j r H₂ Q := by
    rw [tupleRelativeDensity_def, tupleRelativeDensity_def, tupleRelativeDensity_def,
      union_inter_distrib_right, card_union_of_disjoint hdj, Nat.cast_add, add_div]
  have hb₁ := hreg₁ Q hQ hpos <|
    (mul_le_mul_of_nonneg_right (by linarith : δ₁ ≤ δ₁ + δ₂) (Nat.cast_nonneg _)).trans hge
  have hb₂ := hreg₂ Q hQ hpos <|
    (mul_le_mul_of_nonneg_right (by linarith : δ₂ ≤ δ₁ + δ₂) (Nat.cast_nonneg _)).trans hge
  rw [hdens, show tupleRelativeDensity S j r H₁ Q + tupleRelativeDensity S j r H₂ Q - (d₁ + d₂) =
      (tupleRelativeDensity S j r H₁ Q - d₁) + (tupleRelativeDensity S j r H₂ Q - d₂) by ring]
  exact (abs_add_le _ _).trans (by linarith)

private lemma slice_of_nonneg {S : Finset V} {j r : ℕ} {δ d α₀ : ℝ}
    {H G G' : Finset (Finset V)} (hreg : IsPolyadicRegular S j δ d r H G)
    (hδ : 0 ≤ δ) (hα0 : 0 < α₀) (hα1 : α₀ ≤ 1) (hG' : G' ⊆ G)
    (hK' : α₀ * (#(supportedCliques S (j - 1) j G) : ℝ) ≤
      (#(supportedCliques S (j - 1) j G') : ℝ)) :
    IsPolyadicRegular S j (δ / α₀) d r H G' := by
  rw [isPolyadicRegular_iff] at hreg ⊢; intro Q hQ hpos hge
  have hgeG : δ * (#(supportedCliques S (j - 1) j G) : ℝ) ≤
      (#(tupleSupportedCliques S j r Q) : ℝ) := calc
    δ * (#(supportedCliques S (j - 1) j G) : ℝ)
        = (δ / α₀) * (α₀ * (#(supportedCliques S (j - 1) j G) : ℝ)) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hα0.ne']
    _ ≤ (δ / α₀) * (#(supportedCliques S (j - 1) j G') : ℝ) :=
          mul_le_mul_of_nonneg_left hK' (div_nonneg hδ hα0.le)
    _ ≤ (#(tupleSupportedCliques S j r Q) : ℝ) := hge
  exact (hreg Q (fun s ↦ (hQ s).trans hG') hpos hgeG).trans ((le_div_iff₀ hα0).mpr (by nlinarith))

/-- **Dense sub-base restriction (`r = 1`)**: clean specialization of `IsPolyadicRegular.slice`
requiring only `0 ≤ δ` and `0 < α₀ ≤ 1`. -/
theorem IsPolyadicRegular.slice_one {S : Finset V} {j : ℕ} {δ d α₀ : ℝ}
    {H G G' : Finset (Finset V)} (hreg : IsPolyadicRegular S j δ d 1 H G)
    (hδ : 0 ≤ δ) (hα0 : 0 < α₀) (hα1 : α₀ ≤ 1) (hG' : G' ⊆ G)
    (hK' : α₀ * (#(supportedCliques S (j - 1) j G) : ℝ) ≤
      (#(supportedCliques S (j - 1) j G') : ℝ)) :
    IsPolyadicRegular S j (δ / α₀) d 1 H G' :=
  slice_of_nonneg hreg hδ hα0 hα1 hG' hK'

private lemma card_inter_le_add_symmDiff {α : Type*} [DecidableEq α] (A B C : Finset α) :
    #(A ∩ C) ≤ #(B ∩ C) + #((symmDiff A B) ∩ C) := by
  refine (card_le_card (t := (B ∩ C) ∪ ((symmDiff A B) ∩ C)) fun x hx ↦ ?_).trans
    (card_union_le _ _)
  rcases mem_inter.mp hx with ⟨hxA, hxC⟩
  by_cases hxB : x ∈ B
  · exact mem_union_left _ (mem_inter.mpr ⟨hxB, hxC⟩)
  · exact mem_union_right _ (mem_inter.mpr ⟨mem_symmDiff.mpr (Or.inl ⟨hxA, hxB⟩), hxC⟩)

private lemma abs_card_inter_sub_le_symmDiff {α : Type*} [DecidableEq α] (A B C : Finset α) :
    |(#(A ∩ C) : ℝ) - (#(B ∩ C) : ℝ)| ≤ (#((symmDiff A B) ∩ C) : ℝ) := by
  have h1 : (#(A ∩ C) : ℝ) ≤ (#(B ∩ C) : ℝ) + (#((symmDiff A B) ∩ C) : ℝ) := by
    exact_mod_cast card_inter_le_add_symmDiff A B C
  have h2 : (#(B ∩ C) : ℝ) ≤ (#(A ∩ C) : ℝ) + (#((symmDiff A B) ∩ C) : ℝ) := by
    rw [symmDiff_comm]; exact_mod_cast card_inter_le_add_symmDiff B A C
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Symmetric-difference stability in `H` (division-free)**: if `H` is `(δ, d, r)`-regular
with respect to `G`, `#((H ∆ H') ∩ K_j(G)) ≤ η * #K_j(G)`, `δ ≤ δ'`, and `η ≤ (δ' - δ) * δ'`,
then `H'` is `(δ', d, r)`-regular with respect to `G`. -/
theorem IsPolyadicRegular.of_symmDiff_left {S : Finset V} {j r : ℕ} {δ δ' d η : ℝ}
    {H H' G : Finset (Finset V)} (hreg : IsPolyadicRegular S j δ d r H G)
    (hdiff : (#((symmDiff H H') ∩ supportedCliques S (j - 1) j G) : ℝ) ≤
      η * (#(supportedCliques S (j - 1) j G) : ℝ))
    (hδ : δ ≤ δ') (hbound : η ≤ (δ' - δ) * δ') :
    IsPolyadicRegular S j δ' d r H' G := by
  set KG := supportedCliques S (j - 1) j G
  rw [isPolyadicRegular_iff] at hreg ⊢; intro Q hQ hpos hge
  set KQ := tupleSupportedCliques S j r Q
  have hQsub : KQ ⊆ KG := tupleSupportedCliques_subset_of_subset S j hQ
  have hregQ := hreg Q hQ hpos ((mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)).trans hge)
  have hposR : (0 : ℝ) < (#KQ : ℝ) := Nat.cast_pos.mpr hpos
  have hcard_diff : |(#(H' ∩ KQ) : ℝ) - (#(H ∩ KQ) : ℝ)| ≤ (δ' - δ) * (#KQ : ℝ) := calc
    |(#(H' ∩ KQ) : ℝ) - (#(H ∩ KQ) : ℝ)|
        ≤ (#((symmDiff H' H) ∩ KQ) : ℝ) := abs_card_inter_sub_le_symmDiff H' H KQ
    _ ≤ (#((symmDiff H H') ∩ KG) : ℝ) := by
          rw [symmDiff_comm]; exact_mod_cast card_le_card (inter_subset_inter_left hQsub)
    _ ≤ η * (#KG : ℝ) := hdiff
    _ ≤ ((δ' - δ) * δ') * (#KG : ℝ) := mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg _)
    _ = (δ' - δ) * (δ' * (#KG : ℝ)) := by ring
    _ ≤ (δ' - δ) * (#KQ : ℝ) := mul_le_mul_of_nonneg_left hge (by linarith)
  have hdens_diff :
      |tupleRelativeDensity S j r H' Q - tupleRelativeDensity S j r H Q| ≤ δ' - δ := by
    rw [tupleRelativeDensity_def, tupleRelativeDensity_def, ← sub_div, abs_div, abs_of_pos hposR,
      div_le_iff₀ hposR]; exact hcard_diff
  linarith [abs_sub_le (tupleRelativeDensity S j r H' Q) (tupleRelativeDensity S j r H Q) d]

/-- **Symmetric-difference stability in `H` (division form)**: if `H` is `(δ, d, r)`-regular
with respect to `G`, `#((H ∆ H') ∩ K_j(G)) ≤ η * #K_j(G)`, `0 < δ'`, `δ ≤ δ'`, and
`δ + η / δ' ≤ δ'`, then `H'` is `(δ', d, r)`-regular with respect to `G`. -/
theorem IsPolyadicRegular.of_symmDiff_left_div {S : Finset V} {j r : ℕ} {δ δ' d η : ℝ}
    {H H' G : Finset (Finset V)} (hreg : IsPolyadicRegular S j δ d r H G)
    (hdiff : (#((symmDiff H H') ∩ supportedCliques S (j - 1) j G) : ℝ) ≤
      η * (#(supportedCliques S (j - 1) j G) : ℝ))
    (hδ'pos : 0 < δ') (hδ : δ ≤ δ') (hbound : δ + η / δ' ≤ δ') :
    IsPolyadicRegular S j δ' d r H' G :=
  hreg.of_symmDiff_left hdiff hδ <| (div_le_iff₀ hδ'pos).mp (by linarith)

/-- **Sub-base removal stability**: if `G' ⊆ G` deletes at most an `η`-fraction of
`supportedCliques S (j - 1) j G` (`0 ≤ η < 1`), then `(δ, d, r)`-regularity (`0 ≤ δ`) transfers
from `G` to `G'` with error `δ / (1 - η)`. -/
theorem IsPolyadicRegular.of_subset_sdiff {S : Finset V} {j r : ℕ} {δ d η : ℝ}
    {H G G' : Finset (Finset V)} (hreg : IsPolyadicRegular S j δ d r H G)
    (hδ : 0 ≤ δ) (hη0 : 0 ≤ η) (hη1 : η < 1) (hG' : G' ⊆ G)
    (hsdiff : (#(supportedCliques S (j - 1) j G \ supportedCliques S (j - 1) j G') : ℝ) ≤
      η * (#(supportedCliques S (j - 1) j G) : ℝ)) :
    IsPolyadicRegular S j (δ / (1 - η)) d r H G' := by
  have hK' : (1 - η) * (#(supportedCliques S (j - 1) j G) : ℝ) ≤
      (#(supportedCliques S (j - 1) j G') : ℝ) := by
    have hR : (#(supportedCliques S (j - 1) j G \ supportedCliques S (j - 1) j G') : ℝ) +
        (#(supportedCliques S (j - 1) j G') : ℝ) = (#(supportedCliques S (j - 1) j G) : ℝ) := by
      exact_mod_cast card_sdiff_add_card_eq_card (supportedCliques_mono hG')
    linarith
  exact slice_of_nonneg hreg hδ (by linarith) (by linarith) hG' hK'

private lemma tupleSupportedCliques_inter_right {S : Finset V} {j r : ℕ}
    (Q : Fin r → Finset (Finset V)) (G : Finset (Finset V)) :
    tupleSupportedCliques S j r (fun s ↦ Q s ∩ G) =
      tupleSupportedCliques S j r Q ∩ supportedCliques S (j - 1) j G := by
  ext e; simp only [mem_tupleSupportedCliques, mem_inter, supportedCliques_inter]
  exact ⟨fun ⟨s, hsQ, hsG⟩ ↦ ⟨⟨s, hsQ⟩, hsG⟩, fun ⟨⟨s, hsQ⟩, hsG⟩ ↦ ⟨s, hsQ, hsG⟩⟩

private lemma pos_of_symmDiff_params {δ δ' η k k₀ Δ : ℝ} (hk : 0 < k) (hkpos : 0 < k₀ + Δ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ δ') (hδ'1 : δ' < 1) (hη0 : 0 ≤ η)
    (hcond2 : η ≤ (δ' - δ) * δ' * (1 - η)) (hΔ : Δ ≤ η * k) (hge : δ' * (1 - η) * k ≤ k₀ + Δ)
    (hk₀_ge : δ * k ≤ k₀) : 0 < k₀ := by
  by_cases hη_zero : η = 0
  · have hΔ0 : Δ ≤ 0 := by rwa [hη_zero, zero_mul] at hΔ
    linarith
  · have hηpos : 0 < η := lt_of_le_of_ne hη0 (Ne.symm hη_zero)
    by_cases hδpos : 0 < δ
    · exact lt_of_lt_of_le (mul_pos hδpos hk) hk₀_ge
    · have hδ_eq : δ = 0 := le_antisymm (not_lt.mp hδpos) hδ0
      rw [hδ_eq, sub_zero] at hcond2
      have hδ'0 : 0 ≤ δ' := hδ0.trans hδ
      have h1η : 0 < 1 - η := by
        by_contra hle; push Not at hle
        have : δ' * δ' * (1 - η) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hδ'0 hδ'0) hle
        linarith
      have hδ'pos : 0 < δ' := by
        by_contra hle; push Not at hle
        have : δ' = 0 := le_antisymm hle hδ'0
        rw [this] at hcond2; norm_num at hcond2; linarith
      have hstrict : η < δ' * (1 - η) := by nlinarith
      exact lt_of_lt_of_le (mul_pos (by linarith : 0 < δ' * (1 - η) - η) hk)
        (by rw [sub_mul]; linarith)

/-- **General base symmetric-difference stability**: if `H` is `(δ, d, r)`-regular with respect
to `G` (`0 ≤ d ≤ 1`, `0 ≤ δ ≤ δ'`), `#(K_j(G) ∆ K_j(G')) ≤ η * #K_j(G)` (`0 ≤ η`),
`δ + η ≤ δ' * (1 - η)`, and `η ≤ (δ' - δ) * δ' * (1 - η)`, then `H` is `(δ', d, r)`-regular
with respect to `G'`. -/
theorem IsPolyadicRegular.of_symmDiff_right {S : Finset V} {j r : ℕ} {δ δ' d η : ℝ}
    {H G G' : Finset (Finset V)} (hreg : IsPolyadicRegular S j δ d r H G)
    (hdiff : (#(symmDiff (supportedCliques S (j - 1) j G)
        (supportedCliques S (j - 1) j G')) : ℝ) ≤
      η * (#(supportedCliques S (j - 1) j G) : ℝ))
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ δ') (hη0 : 0 ≤ η)
    (hcond1 : δ + η ≤ δ' * (1 - η)) (hcond2 : η ≤ (δ' - δ) * δ' * (1 - η)) :
    IsPolyadicRegular S j δ' d r H G' := by
  set KG := supportedCliques S (j - 1) j G; set KG' := supportedCliques S (j - 1) j G'
  by_cases hδ'1 : 1 ≤ δ'
  · rw [isPolyadicRegular_iff]; intro Q _ _ _
    have h0 : 0 ≤ tupleRelativeDensity S j r H Q := by rw [tupleRelativeDensity_def]; positivity
    have h1 : tupleRelativeDensity S j r H Q ≤ 1 := by
      rw [tupleRelativeDensity_def]; exact card_inter_div_le_one _ _
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans hδ'1
  push Not at hδ'1
  rcases Nat.eq_zero_or_pos #KG with hK0 | hKpos
  · rw [hK0, Nat.cast_zero, mul_zero] at hdiff
    have hsymm0 : symmDiff KG KG' = ∅ :=
      card_eq_zero.mp (Nat.eq_zero_of_le_zero (by exact_mod_cast hdiff))
    exact IsPolyadicRegular.of_empty ((symmDiff_eq_bot.mp hsymm0).symm.trans (card_eq_zero.mp hK0))
  have hKposR : (0 : ℝ) < (#KG : ℝ) := Nat.cast_pos.mpr hKpos
  have hKG' : (1 - η) * (#KG : ℝ) ≤ (#KG' : ℝ) := by
    have hsub : KG ⊆ KG' ∪ symmDiff KG KG' := fun x hx ↦ by
      by_cases hx' : x ∈ KG'
      · exact mem_union_left _ hx'
      · exact mem_union_right _ (mem_symmDiff.mpr (Or.inl ⟨hx, hx'⟩))
    have h1 : (#KG : ℝ) ≤ (#KG' : ℝ) + (#(symmDiff KG KG') : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    linarith
  rw [isPolyadicRegular_iff] at hreg ⊢; intro Q hQ hpos hge
  set KQ := tupleSupportedCliques S j r Q
  set Q₀ : Fin r → Finset (Finset V) := fun s ↦ Q s ∩ G
  have hKQ₀_eq : tupleSupportedCliques S j r Q₀ = KQ ∩ KG := tupleSupportedCliques_inter_right Q G
  set KQ₀ := tupleSupportedCliques S j r Q₀
  have hKQ₀_sub : KQ₀ ⊆ KQ := hKQ₀_eq ▸ inter_subset_left
  have hΔ_le : (#(KQ \ KQ₀) : ℝ) ≤ η * (#KG : ℝ) := by
    refine (Nat.cast_le.mpr (card_le_card fun e he ↦ ?_)).trans hdiff
    rcases mem_sdiff.mp he with ⟨heQ, henot⟩
    exact mem_symmDiff.mpr (Or.inr ⟨tupleSupportedCliques_subset_of_subset S j hQ heQ,
      fun heG ↦ henot (hKQ₀_eq ▸ mem_inter.mpr ⟨heQ, heG⟩)⟩)
  have hKQ_split : (#KQ : ℝ) = (#KQ₀ : ℝ) + (#(KQ \ KQ₀) : ℝ) := by
    have hR : (#(KQ \ KQ₀) : ℝ) + (#KQ₀ : ℝ) = (#KQ : ℝ) := by
      exact_mod_cast card_sdiff_add_card_eq_card hKQ₀_sub
    linarith
  have hKQ_ge : δ' * (1 - η) * (#KG : ℝ) ≤ (#KQ : ℝ) := calc
    δ' * (1 - η) * (#KG : ℝ) = δ' * ((1 - η) * (#KG : ℝ)) := by ring
    _ ≤ δ' * (#KG' : ℝ) := mul_le_mul_of_nonneg_left hKG' (hδ0.trans hδ)
    _ ≤ (#KQ : ℝ) := hge
  have hKQ₀_ge : δ * (#KG : ℝ) ≤ (#KQ₀ : ℝ) := by
    have := mul_le_mul_of_nonneg_right hcond1 hKposR.le; linarith
  have hKQ_posR : (0 : ℝ) < (#KQ : ℝ) := Nat.cast_pos.mpr hpos
  have hKQ₀_posR : (0 : ℝ) < (#KQ₀ : ℝ) :=
    pos_of_symmDiff_params hKposR (by linarith) hδ0 hδ hδ'1 hη0 hcond2 hΔ_le (by linarith) hKQ₀_ge
  have hregQ₀ := hreg Q₀ (fun _ ↦ inter_subset_right) (by exact_mod_cast hKQ₀_posR) hKQ₀_ge
  have hH_split : (#(H ∩ KQ) : ℝ) = (#(H ∩ KQ₀) : ℝ) + (#(H ∩ (KQ \ KQ₀)) : ℝ) := by
    have hsdiff : H ∩ (KQ \ KQ₀) = (H ∩ KQ) \ (H ∩ KQ₀) := by
      ext e; simp only [mem_inter, mem_sdiff]; tauto
    have hR : (#(H ∩ (KQ \ KQ₀)) : ℝ) + (#(H ∩ KQ₀) : ℝ) = (#(H ∩ KQ) : ℝ) := by
      exact_mod_cast
        (by rw [hsdiff, card_sdiff_add_card_eq_card (inter_subset_inter_left hKQ₀_sub)])
    linarith
  have hΔH_abs : |(#(H ∩ (KQ \ KQ₀)) : ℝ) - d * (#(KQ \ KQ₀) : ℝ)| ≤ (#(KQ \ KQ₀) : ℝ) := by
    have hle : (#(H ∩ (KQ \ KQ₀)) : ℝ) ≤ (#(KQ \ KQ₀) : ℝ) := by
      exact_mod_cast card_le_card inter_subset_right
    have h0 : (0 : ℝ) ≤ (#(H ∩ (KQ \ KQ₀)) : ℝ) := Nat.cast_nonneg _
    have hΔ0 : (0 : ℝ) ≤ (#(KQ \ KQ₀) : ℝ) := Nat.cast_nonneg _
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hQ₀_abs : |(#(H ∩ KQ₀) : ℝ) - d * (#KQ₀ : ℝ)| ≤ δ * (#KQ₀ : ℝ) := by
    rw [tupleRelativeDensity_def, abs_div_sub_le_iff hKQ₀_posR] at hregQ₀; exact hregQ₀
  have hΔ_bound : (#(KQ \ KQ₀) : ℝ) ≤ (δ' - δ) * (#KQ : ℝ) := calc
    (#(KQ \ KQ₀) : ℝ) ≤ η * (#KG : ℝ) := hΔ_le
    _ ≤ ((δ' - δ) * δ' * (1 - η)) * (#KG : ℝ) := mul_le_mul_of_nonneg_right hcond2 hKposR.le
    _ = (δ' - δ) * (δ' * (1 - η) * (#KG : ℝ)) := by ring
    _ ≤ (δ' - δ) * (#KQ : ℝ) := mul_le_mul_of_nonneg_left hKQ_ge (by linarith)
  rw [tupleRelativeDensity_def, abs_div_sub_le_iff hKQ_posR]
  have hKQ₀_le : (#KQ₀ : ℝ) ≤ (#KQ : ℝ) := by exact_mod_cast card_le_card hKQ₀_sub
  calc |(#(H ∩ KQ) : ℝ) - d * (#KQ : ℝ)|
      ≤ |(#(H ∩ KQ₀) : ℝ) - d * (#KQ₀ : ℝ)| +
          |(#(H ∩ (KQ \ KQ₀)) : ℝ) - d * (#(KQ \ KQ₀) : ℝ)| := by
        rw [show (#(H ∩ KQ) : ℝ) - d * (#KQ : ℝ) = ((#(H ∩ KQ₀) : ℝ) - d * (#KQ₀ : ℝ)) +
          ((#(H ∩ (KQ \ KQ₀)) : ℝ) - d * (#(KQ \ KQ₀) : ℝ)) by rw [hH_split, hKQ_split]; ring]
        exact abs_add_le _ _
    _ ≤ δ * (#KQ₀ : ℝ) + (#(KQ \ KQ₀) : ℝ) := add_le_add hQ₀_abs hΔH_abs
    _ ≤ δ * (#KQ : ℝ) + (δ' - δ) * (#KQ : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hKQ₀_le hδ0) hΔ_bound
    _ = δ' * (#KQ : ℝ) := by ring

/-- **Simultaneous symmetric-difference stability** in both `H` and `G`: combines
`IsPolyadicRegular.of_symmDiff_left` and `IsPolyadicRegular.of_symmDiff_right`. -/
theorem IsPolyadicRegular.of_symmDiff {S : Finset V} {j r : ℕ} {δ δ₁ δ₂ d η₁ η₂ : ℝ}
    {H H' G G' : Finset (Finset V)} (hreg : IsPolyadicRegular S j δ d r H G)
    (hdiffH : (#((symmDiff H H') ∩ supportedCliques S (j - 1) j G) : ℝ) ≤
      η₁ * (#(supportedCliques S (j - 1) j G) : ℝ))
    (hdiffG : (#(symmDiff (supportedCliques S (j - 1) j G)
        (supportedCliques S (j - 1) j G')) : ℝ) ≤
      η₂ * (#(supportedCliques S (j - 1) j G) : ℝ))
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hδ0 : 0 ≤ δ) (hδ₁ : δ ≤ δ₁) (hδ₂ : δ₁ ≤ δ₂)
    (hη₂ : 0 ≤ η₂) (hboundH : η₁ ≤ (δ₁ - δ) * δ₁)
    (hcond1 : δ₁ + η₂ ≤ δ₂ * (1 - η₂)) (hcond2 : η₂ ≤ (δ₂ - δ₁) * δ₂ * (1 - η₂)) :
    IsPolyadicRegular S j δ₂ d r H' G' :=
  (hreg.of_symmDiff_left hdiffH hδ₁ hboundH).of_symmDiff_right hdiffG hd0 hd1
    (hδ0.trans hδ₁) hδ₂ hη₂ hcond1 hcond2

end RegularityCalculus

/-! ### Probabilistic Weighted Hypergraph Slicing Lemma -/

section ProbabilisticSlicing

variable {V : Type*} [DecidableEq V]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α}
    {t : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := sum_nonneg fun x _ ↦ hf x
    linarith

private lemma log_union_bound_lt_one {a u : ℝ} {P : ℕ} (ha : 0 < a)
    (h : Real.log a + (P : ℝ) * Real.log 2 < u) : a * (2 : ℝ) ^ P * Real.exp (-u) < 1 := by
  have hpow : (2 : ℝ) ^ P = Real.exp ((P : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  calc a * (2 : ℝ) ^ P * Real.exp (-u)
      = Real.exp (Real.log a) * Real.exp ((P : ℝ) * Real.log 2) * Real.exp (-u) := by
        rw [Real.exp_log ha, hpow]
    _ = Real.exp (Real.log a + (P : ℝ) * Real.log 2 - u) := by
        rw [← Real.exp_add, ← Real.exp_add, sub_eq_add_neg]
    _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

private lemma card_subtype_filter_eq {α : Type*} [DecidableEq α] {K A : Finset α} (hAK : A ⊆ K) :
    #(univ.filter fun e : K ↦ e.1 ∈ A) = #A :=
  card_bij (fun e _ ↦ e.1) (fun _ h ↦ (mem_filter.mp h).2) (fun _ _ _ _ h ↦ Subtype.ext h)
    fun e he ↦ ⟨⟨e, hAK he⟩, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩

private lemma exists_pos_notMem_of_sum_lt {Ω : Type*} [Fintype Ω] {W : Ω → ℝ} {B : Finset Ω}
    (hsum : (∑ ω : Ω, W ω) = 1) (hB : (∑ ω ∈ B, W ω) < 1) : ∃ ω : Ω, 0 < W ω ∧ ω ∉ B := by
  classical
  have hcomp : 0 < ∑ ω ∈ univ \ B, W ω := by
    have := sum_sdiff (subset_univ B) (f := W); linarith
  by_contra hall; push Not at hall
  have hle0 : (∑ ω ∈ univ \ B, W ω) ≤ 0 := sum_nonpos fun ω hω ↦ by
    rcases mem_sdiff.mp hω with ⟨_, hnot⟩
    by_contra hpos; push Not at hpos; exact hnot (hall ω hpos)
  linarith

/-- **Probabilistic Weighted Hypergraph Slicing Lemma**: if `H` is `(ε, d, 1)`-regular
with respect to `G` (`0 < ε ≤ 1`), weights `p : Fin s → ℝ` satisfy `0 ≤ p i` and `∑ i, p i ≤ 1`,
and `log (2 * (s + 1)) + #G * log 2 < (3 / 2) * ε ^ 3 * #K_j(G)`, then `H ∩ K_j(G)` admits a
partition `H_part : Fin (s + 1) → Finset (Finset V)` into pairwise disjoint pieces such that
`H_part i.succ` is `(3 * ε, p i * d, 1)`-regular for every `i : Fin s` and `H_part 0` is
`(3 * ε, (1 - ∑ i, p i) * d, 1)`-regular with respect to `G`. -/
theorem exists_weighted_regular_slicing {S : Finset V} {j s : ℕ} {ε d : ℝ}
    {H G : Finset (Finset V)} {p : Fin s → ℝ}
    (hreg : IsPolyadicRegular S j ε d 1 H G)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hp0 : ∀ i, 0 ≤ p i) (hpsum : (∑ i : Fin s, p i) ≤ 1)
    (hcard : Real.log (2 * ((s : ℝ) + 1)) + (#G : ℝ) * Real.log 2 <
      (3 / 2 : ℝ) * ε ^ 3 * (#(supportedCliques S (j - 1) j G) : ℝ)) :
    ∃ H_part : Fin (s + 1) → Finset (Finset V),
      (Pairwise fun a b ↦ Disjoint (H_part a) (H_part b)) ∧
      univ.biUnion H_part = H ∩ supportedCliques S (j - 1) j G ∧
      (∀ i : Fin s, IsPolyadicRegular S j (3 * ε) (p i * d) 1 (H_part i.succ) G) ∧
      IsPolyadicRegular S j (3 * ε) ((1 - ∑ i : Fin s, p i) * d) 1 (H_part 0) G := by
  classical
  set K := supportedCliques S (j - 1) j G
  let q : Fin (s + 1) → ℝ := Fin.cons (1 - ∑ i : Fin s, p i) p
  have hq0 : ∀ c : Fin (s + 1), 0 ≤ q c :=
    Fin.cases (by simp only [q, Fin.cons_zero]; linarith) (fun i ↦ by simpa [q] using hp0 i)
  have hq_sum : (∑ c : Fin (s + 1), q c) = 1 := by rw [Fin.sum_univ_succ]; simp [q]
  have hq1 : ∀ c : Fin (s + 1), q c ≤ 1 := fun c ↦
    (single_le_sum (fun x _ ↦ hq0 x) (mem_univ c)).trans_eq hq_sum
  let μ : K → Fin (s + 2) → ℝ := fun e ↦
    Fin.lastCases (if e.1 ∈ H then 0 else 1) (fun c ↦ if e.1 ∈ H then q c else 0)
  have hμ_last : ∀ e : K, μ e (Fin.last (s + 1)) = if e.1 ∈ H then 0 else 1 := fun _ ↦
    Fin.lastCases_last
  have hμ_cast : ∀ (e : K) (c : Fin (s + 1)), μ e c.castSucc = if e.1 ∈ H then q c else 0 :=
    fun _ c ↦ Fin.lastCases_castSucc c
  have hμ0 : ∀ e a, 0 ≤ μ e a := fun e a ↦
    Fin.lastCases (by rw [hμ_last]; split_ifs <;> norm_num)
      (fun c ↦ by rw [hμ_cast]; by_cases h : e.1 ∈ H <;> simp [h, hq0 c]) a
  have hμ1 : ∀ e : K, (∑ a : Fin (s + 2), μ e a) = 1 := fun e ↦ by
    rw [Fin.sum_univ_castSucc, hμ_last]; simp_rw [hμ_cast]
    by_cases he : e.1 ∈ H <;> simp [he, hq_sum]
  let W : (K → Fin (s + 2)) → ℝ := fun ψ ↦ ∏ e : K, μ e (ψ e)
  have hW_sum : (∑ ψ : K → Fin (s + 2), W ψ) = 1 := by
    rw [← Fintype.prod_sum]; exact prod_eq_one fun e _ ↦ hμ1 e
  have hW0 : ∀ ψ, 0 ≤ W ψ := fun ψ ↦ prod_nonneg fun e _ ↦ hμ0 e (ψ e)
  let badQ (c : Fin (s + 1)) (Q : Finset (Finset V)) : Finset (K → Fin (s + 2)) :=
    let SQ : Finset K := univ.filter fun e ↦ e.1 ∈ supportedCliques S (j - 1) j Q
    if 3 * ε * (#K : ℝ) ≤ (#SQ : ℝ) then
      univ.filter fun ψ ↦ ε * (#SQ : ℝ) ≤
        |∑ e ∈ SQ, ((if ψ e = c.castSucc then (1 : ℝ) else 0) - (if e.1 ∈ H then q c else 0))|
    else ∅
  let allBad : Finset (K → Fin (s + 2)) :=
    (univ : Finset (Fin (s + 1))).biUnion fun c ↦ G.powerset.biUnion fun Q ↦ badQ c Q
  have hbad_lt : (∑ ψ ∈ allBad, W ψ) < 1 := by
    have hterm : ∀ (c : Fin (s + 1)) (Q : Finset (Finset V)),
        (∑ ψ ∈ badQ c Q, W ψ) ≤ 2 * Real.exp (-((3 / 2 : ℝ) * ε ^ 3 * (#K : ℝ))) := fun c Q ↦ by
      simp only [badQ]
      set SQ : Finset K := univ.filter fun e ↦ e.1 ∈ supportedCliques S (j - 1) j Q
      split_ifs with hbig
      · have htail := prod_hoeffding_tail μ hμ0 hμ1 (fun _ a ↦ a = c.castSucc) SQ hε0 hε1
        dsimp only at htail
        have hp_eq : ∀ e : K,
            (∑ a ∈ univ.filter (fun a : Fin (s + 2) ↦ a = c.castSucc), μ e a) =
              if e.1 ∈ H then q c else 0 := fun e ↦ by simp [filter_eq', hμ_cast]
        simp_rw [hp_eq] at htail
        refine htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
        have := mul_le_mul_of_nonneg_left hbig (sq_nonneg ε); linarith
      · rw [sum_empty]; positivity
    calc (∑ ψ ∈ allBad, W ψ)
        ≤ ∑ c : Fin (s + 1), ∑ Q ∈ G.powerset, ∑ ψ ∈ badQ c Q, W ψ :=
          (sum_biUnion_le_of_nonneg hW0).trans (sum_le_sum fun _ _ ↦ sum_biUnion_le_of_nonneg hW0)
      _ ≤ ∑ _c : Fin (s + 1), ∑ _Q ∈ G.powerset,
            2 * Real.exp (-((3 / 2 : ℝ) * ε ^ 3 * (#K : ℝ))) :=
          sum_le_sum fun c _ ↦ sum_le_sum fun Q _ ↦ hterm c Q
      _ = (2 * ((s : ℝ) + 1)) * (2 : ℝ) ^ #G *
            Real.exp (-((3 / 2 : ℝ) * ε ^ 3 * (#K : ℝ))) := by
          simp only [sum_const, card_univ, Fintype.card_fin, card_powerset, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]; ring
      _ < 1 := log_union_bound_lt_one (by positivity) hcard
  obtain ⟨ψ, hWpos, hψ_good⟩ := exists_pos_notMem_of_sum_lt hW_sum hbad_lt
  have hμ_pos : ∀ e : K, 0 < μ e (ψ e) := fun e ↦ by
    by_contra hle; push Not at hle
    have : W ψ = 0 := prod_eq_zero (mem_univ e) (le_antisymm hle (hμ0 e (ψ e)))
    linarith
  have hsupp : ∀ e : K, e.1 ∈ H ↔ ψ e ≠ Fin.last (s + 1) := fun e ↦
    ⟨fun heH hlast ↦ by have hp := hμ_pos e; rw [hlast, hμ_last] at hp; simp [heH] at hp,
     fun hne ↦ by
      by_contra hnotH; obtain ⟨c, hc⟩ := Fin.exists_castSucc_eq.mpr hne
      have hp := hμ_pos e; rw [← hc, hμ_cast] at hp; simp [hnotH] at hp⟩
  let H_part : Fin (s + 1) → Finset (Finset V) := fun c ↦
    K.filter fun e ↦ ∃ he : e ∈ K, ψ ⟨e, he⟩ = c.castSucc
  have hdisj : Pairwise fun a b ↦ Disjoint (H_part a) (H_part b) := fun a b hab ↦
    Finset.disjoint_left.mpr fun e ha hb ↦ by
      rcases (mem_filter.mp ha).2 with ⟨_, hpa⟩; rcases (mem_filter.mp hb).2 with ⟨_, hpb⟩
      exact hab (Fin.castSucc_injective _ (hpa.symm.trans hpb))
  have hunion : univ.biUnion H_part = H ∩ K := by
    ext e; simp only [mem_biUnion, mem_univ, true_and, mem_inter, H_part, mem_filter]
    refine ⟨fun ⟨c, heK, _, hψc⟩ ↦ ⟨(hsupp ⟨e, heK⟩).mpr (hψc ▸ Fin.castSucc_ne_last c), heK⟩,
      fun ⟨heH, heK⟩ ↦ ?_⟩
    obtain ⟨c, hc⟩ := Fin.exists_castSucc_eq.mpr ((hsupp ⟨e, heK⟩).mp heH)
    exact ⟨c, heK, heK, hc.symm⟩
  have hreg_all : ∀ c : Fin (s + 1), IsPolyadicRegular S j (3 * ε) (q c * d) 1 (H_part c) G := by
    intro c; rw [isPolyadicRegular_one_iff]; intro Q hQ hpos hbig
    set KQ := supportedCliques S (j - 1) j Q
    set SQ : Finset K := univ.filter fun e ↦ e.1 ∈ KQ
    have hKQ_sub : KQ ⊆ K := supportedCliques_mono hQ
    have hcardSQ : #SQ = #KQ := card_subtype_filter_eq hKQ_sub
    have hnot_bad : ψ ∉ badQ c Q := fun h ↦
      hψ_good (mem_biUnion.mpr ⟨c, mem_univ c, mem_biUnion.mpr ⟨Q, mem_powerset.mpr hQ, h⟩⟩)
    have hbigSQ : 3 * ε * (#K : ℝ) ≤ (#SQ : ℝ) := by rwa [hcardSQ]
    dsimp only [badQ] at hnot_bad
    rw [show (univ.filter fun e : K ↦ e.1 ∈ KQ) = SQ from rfl] at hnot_bad
    simp only [hbigSQ, ite_true, mem_filter, mem_univ, true_and, not_le] at hnot_bad
    have hcount_part : (∑ e ∈ SQ, if ψ e = c.castSucc then (1 : ℝ) else 0) =
        (#(H_part c ∩ KQ) : ℝ) := by
      rw [sum_boole, ← card_subtype_filter_eq (inter_subset_right.trans hKQ_sub)]
      congr 2; ext e; simp [SQ, H_part, and_comm]
    have hcount_H : (∑ e ∈ SQ, if e.1 ∈ H then q c else 0) = q c * (#(H ∩ KQ) : ℝ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm,
        ← card_subtype_filter_eq (inter_subset_right.trans hKQ_sub)]
      congr 3; ext e; simp [SQ, and_comm]
    rw [sum_sub_distrib, hcount_part, hcount_H, hcardSQ] at hnot_bad
    have hposR : (0 : ℝ) < (#KQ : ℝ) := Nat.cast_pos.mpr hpos
    have hdev_part : |relativeDensity S j (H_part c) Q - q c * relativeDensity S j H Q| ≤ ε := by
      rw [relativeDensity_def, relativeDensity_def, ← mul_div_assoc, ← sub_div, abs_div,
        abs_of_pos hposR, div_le_iff₀ hposR]; exact hnot_bad.le
    have hdev_H : |relativeDensity S j H Q - d| ≤ ε :=
      isPolyadicRegular_one_iff.mp hreg Q hQ hpos <|
        (mul_le_mul_of_nonneg_right (by linarith : ε ≤ 3 * ε) (Nat.cast_nonneg _)).trans hbig
    have hmul : |q c * relativeDensity S j H Q - q c * d| ≤ ε := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (hq0 c)]
      nlinarith [hq1 c, abs_nonneg (relativeDensity S j H Q - d)]
    linarith [abs_sub_le (relativeDensity S j (H_part c) Q) (q c * relativeDensity S j H Q)
      (q c * d)]
  exact ⟨H_part, hdisj, hunion, fun i ↦ by simpa [q] using hreg_all i.succ,
    by simpa [q] using hreg_all 0⟩

/-- **Equal-weight Hypergraph Slicing Lemma**: under the same logarithmic clique-count bound,
`H ∩ K_j(G)` partitions into `L ≥ 1` pairwise disjoint `(3 * ε, d / L, 1)`-regular pieces. -/
theorem exists_equal_regular_slicing {S : Finset V} {j L : ℕ} {ε d : ℝ}
    {H G : Finset (Finset V)} (hL : 1 ≤ L)
    (hreg : IsPolyadicRegular S j ε d 1 H G)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hcard : Real.log (2 * (L : ℝ)) + (#G : ℝ) * Real.log 2 <
      (3 / 2 : ℝ) * ε ^ 3 * (#(supportedCliques S (j - 1) j G) : ℝ)) :
    ∃ H_part : Fin L → Finset (Finset V),
      (Pairwise fun a b ↦ Disjoint (H_part a) (H_part b)) ∧
      univ.biUnion H_part = H ∩ supportedCliques S (j - 1) j G ∧
      ∀ i : Fin L, IsPolyadicRegular S j (3 * ε) (d / (L : ℝ)) 1 (H_part i) G := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLs : L - 1 + 1 = L := by omega
  have hLcast : ((L - 1 : ℕ) : ℝ) + 1 = (L : ℝ) := by exact_mod_cast hLs
  let p : Fin (L - 1) → ℝ := fun _ ↦ 1 / (L : ℝ)
  have hpsum_eq : (∑ i : Fin (L - 1), p i) = ((L - 1 : ℕ) : ℝ) / (L : ℝ) := by
    simp [p, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hpsum_le : (∑ i : Fin (L - 1), p i) ≤ 1 := by
    rw [hpsum_eq, div_le_one hLpos]; exact_mod_cast Nat.sub_le L 1
  have hrem : 1 - ∑ i : Fin (L - 1), p i = 1 / (L : ℝ) := by
    rw [hpsum_eq, show ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 by linarith]
    field_simp [hLpos.ne']; ring
  obtain ⟨P, hdisj, hunion, hsucc, hzero⟩ :=
    exists_weighted_regular_slicing hreg hε0 hε1 (p := p) (fun _ ↦ by positivity) hpsum_le
      (by rwa [hLcast])
  let e : Fin L ≃ Fin (L - 1 + 1) := finCongr hLs.symm
  refine ⟨fun i ↦ P (e i), fun a b hab ↦ hdisj (e.injective.ne hab), ?_, fun i ↦ ?_⟩
  · rw [← hunion]; ext x; simp only [mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨e a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨e.symm a, by simpa using ha⟩⟩
  · dsimp only
    rcases Fin.eq_zero_or_eq_succ (e i) with h0 | ⟨k, hk⟩
    · rw [h0]; rwa [hrem, one_div_mul_eq_div] at hzero
    · rw [hk]; have hsk := hsucc k; dsimp only [p] at hsk; rwa [one_div_mul_eq_div] at hsk

end ProbabilisticSlicing

/-! ### Concrete witnesses and sharpness counterexamples -/

section WitnessesAndSharpness

/-- Positive witness for regularity calculus on `Fin 4`: complement and density shift applied to
`isPolyadicRegular_complete_fin4` yield `(3 / 4, 1 / 4, 1)`-regularity. -/
theorem isPolyadicRegular_calculus_fin4 :
    IsPolyadicRegular (univ : Finset (Fin 4)) 3 (3 / 4) (1 / 4) 1
      (supportedCliques (univ : Finset (Fin 4)) 2 3 ((univ : Finset (Fin 4)).powersetCard 2) \
        (univ : Finset (Fin 4)).powersetCard 3)
      ((univ : Finset (Fin 4)).powersetCard 2) := by
  have hcompl := isPolyadicRegular_complete_fin4.compl
  rw [sub_self] at hcompl
  have hshift := hcompl.density_shift (η := 1 / 4) (d' := 1 / 4) (by norm_num) (by norm_num)
  norm_num at hshift; exact hshift

/-- Nontrivial positive witness for `exists_equal_regular_slicing` on `Fin 132` with `j = 3`,
`L = 2`, and `ε = 1 / 4` (`3 * ε = 3 / 4 < 1`): the complete `3`-uniform hypergraph admits a
disjoint partition into two `(3 / 4, 1 / 2, 1)`-regular subhypergraphs. -/
theorem exists_equal_regular_slicing_fin132 :
    ∃ H_part : Fin 2 → Finset (Finset (Fin 132)),
      (Pairwise fun a b ↦ Disjoint (H_part a) (H_part b)) ∧
      univ.biUnion H_part = (univ : Finset (Fin 132)).powersetCard 3 ∧
      ∀ i : Fin 2, IsPolyadicRegular (univ : Finset (Fin 132)) 3 (3 / 4) (1 / 2) 1
        (H_part i) ((univ : Finset (Fin 132)).powersetCard 2) := by
  set S : Finset (Fin 132) := univ
  set G : Finset (Finset (Fin 132)) := S.powersetCard 2
  set H : Finset (Finset (Fin 132)) := S.powersetCard 3
  have hKeq : supportedCliques S 2 3 G = H := supportedCliques_powersetCard S 2 3
  have hreg : IsPolyadicRegular S 3 (1 / 4) 1 1 H G :=
    hKeq ▸ isPolyadicRegular_supportedCliques (by norm_num) G
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog4 : Real.log (2 * ((2 : ℕ) : ℝ)) ≤ 2 := by
    rw [show (2 : ℝ) * ((2 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith
  have hcard : Real.log (2 * ((2 : ℕ) : ℝ)) + (#G : ℝ) * Real.log 2 <
      (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ 3 * (#(supportedCliques S 2 3 G) : ℝ) := by
    have h2 : (132 : ℕ).choose 2 = 8646 := by rw [Nat.choose_two_right]
    have h3 : (132 : ℕ).choose 3 = 374660 := by
      have hstep := Nat.choose_succ_right_eq 132 2
      rw [h2] at hstep; norm_num at hstep; omega
    have hc2 : (#G : ℝ) = 8646 := by
      simp only [G, card_powersetCard, S, card_univ, Fintype.card_fin, h2]; norm_num
    have hc3 : (#(supportedCliques S 2 3 G) : ℝ) = 374660 := by
      rw [hKeq]; simp only [H, card_powersetCard, S, card_univ, Fintype.card_fin, h3]; norm_num
    calc Real.log (2 * ((2 : ℕ) : ℝ)) + (#G : ℝ) * Real.log 2
        ≤ 2 + 8646 * 1 := by rw [hc2]; linarith
      _ < (3 / 2 : ℝ) * (1 / 4 : ℝ) ^ 3 * (#(supportedCliques S 2 3 G) : ℝ) := by
          rw [hc3]; norm_num
  obtain ⟨H_part, hdisj, hunion, hreg_part⟩ :=
    exists_equal_regular_slicing (j := 3) (L := 2) (by omega) hreg (by norm_num) (by norm_num) hcard
  refine ⟨H_part, hdisj, by rwa [hKeq, inter_self] at hunion, fun i ↦ ?_⟩
  have hi := hreg_part i; norm_num at hi; exact hi

/-- **Sharpness of the base-to-clique ratio in hypergraph slicing**: for every `m ≥ 1` and
every `ε` with `0 < ε < 1 / 6`, `m` vertex-disjoint triangles on `Fin (3 * m)` yield `G, H` with
`#K_3(G) = m` (arbitrarily large), `#G = 3 * m`, and `(ε, 1, 1)`-regular `H`, yet `H ∩ K_3(G)`
admits no partition into `2` disjoint `(3 * ε, 1 / 2, 1)`-regular pieces. Thus `#G` cannot be
unbounded relative to `#K_j(G)`. -/
theorem not_exists_equal_regular_slicing_disjoint_triangles {m : ℕ} (hm : 1 ≤ m) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < 1 / 6) :
    ∃ G H : Finset (Finset (Fin (3 * m))),
      #(supportedCliques (univ : Finset (Fin (3 * m))) 2 3 G) = m ∧
      #G = 3 * m ∧
      IsPolyadicRegular (univ : Finset (Fin (3 * m))) 3 ε 1 1 H G ∧
      ¬ ∃ H_part : Fin 2 → Finset (Finset (Fin (3 * m))),
          (Pairwise fun a b ↦ Disjoint (H_part a) (H_part b)) ∧
          univ.biUnion H_part = H ∩ supportedCliques (univ : Finset (Fin (3 * m))) 2 3 G ∧
          ∀ i : Fin 2, IsPolyadicRegular (univ : Finset (Fin (3 * m))) 3 (3 * ε) (1 / 2) 1
            (H_part i) G := by
  set U : Finset (Fin (3 * m)) := univ
  let tri : Fin m → Finset (Fin (3 * m)) := fun k ↦
    {⟨3 * k.1, by omega⟩, ⟨3 * k.1 + 1, by omega⟩, ⟨3 * k.1 + 2, by omega⟩}
  have htri_mem : ∀ (k : Fin m) (v : Fin (3 * m)), v ∈ tri k ↔ v.1 / 3 = k.1 := fun k v ↦ by
    simp only [tri, mem_insert, mem_singleton, Fin.ext_iff]; omega
  have htri_card : ∀ k : Fin m, #(tri k) = 3 := fun k ↦ by simp [tri, Fin.ext_iff]
  have htri_disj : Pairwise fun k₁ k₂ : Fin m ↦ Disjoint (tri k₁) (tri k₂) := fun k₁ k₂ hne ↦
    Finset.disjoint_left.mpr fun v h1 h2 ↦
      hne (Fin.ext (((htri_mem k₁ v).mp h1).symm.trans ((htri_mem k₂ v).mp h2)))
  have htri_inj : Function.Injective tri := fun k₁ k₂ hEq ↦ by
    have hmem : (⟨3 * k₁.1, by omega⟩ : Fin (3 * m)) ∈ tri k₂ :=
      hEq ▸ (htri_mem k₁ _).mpr (by dsimp only; omega)
    have hdiv := (htri_mem k₂ _).mp hmem; dsimp only at hdiv
    exact Fin.ext (by omega)
  let G : Finset (Finset (Fin (3 * m))) := (univ : Finset (Fin m)).biUnion fun k ↦
    (tri k).powersetCard 2
  have hG_disj : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      fun k ↦ (tri k).powersetCard 2 := fun k₁ _ k₂ _ hne ↦
    Finset.disjoint_left.mpr fun e h1 h2 ↦ by
      obtain ⟨v, hv⟩ := card_pos.mp (by rw [(mem_powersetCard.mp h1).2]; omega : 0 < #e)
      exact Finset.disjoint_left.mp (htri_disj hne)
        ((mem_powersetCard.mp h1).1 hv) ((mem_powersetCard.mp h2).1 hv)
  have hcardG : #G = 3 * m := by
    rw [card_biUnion hG_disj]
    have hterm : ∀ k : Fin m, #((tri k).powersetCard 2) = 3 := fun k ↦ by
      rw [card_powersetCard, htri_card k]; decide
    simp only [hterm, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hK_eq : supportedCliques U 2 3 G = univ.image tri := by
    ext M
    simp only [U, mem_supportedCliques, mem_powersetCard, subset_univ, true_and, mem_image,
      mem_univ]
    refine ⟨fun ⟨hM3, hMG⟩ ↦ ?_, fun ⟨k, hk⟩ ↦
      hk ▸ ⟨htri_card k, fun e he ↦ mem_biUnion.mpr ⟨k, mem_univ k, he⟩⟩⟩
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < #M)
    let k : Fin m := ⟨v.1 / 3, by omega⟩
    refine ⟨k, (eq_of_subset_of_card_le (fun u hu ↦ ?_) (by rw [htri_card, hM3])).symm⟩
    by_cases huv : u = v
    · subst huv; exact (htri_mem k u).mpr rfl
    · have hpair : ({u, v} : Finset (Fin (3 * m))) ∈ G :=
        hMG (mem_powersetCard.mpr ⟨insert_subset hu (singleton_subset_iff.mpr hv), card_pair huv⟩)
      rcases mem_biUnion.mp hpair with ⟨k', _, hk'⟩
      have hkk' : k' = k :=
        Fin.ext ((htri_mem k' v).mp ((mem_powersetCard.mp hk').1 (by simp))).symm
      exact hkk' ▸ (mem_powersetCard.mp hk').1 (by simp)
  have hcardK : #(supportedCliques U 2 3 G) = m := by
    rw [hK_eq, card_image_of_injective _ htri_inj, card_univ, Fintype.card_fin]
  refine ⟨G, supportedCliques U 2 3 G, hcardK, hcardG, isPolyadicRegular_supportedCliques hε0.le G,
    ?_⟩
  rintro ⟨H_part, hdisj, hunion, hreg_part⟩
  rw [inter_self] at hunion
  have hsum_card : #(H_part 0) + #(H_part 1) = m := by
    have hbi : univ.biUnion H_part = H_part 0 ∪ H_part 1 := by ext e; simp [Fin.exists_fin_two]
    rw [hbi] at hunion
    have hcu := congr_arg Finset.card hunion
    rwa [card_union_of_disjoint (hdisj (by decide : (0 : Fin 2) ≠ 1)), hcardK] at hcu
  obtain ⟨i, hi_big⟩ : ∃ i : Fin 2, (m : ℝ) / 2 ≤ (#(H_part i) : ℝ) := by
    by_cases h0 : (m : ℝ) / 2 ≤ (#(H_part 0) : ℝ)
    · exact ⟨0, h0⟩
    · have hsumR : (#(H_part 0) : ℝ) + (#(H_part 1) : ℝ) = (m : ℝ) := by exact_mod_cast hsum_card
      exact ⟨1, by linarith⟩
  have hHi_sub : H_part i ⊆ univ.image tri := fun t ht ↦ by
    rw [← hK_eq, ← hunion]; exact mem_biUnion.mpr ⟨i, mem_univ i, ht⟩
  let Q : Finset (Finset (Fin (3 * m))) := (H_part i).biUnion fun t ↦ t.powersetCard 2
  have hQ_sub : Q ⊆ G := biUnion_subset.mpr fun t ht ↦ by
    rcases mem_image.mp (hHi_sub ht) with ⟨k, _, rfl⟩
    exact subset_biUnion_of_mem (fun k ↦ (tri k).powersetCard 2) (mem_univ k)
  have hKQ_eq : supportedCliques U 2 3 Q = H_part i := by
    ext M; refine ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩
    · rcases mem_image.mp (hK_eq ▸ supportedCliques_mono hQ_sub hM) with ⟨k, _, rfl⟩
      have he2 : ({⟨3 * k.1, by omega⟩, ⟨3 * k.1 + 1, by omega⟩} : Finset (Fin (3 * m))) ∈
          (tri k).powersetCard 2 := by
        refine mem_powersetCard.mpr ⟨fun v hv ↦ ?_, card_pair (by simp [Fin.ext_iff])⟩
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl <;> exact (htri_mem k _).mpr (by dsimp only; omega)
      rcases mem_biUnion.mp ((mem_supportedCliques.mp hM).2 he2) with ⟨t, ht, het⟩
      rcases mem_image.mp (hHi_sub ht) with ⟨k', _, rfl⟩
      have hv := (htri_mem k' ⟨3 * k.1, by omega⟩).mp
        ((mem_powersetCard.mp het).1 (mem_insert_self _ _))
      dsimp only at hv
      have hkk' : k = k' := Fin.ext (by omega)
      rwa [hkk']
    · rcases mem_image.mp (hHi_sub hM) with ⟨k, _, rfl⟩
      exact mem_supportedCliques.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, htri_card k⟩,
        fun e he ↦ mem_biUnion.mpr ⟨tri k, hM, he⟩⟩
  have hQpos : 0 < #(supportedCliques U 2 3 Q) := by
    rw [hKQ_eq]
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    exact_mod_cast (show (0 : ℝ) < (#(H_part i) : ℝ) by linarith)
  have hQbig : (3 * ε) * (#(supportedCliques U 2 3 G) : ℝ) ≤ (#(supportedCliques U 2 3 Q) : ℝ) := by
    rw [hcardK, hKQ_eq]; nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
  have hb := isPolyadicRegular_one_iff.mp (hreg_part i) Q hQ_sub hQpos hQbig
  rw [relativeDensity_def, hKQ_eq, inter_self,
    div_self (Nat.cast_pos.mpr (by rwa [← hKQ_eq])).ne'] at hb
  have : |(1 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
  rw [this] at hb; linarith

end WitnessesAndSharpness

end TauCeti
