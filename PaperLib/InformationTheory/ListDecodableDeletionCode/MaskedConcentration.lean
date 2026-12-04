module

public import PaperLib.InformationTheory.ListDecodableDeletionCode.WordBlockCoupling
public import PaperLib.Probability.Concentration.TalagrandCorollaries

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Masked Word-Pair LCS Certifiability and Lower-Tail Concentration

This module develops Talagrand certifiability and mean-centered exponential tail bounds for masked
longest common subsequence observables `maskedWordLcs mask` on uniform independent word pairs over
`Fin k`, subword expectation projection, and the diagonal-block lower-tail concentration inequality
for `wordLcsLen`.

## Main declarations

* `TauCeti.wordLcsLen_comp_equiv`: invariance of `wordLcsLen` under alphabet equivalences without
  `[DecidableEq]`.
* `TauCeti.uniformFinMeasure`, `TauCeti.uniformWordPairMeasure`, `TauCeti.maskedWordLcs`,
  `TauCeti.maskedWordLcsMean`, `TauCeti.subwordSlice`: uniform word-pair product measure, masked
  LCS, its finite expectation, and contiguous subword slicing.
* `TauCeti.maskedWordLcs_hamming_lipschitz`, `TauCeti.isCertifiable_maskedWordLcs`,
  `TauCeti.maskedWordLcs_mean_tails`: `1`-Hamming Lipschitz continuity, Talagrand certifiability,
  and two-sided mean-centered exponential tail bounds.
* `TauCeti.wordLcs_lower_tail_fin`: exponential lower-tail bound around `2 * m / √k` via diagonal
  square-block concatenation.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Alphabet Equivalence Invariance of `wordLcsLen` -/

section EquivInvariance

private lemma wordLcsLen_le_comp {α β : Type*} (f : α → β) {m n : ℕ}
    (u : Fin m → α) (v : Fin n → α) :
    wordLcsLen u v ≤ wordLcsLen (f ∘ u) (f ∘ v) := by
  rcases exists_mem_wordCommonSubseqs_length_eq u v with ⟨s, ⟨hsu, hsv⟩, hlen⟩
  have hmu : List.Sublist (s.map f) (List.ofFn (f ∘ u)) := by
    simpa [List.ofFn_comp'] using hsu.map f
  have hmv : List.Sublist (s.map f) (List.ofFn (f ∘ v)) := by
    simpa [List.ofFn_comp'] using hsv.map f
  simpa [hlen] using length_le_wordLcsLen_of_sublist hmu hmv

/-- `wordLcsLen` is invariant under post-composition with any equivalence `e : α ≃ β`. -/
theorem wordLcsLen_comp_equiv {α β : Type*} (e : α ≃ β) {m n : ℕ}
    (u : Fin m → α) (v : Fin n → α) :
    wordLcsLen (e ∘ u) (e ∘ v) = wordLcsLen u v := by
  refine le_antisymm ?_ (wordLcsLen_le_comp e u v)
  have h1 := wordLcsLen_le_comp e.symm (e ∘ u) (e ∘ v)
  have hu : e.symm ∘ (e ∘ u) = u := by ext i; simp
  have hv : e.symm ∘ (e ∘ v) = v := by ext j; simp
  rwa [hu, hv] at h1

end EquivInvariance

/-! ### Uniform Product Measure on Word Pairs and Masked LCS Certifiability -/

section MaskedLcsTalagrand

/-- Uniform probability measure `(k : ℝ≥0∞)⁻¹ • Measure.sum (fun x ↦ δ_x)` on `Fin k`. -/
noncomputable def uniformFinMeasure (k : ℕ) : Measure (Fin k) :=
  (k : ℝ≥0∞)⁻¹ • Measure.sum (fun x : Fin k ↦ Measure.dirac x)

/-- Definitional unfolding of `TauCeti.uniformFinMeasure`. -/
theorem uniformFinMeasure_def (k : ℕ) :
    uniformFinMeasure k = (k : ℝ≥0∞)⁻¹ • Measure.sum (fun x : Fin k ↦ Measure.dirac x) := by rfl

/-- Uniform product measure on pairs of length-`m` words encoded as `(Fin m ⊕ Fin m) → Fin k`. -/
noncomputable def uniformWordPairMeasure (m k : ℕ) : Measure (Fin m ⊕ Fin m → Fin k) :=
  Measure.pi fun _ : Fin m ⊕ Fin m ↦ uniformFinMeasure k

/-- Definitional unfolding of `TauCeti.uniformWordPairMeasure`. -/
theorem uniformWordPairMeasure_def (m k : ℕ) :
    uniformWordPairMeasure m k = Measure.pi fun _ : Fin m ⊕ Fin m ↦ uniformFinMeasure k := by rfl

private lemma isProbabilityMeasure_uniformFinMeasure {k : ℕ} (hk : 0 < k) :
    IsProbabilityMeasure (uniformFinMeasure k) := by
  refine ⟨?_⟩
  rw [uniformFinMeasure_def, smul_apply, Measure.sum_apply_of_countable, tsum_fintype]
  simp only [MeasurableSet.univ, Measure.dirac_apply', Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top k)

/-- For `0 < k`, `uniformWordPairMeasure m k` is a probability measure. -/
theorem isProbabilityMeasure_uniformWordPairMeasure (m : ℕ) {k : ℕ} (hk : 0 < k) :
    IsProbabilityMeasure (uniformWordPairMeasure m k) := by
  have := isProbabilityMeasure_uniformFinMeasure hk
  rw [uniformWordPairMeasure_def]
  infer_instance

/-- Real measure of `{ω | P ω}` under `uniformWordPairMeasure m k` as normalized cardinality. -/
theorem uniformWordPairMeasure_real_eq {m k : ℕ} (hk : 0 < k)
    (P : (Fin m ⊕ Fin m → Fin k) → Prop) [DecidablePred P] :
    (uniformWordPairMeasure m k).real {ω | P ω} =
      ((Finset.univ.filter P).card : ℝ) / (k : ℝ) ^ (2 * m) := by
  have := isProbabilityMeasure_uniformFinMeasure hk
  have hsing_1 : ∀ y : Fin k, uniformFinMeasure k {y} = (k : ℝ≥0∞)⁻¹ := fun y ↦ by
    rw [uniformFinMeasure_def, smul_apply, Measure.sum_apply_of_countable, tsum_fintype,
      Finset.sum_eq_single y]
    · simp [Measure.dirac_apply' _ (measurableSet_singleton y)]
    · intro x _ hxy
      simp [Measure.dirac_apply' _ (measurableSet_singleton y), hxy.symm]
    · intro h; exact absurd (Finset.mem_univ y) h
  have hsing : ∀ ω : Fin m ⊕ Fin m → Fin k,
      uniformWordPairMeasure m k {ω} = ((k : ℝ≥0∞)⁻¹) ^ (2 * m) := fun ω ↦ by
    rw [uniformWordPairMeasure_def,
      show ({ω} : Set (Fin m ⊕ Fin m → Fin k)) = Set.univ.pi (fun idx ↦ {ω idx}) by
        ext ω'; simp [funext_iff],
      Measure.pi_pi]
    simp only [hsing_1, Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      two_mul]
  let S : Finset (Fin m ⊕ Fin m → Fin k) := Finset.univ.filter P
  have hset : {ω | P ω} = ⋃ ω ∈ S, ({ω} : Set (Fin m ⊕ Fin m → Fin k)) := by
    ext ω; simp [S]
  have hmeas : uniformWordPairMeasure m k {ω | P ω} =
      (S.card : ℝ≥0∞) * ((k : ℝ≥0∞)⁻¹) ^ (2 * m) := by
    rw [hset, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun x _ ↦ measurableSet_singleton x)]
    simp [hsing]
  rw [Measure.real, hmeas, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv, inv_pow]

/-- Masked longest common subsequence length of the word pair `(ω ∘ Sum.inl, ω ∘ Sum.inr)`
restricted to matches allowed by `mask : Fin m → Fin m → Bool`. -/
def maskedWordLcs {m k : ℕ} (mask : Fin m → Fin m → Bool) (ω : Fin m ⊕ Fin m → Fin k) : ℕ :=
  gridLcsLen (fun i j ↦ mask i j && decide (ω (Sum.inl i) = ω (Sum.inr j)))

/-- Definitional unfolding of `TauCeti.maskedWordLcs`. -/
theorem maskedWordLcs_def {m k : ℕ} (mask : Fin m → Fin m → Bool)
    (ω : Fin m ⊕ Fin m → Fin k) :
    maskedWordLcs mask ω =
      gridLcsLen (fun i j ↦ mask i j && decide (ω (Sum.inl i) = ω (Sum.inr j))) := by rfl

/-- Under the all-`true` mask, `maskedWordLcs` equals `wordLcsLen` of the two half-words. -/
theorem maskedWordLcs_true_eq {m k : ℕ} (ω : Fin m ⊕ Fin m → Fin k) :
    maskedWordLcs (fun _ _ ↦ true) ω = wordLcsLen (ω ∘ Sum.inl) (ω ∘ Sum.inr) := by
  rw [maskedWordLcs_def, wordLcsLen_eq_gridLcsLen]
  congr 1

private lemma maskedWordLcs_le {m k : ℕ} (mask : Fin m → Fin m → Bool)
    (ω : Fin m ⊕ Fin m → Fin k) :
    maskedWordLcs mask ω ≤ m := by
  rcases le_gridLcsLen_iff.mp (le_refl (maskedWordLcs mask ω)) with ⟨f, _, hf, _, _⟩
  simpa using Fintype.card_le_of_injective f hf.injective

private lemma maskedWordLcs_sub_le_hammingDist {m k : ℕ} (mask : Fin m → Fin m → Bool)
    (ω ω' : Fin m ⊕ Fin m → Fin k) :
    maskedWordLcs mask ω ≤ maskedWordLcs mask ω' + hammingDist ω ω' := by
  set ℓ : ℕ := maskedWordLcs mask ω
  rcases le_gridLcsLen_iff.mp (le_refl ℓ) with ⟨f, g, hf, hg, hfg⟩
  let sameAt (t : Fin ℓ) : Prop :=
    ω (Sum.inl (f t)) = ω' (Sum.inl (f t)) ∧ ω (Sum.inr (g t)) = ω' (Sum.inr (g t))
  let G : Finset (Fin ℓ) := Finset.univ.filter sameAt
  let B : Finset (Fin ℓ) := Finset.univ.filter (fun t ↦ ¬ sameAt t)
  have hpart : G.card + B.card = ℓ := by
    simpa [G, B] using Finset.card_filter_add_card_filter_not (s := Finset.univ) sameAt
  have hG : G.card ≤ maskedWordLcs mask ω' := by
    rw [maskedWordLcs_def, le_gridLcsLen_iff]
    let emb := G.orderEmbOfFin rfl
    refine ⟨f ∘ emb, g ∘ emb, hf.comp emb.strictMono, hg.comp emb.strictMono, fun s ↦ ?_⟩
    have hmem : emb s ∈ G := G.orderEmbOfFin_mem rfl s
    rcases (Finset.mem_filter.mp hmem).2 with ⟨h1, h2⟩
    have hs := hfg (emb s)
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
    exact ⟨hs.1, h1.symm.trans (hs.2.trans h2)⟩
  have hB : B.card ≤ hammingDist ω ω' := by
    let D : Finset (Fin m ⊕ Fin m) := Finset.univ.filter (fun idx ↦ ω idx ≠ ω' idx)
    let pick (t : Fin ℓ) : Fin m ⊕ Fin m :=
      if ω (Sum.inl (f t)) ≠ ω' (Sum.inl (f t)) then Sum.inl (f t) else Sum.inr (g t)
    have hmaps : ∀ t ∈ B, pick t ∈ D := by
      intro t ht
      have hnot : ¬ sameAt t := (Finset.mem_filter.mp ht).2
      dsimp [sameAt] at hnot
      rw [not_and_or] at hnot
      dsimp [D, pick]
      by_cases hl : ω (Sum.inl (f t)) ≠ ω' (Sum.inl (f t))
      · simp [hl]
      · rcases hnot with h1 | h2
        · exact absurd h1 hl
        · simp [hl, h2]
    have hinj : Set.InjOn pick (B : Set (Fin ℓ)) := by
      intro t₁ _ t₂ _ heq
      dsimp [pick] at heq
      by_cases h1 : ω (Sum.inl (f t₁)) ≠ ω' (Sum.inl (f t₁))
      · by_cases h2 : ω (Sum.inl (f t₂)) ≠ ω' (Sum.inl (f t₂))
        · simp only [h1, h2, not_false_eq_true, ↓reduceIte, Sum.inl.injEq] at heq
          exact hf.injective heq
        · simp only [h1, h2, not_false_eq_true, ↓reduceIte, reduceCtorEq] at heq
      · by_cases h2 : ω (Sum.inl (f t₂)) ≠ ω' (Sum.inl (f t₂))
        · simp only [h1, h2, not_false_eq_true, ↓reduceIte, reduceCtorEq] at heq
        · simp only [h1, h2, ↓reduceIte, Sum.inr.injEq] at heq; exact hg.injective heq
    exact Finset.card_le_card_of_injOn pick hmaps hinj
  omega

/-- `maskedWordLcs mask` is `1`-Lipschitz with respect to `hammingDist`. -/
theorem maskedWordLcs_hamming_lipschitz {m k : ℕ} (mask : Fin m → Fin m → Bool)
    (ω ω' : Fin m ⊕ Fin m → Fin k) :
    |(maskedWordLcs mask ω : ℝ) - (maskedWordLcs mask ω' : ℝ)| ≤
      1 * (hammingDist ω ω' : ℝ) := by
  rw [one_mul, abs_sub_le_iff]
  have h1 : (maskedWordLcs mask ω : ℝ) ≤ (maskedWordLcs mask ω' : ℝ) + (hammingDist ω ω' : ℝ) := by
    exact_mod_cast maskedWordLcs_sub_le_hammingDist mask ω ω'
  have h2 : (maskedWordLcs mask ω' : ℝ) ≤ (maskedWordLcs mask ω : ℝ) + (hammingDist ω ω' : ℝ) := by
    rw [hammingDist_comm]
    exact_mod_cast maskedWordLcs_sub_le_hammingDist mask ω' ω
  exact ⟨by linarith, by linarith⟩

/-- `maskedWordLcs mask` is `(fun r ↦ max 1 (2 * r + 2))`-certifiable in the sense of Talagrand:
any lower bound `r ≤ maskedWordLcs mask ω` is witnessed by at most `2 * ⌈r⌉₊ ≤ 2 * r + 2`
coordinates on the matched subsequence positions. -/
theorem isCertifiable_maskedWordLcs {m k : ℕ} (mask : Fin m → Fin m → Bool) :
    IsCertifiable (fun ω : Fin m ⊕ Fin m → Fin k ↦ (maskedWordLcs mask ω : ℝ))
      (fun r ↦ max 1 (2 * r + 2)) := by
  rw [isCertifiable_iff]
  intro ω r hr
  by_cases hr0 : r ≤ 0
  · refine ⟨∅, by simp, fun y _ ↦ hr0.trans (Nat.cast_nonneg _)⟩
  · push Not at hr0
    set ℓ : ℕ := Nat.ceil r
    have hℓ_le : ℓ ≤ maskedWordLcs mask ω := Nat.ceil_le.mpr hr
    rcases le_gridLcsLen_iff.mp hℓ_le with ⟨f, g, hf, hg, hfg⟩
    let J : Finset (Fin m ⊕ Fin m) :=
      Finset.univ.image (fun t : Fin ℓ ↦ Sum.inl (f t)) ∪
        Finset.univ.image (fun t : Fin ℓ ↦ Sum.inr (g t))
    have hcard_nat : J.card ≤ 2 * ℓ := by
      calc
        J.card ≤ (Finset.univ.image (fun t : Fin ℓ ↦ Sum.inl (f t))).card +
            (Finset.univ.image (fun t : Fin ℓ ↦ Sum.inr (g t))).card := Finset.card_union_le _ _
        _ ≤ (Finset.univ : Finset (Fin ℓ)).card + (Finset.univ : Finset (Fin ℓ)).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * ℓ := by simp [two_mul]
    have hℓ_lt : (ℓ : ℝ) < r + 1 := Nat.ceil_lt_add_one hr0.le
    have hcard_real : (J.card : ℝ) ≤ max 1 (2 * r + 2) := by
      have h1 : (J.card : ℝ) ≤ 2 * (ℓ : ℝ) := by exact_mod_cast hcard_nat
      exact (h1.trans (by linarith)).trans (le_max_right _ _)
    refine ⟨J, hcard_real, fun y hy ↦ ?_⟩
    have hy_ge : ℓ ≤ maskedWordLcs mask y := by
      rw [maskedWordLcs_def, le_gridLcsLen_iff]
      refine ⟨f, g, hf, hg, fun t ↦ ?_⟩
      have hl : y (Sum.inl (f t)) = ω (Sum.inl (f t)) :=
        hy _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
      have hr' : y (Sum.inr (g t)) = ω (Sum.inr (g t)) :=
        hy _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
      simpa [hl, hr'] using hfg t
    exact (Nat.le_ceil r).trans (by exact_mod_cast hy_ge)

end MaskedLcsTalagrand

/-! ### Mean-Centered Talagrand Tail Bounds for `maskedWordLcs` -/

section MeanCenteredTail

/-- Uniform expectation of `maskedWordLcs mask` over `(Fin m ⊕ Fin m) → Fin k`. -/
noncomputable def maskedWordLcsMean {m : ℕ} (mask : Fin m → Fin m → Bool) (k : ℕ) : ℝ :=
  (∑ ω : Fin m ⊕ Fin m → Fin k, (maskedWordLcs mask ω : ℝ)) / (k : ℝ) ^ (2 * m)

/-- Definitional unfolding of `TauCeti.maskedWordLcsMean`. -/
theorem maskedWordLcsMean_def {m : ℕ} (mask : Fin m → Fin m → Bool) (k : ℕ) :
    maskedWordLcsMean mask k =
      (∑ ω : Fin m ⊕ Fin m → Fin k, (maskedWordLcs mask ω : ℝ)) / (k : ℝ) ^ (2 * m) := by rfl

private lemma maskedWordLcsMean_nonneg {m : ℕ} (mask : Fin m → Fin m → Bool) (k : ℕ) :
    0 ≤ maskedWordLcsMean mask k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)

private lemma maskedWordLcs_median_bounds {m k : ℕ} (hk : 0 < k)
    (mask : Fin m → Fin m → Bool) {M : ℝ}
    (hM : IsMedian (uniformWordPairMeasure m k) (fun ω ↦ (maskedWordLcs mask ω : ℝ)) M) :
    0 ≤ M ∧ M ≤ m := by
  have := isProbabilityMeasure_uniformWordPairMeasure m hk
  rcases (isMedian_iff _ _ _).mp hM with ⟨hM1, hM2⟩
  constructor
  · by_contra hlt; push Not at hlt
    have hempty : {ω : Fin m ⊕ Fin m → Fin k | (maskedWordLcs mask ω : ℝ) ≤ M} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hlt.trans_le (Nat.cast_nonneg _)
    rw [hempty, measureReal_empty] at hM1; linarith
  · by_contra hgt; push Not at hgt
    have hempty : {ω : Fin m ⊕ Fin m → Fin k | M ≤ (maskedWordLcs mask ω : ℝ)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact (Nat.cast_le.mpr (maskedWordLcs_le mask ω)).trans_lt hgt
    rw [hempty, measureReal_empty] at hM2; linarith

private lemma maskedWordLcs_median_int_tail {m k : ℕ} (hk : 0 < k)
    (mask : Fin m → Fin m → Bool) {M : ℝ}
    (hM : IsMedian (uniformWordPairMeasure m k) (fun ω ↦ (maskedWordLcs mask ω : ℝ)) M)
    {n : ℕ} (hn : 1 ≤ n) :
    (uniformWordPairMeasure m k).real
        {ω | (n : ℝ) ≤ |(maskedWordLcs mask ω : ℝ) - M|} ≤
      4 * Real.exp (-((n : ℝ) ^ 2) / (8 * (M + (n : ℝ) + 1))) := by
  have := isProbabilityMeasure_uniformFinMeasure hk
  have := isProbabilityMeasure_uniformWordPairMeasure m hk
  have hM_nn : 0 ≤ M := (maskedWordLcs_median_bounds hk mask hM).1
  have hn_pos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmeas : Measurable (fun ω : Fin m ⊕ Fin m → Fin k ↦ (maskedWordLcs mask ω : ℝ)) :=
    measurable_of_finite _
  have hpsi_up : max (1 : ℝ) (2 * (M + (n : ℝ)) + 2) = 2 * (M + (n : ℝ) + 1) :=
    (max_eq_right (by linarith)).trans (by ring)
  have hpsi_lo : max (1 : ℝ) (2 * M + 2) = 2 * (M + 1) :=
    (max_eq_right (by linarith)).trans (by ring)
  have hup := talagrand_certifiable_median_upper_tail (fun _ : Fin m ⊕ Fin m ↦ uniformFinMeasure k)
    hmeas zero_lt_one (maskedWordLcs_hamming_lipschitz mask) (isCertifiable_maskedWordLcs mask)
    hM (s := (n : ℝ)) (by positivity) (by rw [hpsi_up]; positivity)
  have hlo := talagrand_certifiable_median_lower_tail (fun _ : Fin m ⊕ Fin m ↦ uniformFinMeasure k)
    hmeas zero_lt_one (maskedWordLcs_hamming_lipschitz mask) (isCertifiable_maskedWordLcs mask)
    hM (s := (n : ℝ)) (by positivity) (by rw [hpsi_lo]; positivity)
  rw [← uniformWordPairMeasure_def, hpsi_up,
    show (4 : ℝ) * 1 ^ 2 * (2 * (M + (n : ℝ) + 1)) = 8 * (M + (n : ℝ) + 1) by ring] at hup
  rw [← uniformWordPairMeasure_def, hpsi_lo,
    show (4 : ℝ) * 1 ^ 2 * (2 * (M + 1)) = 8 * (M + 1) by ring] at hlo
  have hlo' : (uniformWordPairMeasure m k).real {ω | (maskedWordLcs mask ω : ℝ) ≤ M - (n : ℝ)} ≤
      2 * Real.exp (-((n : ℝ) ^ 2) / (8 * (M + (n : ℝ) + 1))) := by
    refine hlo.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hsub : {ω : Fin m ⊕ Fin m → Fin k | (n : ℝ) ≤ |(maskedWordLcs mask ω : ℝ) - M|} ⊆
      {ω | M + (n : ℝ) ≤ (maskedWordLcs mask ω : ℝ)} ∪
        {ω | (maskedWordLcs mask ω : ℝ) ≤ M - (n : ℝ)} := by
    intro ω hω
    dsimp only [Set.mem_ofPred_eq] at hω
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl (show M + (n : ℝ) ≤ (maskedWordLcs mask ω : ℝ) by linarith)
    · exact Or.inr (show (maskedWordLcs mask ω : ℝ) ≤ M - (n : ℝ) by linarith)
  have hunion : (uniformWordPairMeasure m k).real
        {ω | (n : ℝ) ≤ |(maskedWordLcs mask ω : ℝ) - M|} ≤
      (uniformWordPairMeasure m k).real {ω | M + (n : ℝ) ≤ (maskedWordLcs mask ω : ℝ)} +
        (uniformWordPairMeasure m k).real {ω | (maskedWordLcs mask ω : ℝ) ≤ M - (n : ℝ)} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith

private lemma exp_quad_tail_term_le {M : ℝ} (hM : 0 ≤ M) {N₀ n : ℕ} (hN₀ : 2 ≤ N₀) (hn : 2 ≤ n) :
    4 * Real.exp (-((n : ℝ) ^ 2) / (8 * (M + (n : ℝ) + 1))) ≤
      (64 * (M + 1) + 2048 * (N₀ : ℝ)) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN₀_ge1 : (1 : ℝ) ≤ N₀ := by exact_mod_cast (by omega : 1 ≤ N₀)
  have htelesc : 1 / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
    have hdiff : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
      field_simp [(show (n : ℝ) - 1 ≠ 0 by linarith), (show (n : ℝ) ≠ 0 by linarith)]; ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  set CM : ℝ := 64 * (M + 1) + 2048 * (N₀ : ℝ)
  set u : ℝ := ((n : ℝ) ^ 2) / (8 * (M + (n : ℝ) + 1))
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hexp_eq : Real.exp (-((n : ℝ) ^ 2) / (8 * (M + (n : ℝ) + 1))) = (Real.exp u)⁻¹ := by
    rw [← Real.exp_neg]; congr 1; dsimp [u]; ring
  rw [hexp_eq]
  by_cases hle : (n : ℝ) ≤ M + 1
  · have hu_ge : (n : ℝ) ^ 2 / (16 * (M + 1)) ≤ u := by
      dsimp [u]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hexp_ge : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hinv : (Real.exp u)⁻¹ ≤ 16 * (M + 1) / (n : ℝ) ^ 2 := by
      have h1 : (Real.exp u)⁻¹ ≤ u⁻¹ := inv_anti₀ hu_pos hexp_ge
      have h2 : u⁻¹ ≤ ((n : ℝ) ^ 2 / (16 * (M + 1)))⁻¹ := inv_anti₀ (by positivity) hu_ge
      simpa [inv_div] using h1.trans h2
    have h64 : 4 * (16 * (M + 1) / (n : ℝ) ^ 2) = 64 * (M + 1) * (1 / (n : ℝ) ^ 2) := by ring
    have hCM : 64 * (M + 1) ≤ CM := by dsimp [CM]; linarith [show (0 : ℝ) ≤ 2048 * N₀ by positivity]
    calc
      4 * (Real.exp u)⁻¹ ≤ 4 * (16 * (M + 1) / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = 64 * (M + 1) * (1 / (n : ℝ) ^ 2) := h64
      _ ≤ CM * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) :=
        mul_le_mul hCM htelesc (by positivity) (by positivity)
  · push Not at hle
    have hu_ge : (n : ℝ) / 16 ≤ u := by
      dsimp [u]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hexp_sq : u ^ 2 / 2 ≤ Real.exp u := by
      have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      linarith
    have hinv : (Real.exp u)⁻¹ ≤ 512 / (n : ℝ) ^ 2 := by
      have h1 : (Real.exp u)⁻¹ ≤ (u ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hexp_sq
      have h2 : ((n : ℝ) / 16) ^ 2 / 2 ≤ u ^ 2 / 2 := by nlinarith
      have h3 : (u ^ 2 / 2)⁻¹ ≤ (((n : ℝ) / 16) ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) h2
      refine (h1.trans h3).trans_eq ?_
      field_simp [(show (n : ℝ) ≠ 0 by linarith)]; ring
    have hCM : 2048 ≤ CM := by dsimp [CM]; nlinarith
    calc
      4 * (Real.exp u)⁻¹ ≤ 4 * (512 / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = 2048 * (1 / (n : ℝ) ^ 2) := by ring
      _ ≤ CM * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) :=
        mul_le_mul hCM htelesc (by positivity) (by positivity)

private lemma real_le_one_add_sum_Icc {m : ℕ} {z : ℝ} (hz0 : 0 ≤ z) (hzm : z ≤ m) :
    z ≤ 1 + ∑ n ∈ Finset.Icc 1 m, if (n : ℝ) ≤ z then (1 : ℝ) else 0 := by
  set r : ℕ := Nat.floor z
  have hr_le : r ≤ m := Nat.floor_le_of_le hzm
  have hz_lt : z < (r : ℝ) + 1 := Nat.lt_floor_add_one z
  have hsub : Finset.Icc 1 r ⊆ Finset.Icc 1 m := Finset.Icc_subset_Icc_right hr_le
  have hsum_ge : (r : ℝ) ≤ ∑ n ∈ Finset.Icc 1 m, if (n : ℝ) ≤ z then (1 : ℝ) else 0 := by
    have heq : (∑ n ∈ Finset.Icc 1 r, if (n : ℝ) ≤ z then (1 : ℝ) else 0) = (r : ℝ) := by
      have hcongr : ∀ n ∈ Finset.Icc 1 r, (if (n : ℝ) ≤ z then (1 : ℝ) else 0) = 1 := by
        intro n hn
        have hnr : (n : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Icc.mp hn).2
        have hrz : (r : ℝ) ≤ z := Nat.floor_le hz0
        simp [hnr.trans hrz]
      rw [Finset.sum_congr rfl hcongr]
      simp
    rw [← heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by split_ifs <;> norm_num
  linarith

private lemma sum_telesc_Icc_le {N₀ m : ℕ} (hN₀ : 1 ≤ N₀) :
    (∑ n ∈ Finset.Icc (N₀ + 1) m, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ))) ≤ 1 / (N₀ : ℝ) := by
  by_cases hle : m ≤ N₀
  · have hempty : Finset.Icc (N₀ + 1) m = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    positivity
  · push Not at hle
    set K : ℕ := m - N₀
    have hm_eq : m = N₀ + K := (Nat.add_sub_cancel' hle.le).symm
    have hbij : (∑ n ∈ Finset.Icc (N₀ + 1) m, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ))) =
        ∑ j ∈ Finset.range K, (1 / ((N₀ : ℝ) + (j : ℝ)) - 1 / ((N₀ : ℝ) + ((j + 1 : ℕ) : ℝ))) := by
      refine Finset.sum_bij (fun n _ ↦ n - (N₀ + 1)) ?_ ?_ ?_ ?_
      · intro n hn; have := Finset.mem_Icc.mp hn; rw [Finset.mem_range]; omega
      · intro a ha b hb h
        have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb; omega
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        exact ⟨N₀ + 1 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        have hn1 : N₀ + 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have heq1 : (n : ℝ) - 1 = (N₀ : ℝ) + ((n - (N₀ + 1) : ℕ) : ℝ) := by
          have hnat : n - 1 = N₀ + (n - (N₀ + 1)) := by omega
          have hcast : ((n - 1 : ℕ) : ℝ) = ((N₀ + (n - (N₀ + 1)) : ℕ) : ℝ) := by exact_mod_cast hnat
          rwa [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_add] at hcast
        have heq2 : (n : ℝ) = (N₀ : ℝ) + ((n - (N₀ + 1) + 1 : ℕ) : ℝ) := by
          have hnat : n = N₀ + (n - (N₀ + 1) + 1) := by omega
          exact_mod_cast hnat
        rw [heq1, heq2]
    rw [hbij, Finset.sum_range_sub' (fun j ↦ 1 / ((N₀ : ℝ) + (j : ℝ))) K]
    simp only [Nat.cast_zero, add_zero]
    have hpos : 0 ≤ 1 / ((N₀ : ℝ) + (K : ℝ)) := by positivity
    linarith

private lemma maskedWordLcs_median_mean_gap {m k : ℕ} (hk : 0 < k)
    (mask : Fin m → Fin m → Bool) {M : ℝ}
    (hM : IsMedian (uniformWordPairMeasure m k) (fun ω ↦ (maskedWordLcs mask ω : ℝ)) M) :
    |maskedWordLcsMean mask k - M| ≤ 16 * Real.sqrt (M + 1) + 2052 := by
  have := isProbabilityMeasure_uniformWordPairMeasure m hk
  rcases maskedWordLcs_median_bounds hk mask hM with ⟨hM0, hMm⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ (2 * m) := by positivity
  have habs_le : |maskedWordLcsMean mask k - M| ≤
      (∑ ω : Fin m ⊕ Fin m → Fin k, |(maskedWordLcs mask ω : ℝ) - M|) / (k : ℝ) ^ (2 * m) := by
    have hdiff : maskedWordLcsMean mask k - M =
        (∑ ω : Fin m ⊕ Fin m → Fin k, ((maskedWordLcs mask ω : ℝ) - M)) / (k : ℝ) ^ (2 * m) := by
      rw [maskedWordLcsMean_def, Finset.sum_sub_distrib, sub_div]
      congr 1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_sum,
        Fintype.card_fin, two_mul, pow_add, nsmul_eq_mul]
      push_cast
      have hk0 : (k : ℝ) ^ m ≠ 0 := by positivity
      field_simp [hk0]
    rw [hdiff, abs_div, abs_of_pos hk_pos]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hk_pos.le
  have hlayer : (∑ ω : Fin m ⊕ Fin m → Fin k, |(maskedWordLcs mask ω : ℝ) - M|) /
        (k : ℝ) ^ (2 * m) ≤
      1 + ∑ n ∈ Finset.Icc 1 m,
        (uniformWordPairMeasure m k).real {ω | (n : ℝ) ≤ |(maskedWordLcs mask ω : ℝ) - M|} := by
    have hpt : ∀ ω : Fin m ⊕ Fin m → Fin k,
        |(maskedWordLcs mask ω : ℝ) - M| ≤
          1 + ∑ n ∈ Finset.Icc 1 m,
            if (n : ℝ) ≤ |(maskedWordLcs mask ω : ℝ) - M| then (1 : ℝ) else 0 := by
      intro ω
      have hω_le : (maskedWordLcs mask ω : ℝ) ≤ m := by exact_mod_cast maskedWordLcs_le mask ω
      exact real_le_one_add_sum_Icc (abs_nonneg _) (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ ↦ hpt ω) hk_pos.le).trans_eq ?_
    rw [Finset.sum_add_distrib, add_div, Finset.sum_comm]
    have h1 : (∑ _ : Fin m ⊕ Fin m → Fin k, (1 : ℝ)) / (k : ℝ) ^ (2 * m) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_sum,
        Fintype.card_fin, two_mul, pow_add, nsmul_eq_mul, mul_one]
      push_cast
      field_simp [hk_pos.ne']
    rw [h1]; congr 1
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [uniformWordPairMeasure_real_eq hk (fun ω ↦ (n : ℝ) ≤ |(maskedWordLcs mask ω : ℝ) - M|),
      Finset.card_filter, Nat.cast_sum, div_eq_mul_inv]
    congr 1; exact Finset.sum_congr rfl fun ω _ ↦ by rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  set N₀ : ℕ := Nat.ceil (8 * Real.sqrt (M + 1)) + 2
  have hN₀_ge2 : 2 ≤ N₀ := by omega
  have hN₀_ub : (N₀ : ℝ) ≤ 8 * Real.sqrt (M + 1) + 3 := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * Real.sqrt (M + 1))
    have hN : (N₀ : ℝ) = (Nat.ceil (8 * Real.sqrt (M + 1)) : ℝ) + 2 := by
      dsimp [N₀]; push_cast; ring
    linarith
  have hN₀_lb : 8 * Real.sqrt (M + 1) ≤ (N₀ : ℝ) := by
    have hle := Nat.le_ceil (8 * Real.sqrt (M + 1))
    have hN : (N₀ : ℝ) = (Nat.ceil (8 * Real.sqrt (M + 1)) : ℝ) + 2 := by
      dsimp [N₀]; push_cast; ring
    linarith
  have hsplit_sum : (∑ n ∈ Finset.Icc 1 m,
        (uniformWordPairMeasure m k).real {ω | (n : ℝ) ≤ |(maskedWordLcs mask ω : ℝ) - M|}) ≤
      (N₀ : ℝ) + (8 * Real.sqrt (M + 1) + 2048) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 m) (fun n ↦ n ≤ N₀)]
    have hhead : (∑ n ∈ (Finset.Icc 1 m).filter (fun n ↦ n ≤ N₀),
          (uniformWordPairMeasure m k).real {ω | (n : ℝ) ≤ |(maskedWordLcs mask ω : ℝ) - M|}) ≤
        (N₀ : ℝ) := by
      have hsub : (Finset.Icc 1 m).filter (fun n ↦ n ≤ N₀) ⊆ Finset.Icc 1 N₀ := by
        intro n hn; rcases Finset.mem_filter.mp hn with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, h2⟩
      refine (Finset.sum_le_card_nsmul _ _ 1 fun n _ ↦
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans ?_
      have hc : ((Finset.Icc 1 m).filter (fun n ↦ n ≤ N₀)).card ≤ N₀ :=
        (Finset.card_le_card hsub).trans (by simp)
      simpa using hc
    have htail_eq : (Finset.Icc 1 m).filter (fun n ↦ ¬ n ≤ N₀) = Finset.Icc (N₀ + 1) m := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [htail_eq]
    have htail : (∑ n ∈ Finset.Icc (N₀ + 1) m,
          (uniformWordPairMeasure m k).real {ω | (n : ℝ) ≤ |(maskedWordLcs mask ω : ℝ) - M|}) ≤
        8 * Real.sqrt (M + 1) + 2048 := by
      set CM : ℝ := 64 * (M + 1) + 2048 * (N₀ : ℝ)
      have hterm : ∀ n ∈ Finset.Icc (N₀ + 1) m,
          (uniformWordPairMeasure m k).real {ω | (n : ℝ) ≤ |(maskedWordLcs mask ω : ℝ) - M|} ≤
            CM * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
        intro n hn
        have hn_lo : N₀ + 1 ≤ n := (Finset.mem_Icc.mp hn).1
        exact (maskedWordLcs_median_int_tail hk mask hM (by omega)).trans
          (exp_quad_tail_term_le hM0 hN₀_ge2 (by omega))
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (sum_telesc_Icc_le (by omega)) (by positivity)).trans ?_
      have hdiv_eq : CM * (1 / (N₀ : ℝ)) = 64 * (M + 1) / (N₀ : ℝ) + 2048 := by
        dsimp [CM]; field_simp [(show (N₀ : ℝ) ≠ 0 by positivity)]
      rw [hdiv_eq]
      have h64 : 64 * (M + 1) / (N₀ : ℝ) ≤ 8 * Real.sqrt (M + 1) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hN₀_lb, Real.sq_sqrt (by positivity : 0 ≤ M + 1), Real.sqrt_nonneg (M + 1)]
      linarith
    linarith
  linarith [habs_le, hlayer, hsplit_sum, hN₀_ub]

/-- Two-sided Talagrand exponential concentration of `maskedWordLcs mask` around its mean. -/
theorem maskedWordLcs_mean_tails {m k : ℕ} (hk : 0 < k)
    (mask : Fin m → Fin m → Bool) {s : ℝ}
    (hs : 32 * Real.sqrt (maskedWordLcsMean mask k + 1) + 6000 ≤ s) :
    (uniformWordPairMeasure m k).real
        {ω | maskedWordLcsMean mask k + s ≤ (maskedWordLcs mask ω : ℝ)} ≤
      2 * Real.exp (-(s ^ 2) / (64 * (maskedWordLcsMean mask k + s + 1))) ∧
    (uniformWordPairMeasure m k).real
        {ω | (maskedWordLcs mask ω : ℝ) ≤ maskedWordLcsMean mask k - s} ≤
      2 * Real.exp (-(s ^ 2) / (64 * (maskedWordLcsMean mask k + s + 1))) := by
  have hP := isProbabilityMeasure_uniformWordPairMeasure m hk
  have := isProbabilityMeasure_uniformFinMeasure hk
  set μ : ℝ := maskedWordLcsMean mask k
  have hμ_nn : 0 ≤ μ := maskedWordLcsMean_nonneg mask k
  have hmeas : Measurable (fun ω : Fin m ⊕ Fin m → Fin k ↦ (maskedWordLcs mask ω : ℝ)) :=
    measurable_of_finite _
  obtain ⟨M, hM⟩ := exists_isMedian (uniformWordPairMeasure m k) hmeas
  have hM0 : 0 ≤ M := (maskedWordLcs_median_bounds hk mask hM).1
  have hgapM := maskedWordLcs_median_mean_gap hk mask hM
  have hsM_le : Real.sqrt (M + 1) ≤ Real.sqrt (μ + 1) + 55 := by
    set x : ℝ := Real.sqrt (M + 1)
    have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
    have hx_sq : x ^ 2 = M + 1 := Real.sq_sqrt (by positivity)
    have hM_le_μ : M ≤ μ + (16 * x + 2052) := by linarith [(abs_sub_le_iff.mp hgapM).2]
    have hquad : (x - 8) ^ 2 ≤ (Real.sqrt (μ + 1) + 47) ^ 2 := by
      nlinarith [hx_sq, hM_le_μ, Real.sq_sqrt (by positivity : 0 ≤ μ + 1),
        Real.sqrt_nonneg (μ + 1)]
    have hlin_x : x - 8 ≤ Real.sqrt (μ + 1) + 47 := by
      nlinarith [hquad, Real.sqrt_nonneg (μ + 1)]
    linarith
  have hgap : |μ - M| ≤ 16 * Real.sqrt (μ + 1) + 3000 := by linarith [hgapM, hsM_le]
  have hgap_half : |μ - M| ≤ s / 2 := by linarith
  have hs_pos : 0 < s := by linarith [Real.sqrt_nonneg (μ + 1), hs]
  have hM_ub : M ≤ μ + s / 2 := by linarith [(abs_sub_le_iff.mp hgap_half).2]
  have hpsi_up : max (1 : ℝ) (2 * (M + s / 2) + 2) = 2 * (M + s / 2 + 1) :=
    (max_eq_right (by linarith)).trans (by ring)
  have hpsi_lo : max (1 : ℝ) (2 * M + 2) = 2 * (M + 1) :=
    (max_eq_right (by linarith)).trans (by ring)
  constructor
  · have hsub : {ω : Fin m ⊕ Fin m → Fin k | μ + s ≤ (maskedWordLcs mask ω : ℝ)} ⊆
        {ω | M + s / 2 ≤ (maskedWordLcs mask ω : ℝ)} := by
      intro ω hω; dsimp only [Set.mem_ofPred_eq] at hω ⊢
      linarith [(abs_sub_le_iff.mp hgap_half).1, hω]
    have hup := talagrand_certifiable_median_upper_tail
      (fun _ : Fin m ⊕ Fin m ↦ uniformFinMeasure k)
      hmeas zero_lt_one (maskedWordLcs_hamming_lipschitz mask) (isCertifiable_maskedWordLcs mask)
      hM (s := s / 2) (by positivity) (by rw [hpsi_up]; positivity)
    rw [← uniformWordPairMeasure_def, hpsi_up] at hup
    refine ((measureReal_mono hsub).trans hup).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hden : 4 * 1 ^ 2 * (2 * (M + s / 2 + 1)) ≤ 16 * (μ + s + 1) := by linarith
    have heq_s : -((s / 2) ^ 2) / (16 * (μ + s + 1)) = -(s ^ 2) / (64 * (μ + s + 1)) := by
      field_simp [(show μ + s + 1 ≠ 0 by positivity)]; ring
    rw [← heq_s, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  · have hsub : {ω : Fin m ⊕ Fin m → Fin k | (maskedWordLcs mask ω : ℝ) ≤ μ - s} ⊆
        {ω | (maskedWordLcs mask ω : ℝ) ≤ M - s / 2} := by
      intro ω hω; dsimp only [Set.mem_ofPred_eq] at hω
      change (maskedWordLcs mask ω : ℝ) ≤ M - s / 2
      linarith [(abs_sub_le_iff.mp hgap_half).1, hω]
    have hlo := talagrand_certifiable_median_lower_tail
      (fun _ : Fin m ⊕ Fin m ↦ uniformFinMeasure k)
      hmeas zero_lt_one (maskedWordLcs_hamming_lipschitz mask) (isCertifiable_maskedWordLcs mask)
      hM (s := s / 2) (by positivity) (by rw [hpsi_lo]; positivity)
    rw [← uniformWordPairMeasure_def, hpsi_lo] at hlo
    refine ((measureReal_mono hsub).trans hlo).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hden : 4 * 1 ^ 2 * (2 * (M + 1)) ≤ 16 * (μ + s + 1) := by linarith
    have heq_s : -((s / 2) ^ 2) / (16 * (μ + s + 1)) = -(s ^ 2) / (64 * (μ + s + 1)) := by
      field_simp [(show μ + s + 1 ≠ 0 by positivity)]; ring
    rw [← heq_s, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden

end MeanCenteredTail

/-! ### Subword Expectation Projection and Diagonal-Block Lower Tail -/

section SubwordAndLowerTail

/-- Contiguous subword of length `H` starting at offset `a` in `u : Fin m → α`. -/
def subwordSlice {α : Type*} (a H : ℕ) {m : ℕ} (ha : a + H ≤ m) (u : Fin m → α) :
    Fin H → α :=
  fun i ↦ u ⟨a + i.1, by omega⟩

/-- Definitional unfolding of `TauCeti.subwordSlice`. -/
theorem subwordSlice_def {α : Type*} (a H : ℕ) {m : ℕ} (ha : a + H ≤ m) (u : Fin m → α) :
    subwordSlice a H ha u = fun i ↦ u ⟨a + i.1, by omega⟩ := by rfl

private def splitFinWord {α : Type*} (a H : ℕ) {m : ℕ} (ha : a + H ≤ m) :
    (Fin m → α) ≃ (Fin H → α) × (Fin (m - H) → α) where
  toFun u :=
    (subwordSlice a H ha u,
      fun j ↦ if j.1 < a then u ⟨j.1, by have := j.2; omega⟩
        else u ⟨j.1 + H, by have := j.2; omega⟩)
  invFun p idx :=
    if h1 : idx.1 < a then p.2 ⟨idx.1, by have := idx.2; omega⟩
    else if h2 : idx.1 < a + H then p.1 ⟨idx.1 - a, by omega⟩
    else p.2 ⟨idx.1 - H, by have := idx.2; omega⟩
  left_inv u := by
    ext idx; dsimp [subwordSlice]
    have hidx := idx.2
    by_cases h1 : idx.1 < a
    · simp [h1]
    · by_cases h2 : idx.1 < a + H
      · simp only [h1, h2, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      · have h3 : ¬ idx.1 - H < a := by omega
        simp only [h1, h2, ↓reduceDIte, h3, ↓reduceIte]
        congr 1; ext; dsimp; omega
  right_inv := fun ⟨w, r⟩ ↦ by
    apply Prod.ext
    · ext i; dsimp [subwordSlice]
      have hi := i.2
      have h1 : ¬ a + i.1 < a := by omega
      have h2 : a + i.1 < a + H := by omega
      simp only [h1, h2, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    · ext j; dsimp
      have hj_lt := j.2
      by_cases hj : j.1 < a
      · simp [hj]
      · have h1 : ¬ j.1 + H < a := by omega
        have h2 : ¬ j.1 + H < a + H := by omega
        simp only [hj, ↓reduceIte, h1, h2, ↓reduceDIte]
        congr 1; ext; dsimp; omega

private lemma subwordSlice_splitFinWord_symm {α : Type*} (a H : ℕ) {m : ℕ} (ha : a + H ≤ m)
    (w : Fin H → α) (r : Fin (m - H) → α) :
    subwordSlice a H ha ((splitFinWord a H ha).symm (w, r)) = w := by
  change (splitFinWord a H ha ((splitFinWord a H ha).symm (w, r))).1 = w
  rw [Equiv.apply_symm_apply]

/-- Uniform expectation of `wordLcsLen` on fixed subword slices equals the slice-pair mean. -/
theorem avg_subword_wordLcsLen_eq {m k a H c W : ℕ} (hk : 0 < k)
    (ha : a + H ≤ m) (hc : c + W ≤ m) :
    (∑ ω : Fin m ⊕ Fin m → Fin k,
        (wordLcsLen (subwordSlice a H ha (ω ∘ Sum.inl))
          (subwordSlice c W hc (ω ∘ Sum.inr)) : ℝ)) / (k : ℝ) ^ (2 * m) =
      (∑ u : Fin H → Fin k, ∑ v : Fin W → Fin k, (wordLcsLen u v : ℝ)) /
        ((k : ℝ) ^ H * (k : ℝ) ^ W) := by
  let eSum : (Fin m ⊕ Fin m → Fin k) ≃ (Fin m → Fin k) × (Fin m → Fin k) :=
    Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) (Fin k)
  rw [← Equiv.sum_comp eSum.symm]
  dsimp [eSum]
  rw [Fintype.sum_prod_type]
  have hsum_u : ∀ v : Fin m → Fin k,
      (∑ u : Fin m → Fin k,
          (wordLcsLen (subwordSlice a H ha u) (subwordSlice c W hc v) : ℝ)) =
        (k : ℝ) ^ (m - H) *
          ∑ u' : Fin H → Fin k, (wordLcsLen u' (subwordSlice c W hc v) : ℝ) := by
    intro v
    rw [← Equiv.sum_comp (splitFinWord a H ha).symm, Fintype.sum_prod_type]
    simp only [subwordSlice_splitFinWord_symm, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    rw [Finset.mul_sum]
  have h1 : (∑ x : Fin m → Fin k, ∑ y : Fin m → Fin k,
        (wordLcsLen (subwordSlice a H ha ((Equiv.sumArrowEquivProdArrow _ _ _).symm (x, y) ∘
            Sum.inl))
          (subwordSlice c W hc ((Equiv.sumArrowEquivProdArrow _ _ _).symm (x, y) ∘
            Sum.inr)) : ℝ)) =
      ∑ u : Fin m → Fin k, ∑ v : Fin m → Fin k,
        (wordLcsLen (subwordSlice a H ha u) (subwordSlice c W hc v) : ℝ) := rfl
  rw [h1, Finset.sum_comm]
  simp_rw [hsum_u, ← Finset.mul_sum, Finset.sum_comm (t := Finset.univ (α := Fin H → Fin k))]
  have hsum_v : ∀ u' : Fin H → Fin k,
      (∑ v : Fin m → Fin k, (wordLcsLen u' (subwordSlice c W hc v) : ℝ)) =
        (k : ℝ) ^ (m - W) * ∑ v' : Fin W → Fin k, (wordLcsLen u' v' : ℝ) := by
    intro u'
    rw [← Equiv.sum_comp (splitFinWord c W hc).symm, Fintype.sum_prod_type]
    simp only [subwordSlice_splitFinWord_symm, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    rw [Finset.mul_sum]
  simp_rw [hsum_v, ← Finset.mul_sum]
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hpH : (k : ℝ) ^ H * (k : ℝ) ^ (m - H) = (k : ℝ) ^ m := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have hpW : (k : ℝ) ^ W * (k : ℝ) ^ (m - W) = (k : ℝ) ^ m := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have hp2 : (k : ℝ) ^ (2 * m) = (k : ℝ) ^ m * (k : ℝ) ^ m := by rw [two_mul, pow_add]
  rw [hp2, div_eq_div_iff (by positivity) (by positivity)]
  calc
    (k : ℝ) ^ (m - H) * ((k : ℝ) ^ (m - W) *
        ∑ x : Fin H → Fin k, ∑ v' : Fin W → Fin k, (wordLcsLen x v' : ℝ)) *
        ((k : ℝ) ^ H * (k : ℝ) ^ W)
      = ((k : ℝ) ^ H * (k : ℝ) ^ (m - H)) * ((k : ℝ) ^ W * (k : ℝ) ^ (m - W)) *
          ∑ x : Fin H → Fin k, ∑ v' : Fin W → Fin k, (wordLcsLen x v' : ℝ) := by ring
    _ = (∑ x : Fin H → Fin k, ∑ v' : Fin W → Fin k, (wordLcsLen x v' : ℝ)) *
          ((k : ℝ) ^ m * (k : ℝ) ^ m) := by rw [hpH, hpW]; ring

private lemma wordLcsLen_split_add_le {a b m k : ℕ} (hab : a + b ≤ m)
    (u v : Fin m → Fin k) :
    wordLcsLen (subwordSlice 0 a (by omega) u) (subwordSlice 0 a (by omega) v) +
      wordLcsLen (subwordSlice a b hab u) (subwordSlice a b hab v) ≤
      wordLcsLen (subwordSlice 0 (a + b) (by omega) u) (subwordSlice 0 (a + b) (by omega) v) := by
  set ℓ₁ := wordLcsLen (subwordSlice 0 a (by omega) u) (subwordSlice 0 a (by omega) v)
  set ℓ₂ := wordLcsLen (subwordSlice a b hab u) (subwordSlice a b hab v)
  rw [wordLcsLen_eq_gridLcsLen, le_gridLcsLen_iff]
  have h1 : ℓ₁ ≤ gridLcsLen (matchGrid (subwordSlice 0 a (by omega) u)
      (subwordSlice 0 a (by omega) v)) := by rw [← wordLcsLen_eq_gridLcsLen]
  have h2 : ℓ₂ ≤ gridLcsLen (matchGrid (subwordSlice a b hab u)
      (subwordSlice a b hab v)) := by rw [← wordLcsLen_eq_gridLcsLen]
  rcases le_gridLcsLen_iff.mp h1 with ⟨f₁, g₁, hf₁, hg₁, hfg₁⟩
  rcases le_gridLcsLen_iff.mp h2 with ⟨f₂, g₂, hf₂, hg₂, hfg₂⟩
  let fFun (t : Fin (ℓ₁ + ℓ₂)) : Fin (a + b) :=
    if h : t.1 < ℓ₁ then ⟨(f₁ ⟨t.1, h⟩).1, by omega⟩
    else ⟨a + (f₂ ⟨t.1 - ℓ₁, by omega⟩).1, by omega⟩
  let gFun (t : Fin (ℓ₁ + ℓ₂)) : Fin (a + b) :=
    if h : t.1 < ℓ₁ then ⟨(g₁ ⟨t.1, h⟩).1, by omega⟩
    else ⟨a + (g₂ ⟨t.1 - ℓ₁, by omega⟩).1, by omega⟩
  have hf_mono : StrictMono fFun := by
    intro x y hxy; dsimp [fFun]
    by_cases hx : x.1 < ℓ₁ <;> by_cases hy : y.1 < ℓ₁ <;> simp only [hx, hy, ↓reduceDIte]
    · exact hf₁ hxy
    · exact Fin.mk_lt_mk.mpr (by have := (f₁ ⟨x.1, hx⟩).2; omega)
    · omega
    · have hlt : (⟨x.1 - ℓ₁, by omega⟩ : Fin ℓ₂) < ⟨y.1 - ℓ₁, by omega⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      exact Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (hf₂ hlt) a)
  have hg_mono : StrictMono gFun := by
    intro x y hxy; dsimp [gFun]
    by_cases hx : x.1 < ℓ₁ <;> by_cases hy : y.1 < ℓ₁ <;> simp only [hx, hy, ↓reduceDIte]
    · exact hg₁ hxy
    · exact Fin.mk_lt_mk.mpr (by have := (g₁ ⟨x.1, hx⟩).2; omega)
    · omega
    · have hlt : (⟨x.1 - ℓ₁, by omega⟩ : Fin ℓ₂) < ⟨y.1 - ℓ₁, by omega⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      exact Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (hg₂ hlt) a)
  refine ⟨fFun, gFun, hf_mono, hg_mono, fun t ↦ ?_⟩
  simp only [matchGrid_def, decide_eq_true_eq, subwordSlice, zero_add, fFun, gFun]
  by_cases ht : t.1 < ℓ₁
  · simp only [ht, ↓reduceDIte]
    have h := hfg₁ ⟨t.1, ht⟩
    rw [matchGrid_def] at h
    simpa only [subwordSlice, zero_add] using of_decide_eq_true h
  · simp only [ht, ↓reduceDIte]
    have h := hfg₂ ⟨t.1 - ℓ₁, by omega⟩
    rw [matchGrid_def] at h
    simpa only [subwordSlice] using of_decide_eq_true h

private lemma wordLcsLen_diag_blocks_le {q L m k : ℕ} (hqL : q * L ≤ m)
    (u v : Fin m → Fin k) :
    (∑ s : Fin q,
      wordLcsLen (subwordSlice (s.1 * L) L (by have := s.2; nlinarith) u)
        (subwordSlice (s.1 * L) L (by have := s.2; nlinarith) v)) ≤
      wordLcsLen u v := by
  have hind : ∀ r : ℕ, (hr : r ≤ q) →
      (∑ s : Fin r,
        wordLcsLen (subwordSlice (s.1 * L) L (by have := s.2; nlinarith) u)
          (subwordSlice (s.1 * L) L (by have := s.2; nlinarith) v)) ≤
        wordLcsLen (subwordSlice 0 (r * L) (by nlinarith) u)
          (subwordSlice 0 (r * L) (by nlinarith) v) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [Fin.sum_univ_castSucc]
      have h1 := ih (by omega)
      have h2 := wordLcsLen_split_add_le (a := r * L) (b := L)
        (by nlinarith : r * L + L ≤ m) u v
      have heq_rL : (r + 1) * L = r * L + L := by ring
      have hrhs : wordLcsLen (subwordSlice 0 (r * L + L) (by nlinarith) u)
            (subwordSlice 0 (r * L + L) (by nlinarith) v) ≤
          wordLcsLen (subwordSlice 0 ((r + 1) * L) (by nlinarith) u)
            (subwordSlice 0 ((r + 1) * L) (by nlinarith) v) := by
        set ℓ₀ := wordLcsLen (subwordSlice 0 (r * L + L) (by nlinarith) u)
          (subwordSlice 0 (r * L + L) (by nlinarith) v)
        have h0 : ℓ₀ ≤ gridLcsLen (matchGrid (subwordSlice 0 (r * L + L) (by nlinarith) u)
            (subwordSlice 0 (r * L + L) (by nlinarith) v)) := by rw [← wordLcsLen_eq_gridLcsLen]
        rcases le_gridLcsLen_iff.mp h0 with ⟨f, g, hf, hg, hfg⟩
        rw [wordLcsLen_eq_gridLcsLen, le_gridLcsLen_iff]
        let cIso := Fin.castOrderIso heq_rL.symm
        refine ⟨cIso ∘ f, cIso ∘ g, cIso.strictMono.comp hf, cIso.strictMono.comp hg, fun t ↦ ?_⟩
        simpa [cIso, matchGrid_def, subwordSlice] using hfg t
      exact (Nat.add_le_add_right h1 _).trans (h2.trans hrhs)
  refine (hind q le_rfl).trans ?_
  set ℓ₀ := wordLcsLen (subwordSlice 0 (q * L) (by nlinarith) u)
    (subwordSlice 0 (q * L) (by nlinarith) v)
  have h0 : ℓ₀ ≤ gridLcsLen (matchGrid (subwordSlice 0 (q * L) (by nlinarith) u)
      (subwordSlice 0 (q * L) (by nlinarith) v)) := by rw [← wordLcsLen_eq_gridLcsLen]
  rcases le_gridLcsLen_iff.mp h0 with ⟨f, g, hf, hg, hfg⟩
  rw [wordLcsLen_eq_gridLcsLen, le_gridLcsLen_iff]
  refine ⟨Fin.castLE hqL ∘ f, Fin.castLE hqL ∘ g,
    (Fin.strictMono_castLE hqL).comp hf, (Fin.strictMono_castLE hqL).comp hg, fun t ↦ ?_⟩
  have h := hfg t
  simp only [matchGrid_def, decide_eq_true_eq, subwordSlice, zero_add] at h
  simp only [Function.comp_apply, matchGrid_def, decide_eq_true_eq]
  exact h

private lemma diag_blocks_mean_ge {γ₀ A₀ : ℝ} (hγ₀_pos : 0 < γ₀) (hγ₀_le1 : γ₀ ≤ 1)
    (hA₀_pos : 0 < A₀) {K₁' : ℝ}
    (hsq_bound : ∀ {α : Type} [Fintype α] [Nonempty α] (L : ℕ),
      K₁' ≤ Real.sqrt (Fintype.card α : ℝ) →
      A₀ ≤ (L : ℝ) / Real.sqrt (Fintype.card α : ℝ) →
      (L : ℝ) / Real.sqrt (Fintype.card α : ℝ) ≤ A₀ + 3 →
      (2 - γ₀ / 4) * ((L : ℝ) / Real.sqrt (Fintype.card α : ℝ)) ≤
        (∑ u : Fin L → α, ∑ v : Fin L → α, (wordLcsLen u v : ℝ)) /
          ((Fintype.card α : ℝ) ^ L * (Fintype.card α : ℝ) ^ L))
    {m k : ℕ} (hk_pos : 0 < k) (hK₁' : K₁' ≤ Real.sqrt (k : ℝ))
    (hsk_ge2 : 2 ≤ Real.sqrt (k : ℝ))
    (hM_lo : 32 * (A₀ + 3) / γ₀ ≤ (m : ℝ) / Real.sqrt (k : ℝ)) :
    (2 - γ₀ / 2) * ((m : ℝ) / Real.sqrt (k : ℝ)) ≤
      maskedWordLcsMean (fun (_ : Fin m) _ ↦ true) k := by
  set ε : ℝ := γ₀ / 4
  have hε_pos : 0 < ε := by positivity
  have hsk_pos : 0 < Real.sqrt (k : ℝ) := by positivity
  set A : ℝ := A₀ + 2
  set L : ℕ := Nat.ceil (A * Real.sqrt (k : ℝ))
  have hL_ge : A * Real.sqrt (k : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
  have hL_le : (L : ℝ) ≤ (A₀ + 3) * Real.sqrt (k : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ A * Real.sqrt (k : ℝ))
    dsimp [A] at hlt; linarith [hsk_ge2]
  have hL_pos : 0 < L := by
    have : (0 : ℝ) < L := (by positivity : 0 < A * Real.sqrt (k : ℝ)).trans_le hL_ge
    exact_mod_cast this
  have hL_div_lo : A₀ ≤ (L : ℝ) / Real.sqrt (k : ℝ) := by
    rw [le_div_iff₀ hsk_pos]; dsimp [A] at hL_ge; nlinarith [hL_ge]
  have hL_div_hi : (L : ℝ) / Real.sqrt (k : ℝ) ≤ A₀ + 3 := by
    rw [div_le_iff₀ hsk_pos]; exact hL_le
  have hne : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk_pos
  have hblock_ge : (2 - ε) * ((L : ℝ) / Real.sqrt (k : ℝ)) ≤
      (∑ u : Fin L → Fin k, ∑ v : Fin L → Fin k, (wordLcsLen u v : ℝ)) /
        ((k : ℝ) ^ L * (k : ℝ) ^ L) := by
    simpa [ε] using @hsq_bound (Fin k) _ hne L (by simpa using hK₁')
      (by simpa using hL_div_lo) (by simpa using hL_div_hi)
  set q : ℕ := m / L
  have hqL_le : q * L ≤ m := Nat.div_mul_le_self m L
  have hm_lt_q1 : (m : ℝ) < ((q : ℝ) + 1) * (L : ℝ) := by
    have : m < (q + 1) * L := by dsimp [q]; rw [mul_comm]; exact Nat.lt_mul_div_succ m hL_pos
    exact_mod_cast this
  have hpt : ∀ ω : Fin m ⊕ Fin m → Fin k,
      (∑ s : Fin q,
        (wordLcsLen (subwordSlice (s.1 * L) L (by have := s.2; nlinarith) (ω ∘ Sum.inl))
          (subwordSlice (s.1 * L) L (by have := s.2; nlinarith) (ω ∘ Sum.inr)) : ℝ)) ≤
        (maskedWordLcs (fun (_ : Fin m) _ ↦ true) ω : ℝ) := by
    intro ω; rw [maskedWordLcs_true_eq, ← Nat.cast_sum]
    exact_mod_cast wordLcsLen_diag_blocks_le hqL_le (ω ∘ Sum.inl) (ω ∘ Sum.inr)
  have hsum_avg : (q : ℝ) * ((2 - ε) * ((L : ℝ) / Real.sqrt (k : ℝ))) ≤
      maskedWordLcsMean (fun (_ : Fin m) _ ↦ true) k := by
    have h1 : (∑ s : Fin q,
          (∑ ω : Fin m ⊕ Fin m → Fin k,
            (wordLcsLen (subwordSlice (s.1 * L) L (by have := s.2; nlinarith) (ω ∘ Sum.inl))
              (subwordSlice (s.1 * L) L (by have := s.2; nlinarith) (ω ∘ Sum.inr)) : ℝ)) /
            (k : ℝ) ^ (2 * m)) ≤ maskedWordLcsMean (fun (_ : Fin m) _ ↦ true) k := by
      rw [maskedWordLcsMean_def]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_comm]
      exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun ω _ ↦ hpt ω) (by positivity)
    refine le_trans ?_ h1
    simp_rw [avg_subword_wordLcsLen_eq hk_pos]
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin q)) _ _ fun _ _ ↦ hblock_ge
  have hqL_ge : (m : ℝ) / Real.sqrt (k : ℝ) - (A₀ + 3) ≤
      (q : ℝ) * ((L : ℝ) / Real.sqrt (k : ℝ)) := by
    rw [← mul_div_assoc, sub_le_iff_le_add, div_le_iff₀ hsk_pos]
    calc (m : ℝ) ≤ (q : ℝ) * (L : ℝ) + (A₀ + 3) * Real.sqrt (k : ℝ) := by linarith
      _ = ((q : ℝ) * (L : ℝ) / Real.sqrt (k : ℝ) + (A₀ + 3)) * Real.sqrt (k : ℝ) := by
          field_simp [hsk_pos.ne']
  have hA_small : (2 - ε) * (A₀ + 3) ≤ ε * ((m : ℝ) / Real.sqrt (k : ℝ)) := by
    have h1 : 8 * (A₀ + 3) / ε ≤ (m : ℝ) / Real.sqrt (k : ℝ) := by
      dsimp [ε]; convert hM_lo using 1; ring
    have := (div_le_iff₀ hε_pos).mp h1
    nlinarith [hγ₀_pos, hγ₀_le1]
  have hcalc : (2 - γ₀ / 2) * ((m : ℝ) / Real.sqrt (k : ℝ)) ≤
      (2 - ε) * ((m : ℝ) / Real.sqrt (k : ℝ) - (A₀ + 3)) := by
    dsimp [ε] at hA_small ⊢; linarith
  exact hcalc.trans ((mul_le_mul_of_nonneg_left hqL_ge (by dsimp [ε]; linarith)).trans
    (by simpa [mul_comm, mul_left_comm, mul_assoc] using hsum_avg))

/-- Exponential lower-tail bound for `wordLcsLen` below `(2 - γ₀) * m / √k`. -/
theorem wordLcs_lower_tail_fin {γ₀ : ℝ} (hγ₀_pos : 0 < γ₀) (hγ₀_le1 : γ₀ ≤ 1) :
    ∃ (c₁ K₁ M₁ : ℝ), 0 < c₁ ∧ 0 < K₁ ∧ 0 < M₁ ∧
      ∀ {m k : ℕ}, K₁ ≤ Real.sqrt (k : ℝ) → M₁ ≤ (m : ℝ) / Real.sqrt (k : ℝ) →
        (uniformWordPairMeasure m k).real
          {ω | (maskedWordLcs (fun _ _ ↦ true) ω : ℝ) ≤
            (2 - γ₀) * ((m : ℝ) / Real.sqrt (k : ℝ))} ≤
          2 * Real.exp (-c₁ * ((m : ℝ) / Real.sqrt (k : ℝ))) := by
  rcases wordLcs_block_expected_square_ge.{0} (by positivity : 0 < γ₀ / 4) with ⟨A₀, hA₀_pos, hsq⟩
  rcases hsq (by linarith : A₀ ≤ A₀ + 3) with ⟨K₁', hK₁'_pos, hsq_bound⟩
  set K₁ : ℝ := max K₁' 2
  set M₁ : ℝ := max (32 * (A₀ + 3) / γ₀ + 1) (2 ^ 20 / γ₀ ^ 2 + 16)
  set c₁ : ℝ := γ₀ ^ 2 / 768
  refine ⟨c₁, K₁, M₁, by positivity, by positivity, by positivity, ?_⟩
  intro m k hK₁ hM₁
  have hsk_ge2 : 2 ≤ Real.sqrt (k : ℝ) := (le_max_right _ _).trans hK₁
  have hk_pos : 0 < k := by
    by_contra hk0; push Not at hk0; interval_cases k
    simp at hsk_ge2; linarith
  set X : ℝ := (m : ℝ) / Real.sqrt (k : ℝ)
  have hM_lo : 32 * (A₀ + 3) / γ₀ ≤ X := by linarith [(le_max_left _ _).trans hM₁]
  have hX_big : 2 ^ 20 / γ₀ ^ 2 + 16 ≤ X := (le_max_right _ _).trans hM₁
  set μ : ℝ := maskedWordLcsMean (fun _ _ ↦ true) k
  have hμ_ge : (2 - γ₀ / 2) * X ≤ μ :=
    diag_blocks_mean_ge hγ₀_pos hγ₀_le1 hA₀_pos hsq_bound hk_pos
      ((le_max_left _ _).trans hK₁) hsk_ge2 hM_lo
  set s : ℝ := μ - (2 - γ₀) * X
  have hs_ge_X : (γ₀ / 2) * X ≤ s := by dsimp [s]; linarith
  have hs_ge_μ : (γ₀ / 4) * μ ≤ s := by
    have hμ_nn : 0 ≤ μ := maskedWordLcsMean_nonneg _ _
    have hden_pos : 0 < 2 - γ₀ / 2 := by linarith
    have hm1 : (2 - γ₀) * X ≤ (2 - γ₀) * (μ / (2 - γ₀ / 2)) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hden_pos).mpr (by linarith [hμ_ge])) (by linarith)
    have hm2 : (2 - γ₀) * (μ / (2 - γ₀ / 2)) ≤ (1 - γ₀ / 4) * μ := by
      have hcoef : (2 - γ₀) / (2 - γ₀ / 2) ≤ 1 - γ₀ / 4 := by
        rw [div_le_iff₀ hden_pos]; nlinarith [hγ₀_pos, hγ₀_le1]
      exact (show (2 - γ₀) * (μ / (2 - γ₀ / 2)) = ((2 - γ₀) / (2 - γ₀ / 2)) * μ by ring) ▸
        mul_le_mul_of_nonneg_right hcoef hμ_nn
    dsimp [s]; linarith
  have hs_thresh : 32 * Real.sqrt (μ + 1) + 6000 ≤ s := by
    have hμ_nn : 0 ≤ μ := maskedWordLcsMean_nonneg _ _
    have hsq_amgm : 32 * Real.sqrt (μ + 1) ≤ (γ₀ / 8) * (μ + 1) + 2048 / γ₀ := by
      have hpos : 0 < γ₀ / 8 := by positivity
      have hsq : 0 ≤ (Real.sqrt (μ + 1) - 128 / γ₀) ^ 2 := sq_nonneg _
      have hexp : 2 * (128 / γ₀) * Real.sqrt (μ + 1) ≤ (μ + 1) + (128 / γ₀) ^ 2 := by
        nlinarith [hsq, Real.sq_sqrt (by positivity : 0 ≤ μ + 1)]
      have hmul := mul_le_mul_of_nonneg_left hexp hpos.le
      have hl : (γ₀ / 8) * (2 * (128 / γ₀) * Real.sqrt (μ + 1)) = 32 * Real.sqrt (μ + 1) := by
        field_simp [hγ₀_pos.ne']; ring
      have hr : (γ₀ / 8) * ((μ + 1) + (128 / γ₀) ^ 2) = (γ₀ / 8) * (μ + 1) + 2048 / γ₀ := by
        field_simp [hγ₀_pos.ne']; ring
      linarith
    have hX_part : 2048 / γ₀ + 6001 ≤ (γ₀ / 4) * X := by
      have hm1 := mul_le_mul_of_nonneg_right hX_big (sq_nonneg γ₀)
      have hc1 : (2 ^ 20 / γ₀ ^ 2 + 16) * γ₀ ^ 2 = 2 ^ 20 + 16 * γ₀ ^ 2 := by
        field_simp [hγ₀_pos.ne']
      have hprod : 2 ^ 20 ≤ X * γ₀ ^ 2 := by nlinarith
      have hlhs : (2048 / γ₀ + 6001) * γ₀ = 2048 + 6001 * γ₀ := by
        rw [add_mul, div_mul_cancel₀ _ hγ₀_pos.ne']
      have hub : 2048 + 6001 * γ₀ ≤ (γ₀ / 4) * X * γ₀ := by nlinarith [hγ₀_le1, hprod]
      exact le_of_mul_le_mul_right (by linarith) hγ₀_pos
    linarith [hs_ge_μ, hs_ge_X, hsq_amgm, hX_part]
  have htail := (maskedWordLcs_mean_tails hk_pos (fun _ _ ↦ true) hs_thresh).2
  have hsub_eq : maskedWordLcsMean (fun (_ : Fin m) _ ↦ true) k - s = (2 - γ₀) * X := by
    dsimp [s, μ]; ring
  rw [hsub_eq] at htail
  refine htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  have hs_pos : 0 < s := by linarith [Real.sqrt_nonneg (μ + 1), hs_thresh]
  have hs_ge1 : 1 ≤ s := by linarith [Real.sqrt_nonneg (μ + 1), hs_thresh]
  have hμ_le_s : μ ≤ (4 / γ₀) * s := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ₀_pos]; linarith [hs_ge_μ]
  have hden : 64 * (μ + s + 1) ≤ (384 / γ₀) * s := by
    have h1 : μ + s + 1 ≤ (4 / γ₀ + 2) * s := by linarith
    have h2 : 4 / γ₀ + 2 ≤ 6 / γ₀ := by
      have h2g : 2 ≤ 2 / γ₀ := (le_div_iff₀ hγ₀_pos).mpr (by nlinarith)
      linarith [show 4 / γ₀ + 2 / γ₀ = 6 / γ₀ by ring]
    have hm := mul_le_mul_of_nonneg_right h2 hs_pos.le
    have h3 : (6 / γ₀) * s * 64 = (384 / γ₀) * s := by ring
    linarith
  have hexp_ge : c₁ * X ≤ s ^ 2 / (64 * (μ + s + 1)) := by
    have hμ_nn : 0 ≤ μ := maskedWordLcsMean_nonneg _ _
    have h1 : s ^ 2 / ((384 / γ₀) * s) ≤ s ^ 2 / (64 * (μ + s + 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have h2 : s ^ 2 / ((384 / γ₀) * s) = (γ₀ / 384) * s := by
      field_simp [hγ₀_pos.ne', hs_pos.ne']
    have h3 : c₁ * X ≤ (γ₀ / 384) * s := by
      dsimp [c₁]; nlinarith [hs_ge_X]
    linarith
  dsimp [μ] at hexp_ge
  rw [neg_div]
  linarith [hexp_ge]

end SubwordAndLowerTail


end TauCeti
