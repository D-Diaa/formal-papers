/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HypergraphRegularity.LoebProductSpace
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Keisler Fubini Theorem and Relative Conditional Independence on Loeb Product Spaces

This file establishes Keisler's Fubini theorem for sets, `ℝ≥0∞`-valued measurable functions, and
bounded real-valued measurable functions on the Loeb product space from `LoebProductSpace`, proves
that coordinate projections are measure-preserving, and derives relative conditional independence
(`LoebProduct.loeb_integral_mul_eq_condExp_mul`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace LoebProduct

section KeislerFubini

variable {m : ℕ} (V : ℕ → Fin m → Type) [∀ n t, Fintype (V n t)] [∀ n t, Nonempty (V n t)]

private lemma ennreal_eq_of_approx_intervals {a b : ℝ≥0∞}
    (h : ∀ k : ℕ, ∃ lo : ℝ≥0∞, lo ≤ a ∧ a ≤ lo + ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∧
      lo ≤ b ∧ b ≤ lo + ENNReal.ofReal (1 / ((k : ℝ) + 1))) :
    a = b := by
  have hLe : ∀ {x y : ℝ≥0∞},
      (∀ k : ℕ, x ≤ y + ENNReal.ofReal (1 / ((k : ℝ) + 1))) → x ≤ y := by
    intro x y hxy
    have hLim : Tendsto (fun k : ℕ ↦ y + ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 (y + 0)) := by
      refine tendsto_const_nhds.add ?_
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at hLim
    exact ge_of_tendsto hLim (Filter.Eventually.of_forall hxy)
  refine le_antisymm (hLe fun k ↦ ?_) (hLe fun k ↦ ?_)
  · obtain ⟨lo, _, haHi, hbLo, _⟩ := h k
    exact haHi.trans (add_le_add_left hbLo _)
  · obtain ⟨lo, haLo, _, _, hbHi⟩ := h k
    exact hbHi.trans (add_le_add_left haLo _)

lemma keisler_fubini_intSet (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    {S R : Finset (Fin m)} (hSR : S ⊆ R) (A : ∀ n, Set (Coord V R n)) :
    (∀ y, MeasurableSet (sliceSet V 𝒰 hSR (intSet V 𝒰 R A) y)) ∧
    Measurable (fun y ↦ loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR (intSet V 𝒰 R A) y)) ∧
    loebMeasure V 𝒰 h𝒰 R (intSet V 𝒰 R A) =
      ∫⁻ y, loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR (intSet V 𝒰 R A) y)
        ∂(loebMeasure V 𝒰 h𝒰 (R \ S)) := by
  classical
  let E := intSet V 𝒰 R A
  let μR := loebMeasure V 𝒰 h𝒰 R
  let μS := loebMeasure V 𝒰 h𝒰 S
  let μD := loebMeasure V 𝒰 h𝒰 (R \ S)
  let p : ∀ n, Coord V (R \ S) n → ℝ := fun n v ↦
    finProb V S n {u | (splitCoord V hSR n).symm (u, v) ∈ A n}
  let F : Space V 𝒰 (R \ S) → ℝ≥0∞ := fun y ↦ μS (sliceSet V 𝒰 hSR E y)
  have hSliceInt : ∀ y, sliceSet V 𝒰 hSR E y =
      intSet V 𝒰 S (fun n ↦ {u | (splitCoord V hSR n).symm (u, y.atStage n) ∈ A n}) := by
    intro y; ext x
    simp only [E, mem_sliceSet, mem_intSet, splitSpace_symm_atStage, Set.mem_ofPred_eq]
  have hF_eq : ∀ y, F y = ENNReal.ofReal (ultralimIcc 𝒰 (fun n ↦ p n (y.atStage n))) := fun y ↦ by
    dsimp only [F]
    rw [hSliceInt y]
    exact loebMeasure_intSet V 𝒰 h𝒰 S _
  have hSliceMeas : ∀ y, MeasurableSet (sliceSet V 𝒰 hSR E y) := fun y ↦ by
    rw [hSliceInt y]
    exact measurableSet_of_isInternal V 𝒰 S (isInternal_intSet V 𝒰 S _)
  -- Partition `Coord V (R \ S) n` into `M + 1` density buckets for each `M = k + 1`.
  let bucket (M : ℕ) (n : ℕ) (j : ℕ) : Set (Coord V (R \ S) n) :=
    if j < M then
      {v | (j : ℝ) / (M : ℝ) ≤ p n v ∧ p n v < ((j : ℝ) + 1) / (M : ℝ)}
    else
      {v | p n v = 1}
  let C (M : ℕ) (j : ℕ) : Set (Space V 𝒰 (R \ S)) :=
    intSet V 𝒰 (R \ S) (fun n ↦ bucket M n j)
  let sLo (M : ℕ) : Space V 𝒰 (R \ S) → ℝ≥0∞ := fun y ↦
    ∑ j ∈ Finset.range (M + 1), (C M j).indicator (fun _ ↦ ENNReal.ofReal ((j : ℝ) / (M : ℝ))) y
  let sHi (M : ℕ) : Space V 𝒰 (R \ S) → ℝ≥0∞ := fun y ↦
    ∑ j ∈ Finset.range (M + 1),
      (C M j).indicator (fun _ ↦ ENNReal.ofReal (((j : ℝ) + 1) / (M : ℝ))) y
  have hPart : ∀ (k : ℕ) (n : ℕ) (v : Coord V (R \ S) n),
      ∃! j, j ∈ Finset.range (k + 2) ∧ v ∈ bucket (k + 1) n j := by
    intro k n v
    set M := k + 1
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hp0 : 0 ≤ p n v := finProb_nonneg V S n _
    have hp1 : p n v ≤ 1 := finProb_le_one V S n _
    rcases hp1.eq_or_lt with hpEq | hpLt
    · refine ⟨M, ⟨Finset.mem_range.mpr (Nat.lt_succ_self M), ?_⟩, ?_⟩
      · simp [bucket, hpEq]
      · rintro j ⟨hjR, hjB⟩
        by_cases hjM : j < M
        · simp only [bucket, hjM, ↓reduceIte, mem_ofPred_eq, hpEq] at hjB
          have h1 : ((j : ℝ) + 1) / M ≤ 1 := by
            rw [div_le_one hMpos]
            exact_mod_cast Nat.succ_le_of_lt hjM
          linarith
        · have hjLe : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjR)
          omega
    · let j₀ := Nat.floor ((M : ℝ) * p n v)
      have hProdNonneg : 0 ≤ (M : ℝ) * p n v := mul_nonneg hMpos.le hp0
      have hProdLt : (M : ℝ) * p n v < M := by nlinarith
      have hj₀Lt : j₀ < M := (Nat.floor_lt hProdNonneg).mpr hProdLt
      have hj₀Le : (j₀ : ℝ) ≤ (M : ℝ) * p n v := Nat.floor_le hProdNonneg
      have hj₀Gt : (M : ℝ) * p n v < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      refine ⟨j₀, ⟨Finset.mem_range.mpr (hj₀Lt.trans (Nat.lt_succ_self M)), ?_⟩, ?_⟩
      · simp only [bucket, hj₀Lt, ↓reduceIte, mem_ofPred_eq]
        exact ⟨(div_le_iff₀ hMpos).mpr (by linarith), (lt_div_iff₀ hMpos).mpr (by linarith)⟩
      · rintro j ⟨hjR, hjB⟩
        by_cases hjM : j < M
        · simp only [bucket, hjM, ↓reduceIte, mem_ofPred_eq] at hjB
          have h1 : (j : ℝ) ≤ (M : ℝ) * p n v := by
            have := (div_le_iff₀ hMpos).mp hjB.1; linarith
          have h2 : (M : ℝ) * p n v < (j : ℝ) + 1 := by
            have := (lt_div_iff₀ hMpos).mp hjB.2; linarith
          exact (Nat.floor_eq_iff hProdNonneg).mpr ⟨h1, h2⟩ |>.symm
        · simp only [bucket, hjM, ↓reduceIte, mem_ofPred_eq] at hjB
          linarith
  have hStep : ∀ k : ℕ,
      (∀ y, sLo (k + 1) y ≤ F y ∧ F y ≤ sHi (k + 1) y ∧
        sHi (k + 1) y ≤ sLo (k + 1) y + ENNReal.ofReal (1 / ((k : ℝ) + 1))) ∧
      ∫⁻ y, sLo (k + 1) y ∂μD ≤ μR E ∧
      μR E ≤ ∫⁻ y, sHi (k + 1) y ∂μD ∧
      ∫⁻ y, sHi (k + 1) y ∂μD ≤
        ∫⁻ y, sLo (k + 1) y ∂μD + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    intro k
    set M := k + 1
    have hMcast : (M : ℝ) = (k : ℝ) + 1 := by simp [M]
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hDisjN : ∀ n, PairwiseDisjoint (Finset.range (M + 1) : Set ℕ) (bucket M n) := by
      intro n i hi j hj hij
      rw [Function.onFun, Set.disjoint_left]
      intro v hvi hvj
      obtain ⟨j₀, _, hUniq⟩ := hPart k n v
      exact hij ((hUniq i ⟨hi, hvi⟩).trans (hUniq j ⟨hj, hvj⟩).symm)
    have hCovN : ∀ n, (⋃ j ∈ Finset.range (M + 1), bucket M n j) = Set.univ := by
      intro n
      ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨j, ⟨hjR, hjB⟩, _⟩ := hPart k n v
      exact ⟨j, hjR, hjB⟩
    have hCovC : (⋃ j ∈ Finset.range (M + 1), C M j) = Set.univ := by
      rw [intSet_biUnion]
      simp_rw [hCovN]
      exact intSet_univ V 𝒰 (R \ S)
    have hDisjC : PairwiseDisjoint (Finset.range (M + 1) : Set ℕ) (C M) := by
      intro i hi j hj hij
      rw [Function.onFun, intSet_disjoint_iff]
      exact Filter.Eventually.of_forall fun n ↦ hDisjN n hi hj hij
    have hPointwise : ∀ y, sLo M y ≤ F y ∧ F y ≤ sHi M y ∧
        sHi M y ≤ sLo M y + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
      intro y
      have hyU : y ∈ ⋃ j ∈ Finset.range (M + 1), C M j := by rw [hCovC]; trivial
      rcases Set.mem_iUnion₂.mp hyU with ⟨j₀, hj₀R, hyj₀⟩
      have hNotOther : ∀ j ∈ Finset.range (M + 1), j ≠ j₀ → y ∉ C M j := fun j hj hne hyj ↦
        Set.disjoint_left.mp (hDisjC hj hj₀R hne) hyj hyj₀
      have hLoVal : sLo M y = ENNReal.ofReal ((j₀ : ℝ) / (M : ℝ)) := by
        dsimp only [sLo]
        rw [Finset.sum_eq_single j₀]
        · simp [hyj₀]
        · intro j hj hne; simp [hNotOther j hj hne]
        · intro h; exact absurd hj₀R h
      have hHiVal : sHi M y = ENNReal.ofReal (((j₀ : ℝ) + 1) / (M : ℝ)) := by
        dsimp only [sHi]
        rw [Finset.sum_eq_single j₀]
        · simp [hyj₀]
        · intro j hj hne; simp [hNotOther j hj hne]
        · intro h; exact absurd hj₀R h
      have hBnd : ∀ n, y.atStage n ∈ bucket M n j₀ →
          (j₀ : ℝ) / M ≤ p n (y.atStage n) ∧ p n (y.atStage n) ≤ ((j₀ : ℝ) + 1) / M := by
        intro n hn
        by_cases hlt : j₀ < M
        · simp only [bucket, hlt, ↓reduceIte, mem_ofPred_eq] at hn
          exact ⟨hn.1, hn.2.le⟩
        · have hj₀Eq : j₀ = M := by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₀R); omega
          simp only [bucket, hlt, ↓reduceIte, mem_ofPred_eq] at hn
          rw [hn, hj₀Eq]
          exact ⟨by rw [div_self hMpos.ne'], by rw [le_div_iff₀ hMpos]; linarith⟩
      have hT : Tendsto (fun n ↦ p n (y.atStage n)) (𝒰 : Filter ℕ)
          (𝓝 (ultralimIcc 𝒰 (fun n ↦ p n (y.atStage n)))) :=
        tendsto_ultralimIcc 𝒰 (fun n ↦ finProb_mem_Icc V S n _)
      have hEv : {n | (j₀ : ℝ) / M ≤ p n (y.atStage n) ∧
          p n (y.atStage n) ≤ ((j₀ : ℝ) + 1) / M} ∈ 𝒰 :=
        𝒰.sets_of_superset hyj₀ fun n hn ↦ hBnd n hn
      have hLimLo : (j₀ : ℝ) / M ≤ ultralimIcc 𝒰 (fun n ↦ p n (y.atStage n)) :=
        ge_of_tendsto hT (𝒰.sets_of_superset hEv fun _ h ↦ h.1)
      have hLimHi : ultralimIcc 𝒰 (fun n ↦ p n (y.atStage n)) ≤ ((j₀ : ℝ) + 1) / M :=
        le_of_tendsto hT (𝒰.sets_of_superset hEv fun _ h ↦ h.2)
      rw [hLoVal, hHiVal, hF_eq y]
      refine ⟨ENNReal.ofReal_le_ofReal hLimLo, ENNReal.ofReal_le_ofReal hLimHi, ?_⟩
      rw [add_div, ← hMcast, ENNReal.ofReal_add (by positivity) (by positivity)]
    have hIntLo : ∫⁻ y, sLo M y ∂μD =
        ∑ j ∈ Finset.range (M + 1), ENNReal.ofReal ((j : ℝ) / (M : ℝ)) * μD (C M j) := by
      rw [lintegral_finsetSum _ (fun j _ ↦
        measurable_const.indicator (measurableSet_of_isInternal V 𝒰 (R \ S)
          (isInternal_intSet V 𝒰 (R \ S) _)))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [lintegral_indicator (measurableSet_of_isInternal V 𝒰 (R \ S)
        (isInternal_intSet V 𝒰 (R \ S) _)), lintegral_const, Measure.restrict_apply_univ]
    have hIntHi : ∫⁻ y, sHi M y ∂μD =
        ∑ j ∈ Finset.range (M + 1), ENNReal.ofReal (((j : ℝ) + 1) / (M : ℝ)) * μD (C M j) := by
      rw [lintegral_finsetSum _ (fun j _ ↦
        measurable_const.indicator (measurableSet_of_isInternal V 𝒰 (R \ S)
          (isInternal_intSet V 𝒰 (R \ S) _)))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [lintegral_indicator (measurableSet_of_isInternal V 𝒰 (R \ S)
        (isInternal_intSet V 𝒰 (R \ S) _)), lintegral_const, Measure.restrict_apply_univ]
    have hFinBnd : ∀ n,
        ∑ j ∈ Finset.range (M + 1), ((j : ℝ) / M) * finProb V (R \ S) n (bucket M n j) ≤
          finProb V R n (A n) ∧
        finProb V R n (A n) ≤
          ∑ j ∈ Finset.range (M + 1), (((j : ℝ) + 1) / M) * finProb V (R \ S) n (bucket M n j) := by
      intro n
      rw [finProb_fubini V hSR n (A n)]
      have hCardPos : (0 : ℝ) < Fintype.card (Coord V (R \ S) n) :=
        Nat.cast_pos.mpr (card_coord_pos V (R \ S) n)
      have hSumPart : ∑ v : Coord V (R \ S) n, p n v =
          ∑ j ∈ Finset.range (M + 1),
            ∑ v ∈ Finset.univ.filter (fun v ↦ v ∈ bucket M n j), p n v := by
        rw [← Finset.sum_biUnion]
        · congr 1
          ext v
          simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
          obtain ⟨j, ⟨hjR, hjB⟩, _⟩ := hPart k n v
          exact ⟨j, hjR, hjB⟩
        · intro i hi j hj hij
          rw [Function.onFun, Finset.disjoint_left]
          intro v hvi hvj
          exact Set.disjoint_left.mp (hDisjN n hi hj hij)
            (Finset.mem_filter.mp hvi).2 (Finset.mem_filter.mp hvj).2
      have hCardB : ∀ j, ((Finset.univ.filter (fun v ↦ v ∈ bucket M n j)).card : ℝ) =
          (bucket M n j).ncard := fun j ↦ by
        rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
        congr 2; ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset]
      rw [hSumPart, Finset.sum_div]
      constructor
      · refine Finset.sum_le_sum fun j hj ↦ ?_
        have hEach : ∀ v ∈ Finset.univ.filter (fun v ↦ v ∈ bucket M n j),
            (j : ℝ) / M ≤ p n v := by
          intro v hv
          have hvb := (Finset.mem_filter.mp hv).2
          by_cases hlt : j < M
          · simp only [bucket, hlt, ↓reduceIte, mem_ofPred_eq] at hvb; exact hvb.1
          · have hjEq : j = M := by
              have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
            simp only [bucket, hlt, ↓reduceIte, mem_ofPred_eq] at hvb
            rw [hvb, hjEq, div_self hMpos.ne']
        calc ((j : ℝ) / M) * finProb V (R \ S) n (bucket M n j)
            = ((Finset.univ.filter (fun v ↦ v ∈ bucket M n j)).card • ((j : ℝ) / M)) /
                (Fintype.card (Coord V (R \ S) n) : ℝ) := by
              rw [finProb_eq_div, ← hCardB j, nsmul_eq_mul]; ring
          _ = (∑ _v ∈ Finset.univ.filter (fun v ↦ v ∈ bucket M n j), (j : ℝ) / M) /
                (Fintype.card (Coord V (R \ S) n) : ℝ) := by rw [Finset.sum_const]
          _ ≤ (∑ v ∈ Finset.univ.filter (fun v ↦ v ∈ bucket M n j), p n v) /
                (Fintype.card (Coord V (R \ S) n) : ℝ) := by
              exact div_le_div_of_nonneg_right (Finset.sum_le_sum hEach) hCardPos.le
      · refine Finset.sum_le_sum fun j hj ↦ ?_
        have hEach : ∀ v ∈ Finset.univ.filter (fun v ↦ v ∈ bucket M n j),
            p n v ≤ ((j : ℝ) + 1) / M := by
          intro v hv
          have hvb := (Finset.mem_filter.mp hv).2
          by_cases hlt : j < M
          · simp only [bucket, hlt, ↓reduceIte, mem_ofPred_eq] at hvb; exact hvb.2.le
          · have hjEq : j = M := by
              have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
            simp only [bucket, hlt, ↓reduceIte, mem_ofPred_eq] at hvb
            rw [hvb, hjEq, le_div_iff₀ hMpos]; linarith
        calc (∑ v ∈ Finset.univ.filter (fun v ↦ v ∈ bucket M n j), p n v) /
                (Fintype.card (Coord V (R \ S) n) : ℝ)
            ≤ (∑ _v ∈ Finset.univ.filter (fun v ↦ v ∈ bucket M n j), ((j : ℝ) + 1) / M) /
                (Fintype.card (Coord V (R \ S) n) : ℝ) :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum hEach) hCardPos.le
          _ = (((j : ℝ) + 1) / M) * finProb V (R \ S) n (bucket M n j) := by
              rw [Finset.sum_const, nsmul_eq_mul, hCardB j, finProb_eq_div]; ring
    have hTA := tendsto_ultralimIcc 𝒰 (fun n ↦ finProb_mem_Icc V R n (A n))
    have hTLo : Tendsto (fun n ↦ ∑ j ∈ Finset.range (M + 1),
        ((j : ℝ) / M) * finProb V (R \ S) n (bucket M n j)) (𝒰 : Filter ℕ)
        (𝓝 (∑ j ∈ Finset.range (M + 1), ((j : ℝ) / M) *
          ultralimIcc 𝒰 (fun n ↦ finProb V (R \ S) n (bucket M n j)))) :=
      tendsto_finsetSum _ fun j _ ↦
        tendsto_const_nhds.mul (tendsto_ultralimIcc 𝒰 fun n ↦ finProb_mem_Icc V (R \ S) n _)
    have hTHi : Tendsto (fun n ↦ ∑ j ∈ Finset.range (M + 1),
        (((j : ℝ) + 1) / M) * finProb V (R \ S) n (bucket M n j)) (𝒰 : Filter ℕ)
        (𝓝 (∑ j ∈ Finset.range (M + 1), (((j : ℝ) + 1) / M) *
          ultralimIcc 𝒰 (fun n ↦ finProb V (R \ S) n (bucket M n j)))) :=
      tendsto_finsetSum _ fun j _ ↦
        tendsto_const_nhds.mul (tendsto_ultralimIcc 𝒰 fun n ↦ finProb_mem_Icc V (R \ S) n _)
    have hLoLeR : ∫⁻ y, sLo M y ∂μD ≤ μR E := by
      rw [hIntLo, loebMeasure_intSet V 𝒰 h𝒰 R A]
      have hReal : ∑ j ∈ Finset.range (M + 1), ((j : ℝ) / M) *
            ultralimIcc 𝒰 (fun n ↦ finProb V (R \ S) n (bucket M n j)) ≤
          ultralimIcc 𝒰 (fun n ↦ finProb V R n (A n)) :=
        le_of_tendsto_of_tendsto hTLo hTA (Filter.Eventually.of_forall fun n ↦ (hFinBnd n).1)
      calc ∑ j ∈ Finset.range (M + 1), ENNReal.ofReal ((j : ℝ) / M) * μD (C M j)
          = ∑ j ∈ Finset.range (M + 1), ENNReal.ofReal (((j : ℝ) / M) *
              ultralimIcc 𝒰 (fun n ↦ finProb V (R \ S) n (bucket M n j))) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [loebMeasure_intSet V 𝒰 h𝒰 (R \ S), ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (∑ j ∈ Finset.range (M + 1), ((j : ℝ) / M) *
              ultralimIcc 𝒰 (fun n ↦ finProb V (R \ S) n (bucket M n j))) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j _
            exact mul_nonneg (by positivity)
              (ultralimIcc_mem_Icc 𝒰 (fun n ↦ finProb_mem_Icc V (R \ S) n _)).1
        _ ≤ ENNReal.ofReal (ultralimIcc 𝒰 (fun n ↦ finProb V R n (A n))) :=
            ENNReal.ofReal_le_ofReal hReal
    have hRLeHi : μR E ≤ ∫⁻ y, sHi M y ∂μD := by
      rw [hIntHi, loebMeasure_intSet V 𝒰 h𝒰 R A]
      have hReal : ultralimIcc 𝒰 (fun n ↦ finProb V R n (A n)) ≤
          ∑ j ∈ Finset.range (M + 1), (((j : ℝ) + 1) / M) *
            ultralimIcc 𝒰 (fun n ↦ finProb V (R \ S) n (bucket M n j)) :=
        le_of_tendsto_of_tendsto hTA hTHi (Filter.Eventually.of_forall fun n ↦ (hFinBnd n).2)
      calc ENNReal.ofReal (ultralimIcc 𝒰 (fun n ↦ finProb V R n (A n)))
          ≤ ENNReal.ofReal (∑ j ∈ Finset.range (M + 1), (((j : ℝ) + 1) / M) *
              ultralimIcc 𝒰 (fun n ↦ finProb V (R \ S) n (bucket M n j))) :=
            ENNReal.ofReal_le_ofReal hReal
        _ = ∑ j ∈ Finset.range (M + 1), ENNReal.ofReal ((((j : ℝ) + 1) / M) *
              ultralimIcc 𝒰 (fun n ↦ finProb V (R \ S) n (bucket M n j))) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j _
            exact mul_nonneg (by positivity)
              (ultralimIcc_mem_Icc 𝒰 (fun n ↦ finProb_mem_Icc V (R \ S) n _)).1
        _ = ∑ j ∈ Finset.range (M + 1), ENNReal.ofReal (((j : ℝ) + 1) / M) * μD (C M j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [loebMeasure_intSet V 𝒰 h𝒰 (R \ S), ENNReal.ofReal_mul (by positivity)]
    have hHiLeLo : ∫⁻ y, sHi M y ∂μD ≤
        ∫⁻ y, sLo M y ∂μD + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
      calc ∫⁻ y, sHi M y ∂μD
          ≤ ∫⁻ y, (sLo M y + ENNReal.ofReal (1 / ((k : ℝ) + 1))) ∂μD :=
            lintegral_mono fun y ↦ (hPointwise y).2.2
        _ = ∫⁻ y, sLo M y ∂μD + ∫⁻ _y, ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∂μD := by
            refine lintegral_add_right _ measurable_const
        _ = ∫⁻ y, sLo M y ∂μD + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
            rw [lintegral_const, measure_univ, mul_one]
    exact ⟨hPointwise, hLoLeR, hRLeHi, hHiLeLo⟩
  have hF_iSup : F = fun y ↦ ⨆ k : ℕ, sLo (k + 1) y := by
    ext y
    refine le_antisymm ?_ (iSup_le fun k ↦ (hStep k).1 y |>.1)
    have hLe : ∀ k : ℕ, F y ≤ (⨆ j : ℕ, sLo (j + 1) y) + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
      intro k
      calc F y ≤ sHi (k + 1) y := ((hStep k).1 y).2.1
        _ ≤ sLo (k + 1) y + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := ((hStep k).1 y).2.2
        _ ≤ (⨆ j : ℕ, sLo (j + 1) y) + ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
            add_le_add_left (le_iSup (fun j : ℕ ↦ sLo (j + 1) y) k) _
    have hLim : Tendsto (fun k : ℕ ↦ (⨆ j : ℕ, sLo (j + 1) y) +
        ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 ((⨆ j : ℕ, sLo (j + 1) y) + 0)) := by
      refine tendsto_const_nhds.add ?_
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at hLim
    exact ge_of_tendsto hLim (Filter.Eventually.of_forall hLe)
  have hFMeas : Measurable F := by
    rw [hF_iSup]
    refine Measurable.iSup fun k ↦ Finset.measurable_sum _ fun j _ ↦ ?_
    exact measurable_const.indicator
      (measurableSet_of_isInternal V 𝒰 (R \ S) (isInternal_intSet V 𝒰 (R \ S) _))
  refine ⟨hSliceMeas, hFMeas, ennreal_eq_of_approx_intervals fun k ↦ ?_⟩
  refine ⟨∫⁻ y, sLo (k + 1) y ∂μD, (hStep k).2.1, (hStep k).2.2.1.trans (hStep k).2.2.2, ?_, ?_⟩
  · exact lintegral_mono fun y ↦ ((hStep k).1 y).1
  · exact (lintegral_mono fun y ↦ ((hStep k).1 y).2.1).trans (hStep k).2.2.2

lemma keisler_fubini_generateFrom (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    {S R : Finset (Fin m)} (hSR : S ⊆ R) {E : Set (Space V 𝒰 R)}
    (hE : MeasurableSet[MeasurableSpace.generateFrom {s | IsInternal V 𝒰 R s}] E) :
    (∀ y, MeasurableSet (sliceSet V 𝒰 hSR E y)) ∧
    Measurable (fun y ↦ loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR E y)) ∧
    loebMeasure V 𝒰 h𝒰 R E =
      ∫⁻ y, loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR E y)
        ∂(loebMeasure V 𝒰 h𝒰 (R \ S)) := by
  let P : Set (Space V 𝒰 R) → Prop := fun E ↦
    (∀ y, MeasurableSet (sliceSet V 𝒰 hSR E y)) ∧
    Measurable (fun y ↦ loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR E y)) ∧
    loebMeasure V 𝒰 h𝒰 R E =
      ∫⁻ y, loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR E y)
        ∂(loebMeasure V 𝒰 h𝒰 (R \ S))
  change P E
  refine MeasurableSpace.induction_on_inter (C := fun E _ ↦ P E)
    (s := {s : Set (Space V 𝒰 R) | IsInternal V 𝒰 R s})
    rfl (isPiSystem_isInternal V 𝒰 R) ?_ ?_ ?_ ?_ E hE
  · refine ⟨fun _ ↦ MeasurableSet.empty, ?_, ?_⟩
    · simp_rw [sliceSet_empty]
      exact measurable_const
    · simp only [sliceSet_empty, measure_empty, lintegral_const, zero_mul]
  · rintro _ ⟨A, rfl⟩
    exact keisler_fubini_intSet V 𝒰 h𝒰 hSR A
  · rintro E hEm ⟨hSl, hFM, hInt⟩
    have hE' : MeasurableSet E := generateFrom_isInternal_le V 𝒰 R E hEm
    have hSlC : ∀ y, MeasurableSet (sliceSet V 𝒰 hSR Eᶜ y) := fun y ↦ (hSl y).compl
    have hVal : ∀ y, loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR Eᶜ y) =
        1 - loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR E y) := fun y ↦ by
      rw [sliceSet_compl, measure_compl (hSl y) (measure_ne_top _ _), measure_univ]
    refine ⟨hSlC, ?_, ?_⟩
    · simp_rw [hVal]
      exact measurable_const.sub hFM
    · simp_rw [hVal]
      rw [lintegral_sub hFM (by rw [← hInt]; exact measure_ne_top _ _)
          (Filter.Eventually.of_forall fun y ↦ by
            simpa only [measure_univ] using
              measure_mono (μ := loebMeasure V 𝒰 h𝒰 S) (Set.subset_univ (sliceSet V 𝒰 hSR E y))),
        lintegral_const, measure_univ, mul_one, ← hInt,
        measure_compl hE' (measure_ne_top _ _), measure_univ]
  · intro f hDisj hf hIH
    have hf' : ∀ i, MeasurableSet (f i) := fun i ↦ generateFrom_isInternal_le V 𝒰 R (f i) (hf i)
    have hSlU : ∀ y, MeasurableSet (sliceSet V 𝒰 hSR (⋃ i, f i) y) := fun y ↦ by
      rw [sliceSet_iUnion]
      exact MeasurableSet.iUnion fun i ↦ (hIH i).1 y
    have hVal : ∀ y, loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR (⋃ i, f i) y) =
        ∑' i, loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR (f i) y) := fun y ↦ by
      rw [sliceSet_iUnion, measure_iUnion]
      · intro i j hij
        rw [Function.onFun, Set.disjoint_left]
        intro x hxi hxj
        exact Set.disjoint_left.mp (hDisj hij) hxi hxj
      · exact fun i ↦ (hIH i).1 y
    refine ⟨hSlU, ?_, ?_⟩
    · simp_rw [hVal]
      exact Measurable.tsum fun i ↦ (hIH i).2.1
    · simp_rw [hVal]
      rw [lintegral_tsum (fun i ↦ (hIH i).2.1.aemeasurable), measure_iUnion hDisj hf']
      congr 1; ext i; exact (hIH i).2.2

/-- Keisler's Fubini theorem for Loeb-measurable sets. -/
theorem keisler_fubini_set (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    {S R : Finset (Fin m)} (hSR : S ⊆ R) {E : Set (Space V 𝒰 R)} (hE : MeasurableSet E) :
    (∀ᵐ y ∂(loebMeasure V 𝒰 h𝒰 (R \ S)), MeasurableSet (sliceSet V 𝒰 hSR E y)) ∧
    Measurable (fun y ↦ loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR E y)) ∧
    loebMeasure V 𝒰 h𝒰 R E =
      ∫⁻ y, loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR E y)
        ∂(loebMeasure V 𝒰 h𝒰 (R \ S)) := by
  obtain ⟨A, B, hAm, hBm, hAE, hEB, hBA0⟩ := exists_generateFrom_sandwich V 𝒰 h𝒰 R hE
  obtain ⟨hSlA, hFMA, hIntA⟩ := keisler_fubini_generateFrom V 𝒰 h𝒰 hSR hAm
  obtain ⟨_, hFMBA, hIntBA⟩ := keisler_fubini_generateFrom V 𝒰 h𝒰 hSR (hBm.diff hAm)
  have hZeroAE : ∀ᵐ y ∂(loebMeasure V 𝒰 h𝒰 (R \ S)),
      loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR (B \ A) y) = 0 := by
    change (fun y ↦ loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR (B \ A) y)) =ᵐ[_] 0
    rw [← lintegral_eq_zero_iff hFMBA, ← hIntBA, hBA0]
  have hAeMeas : ∀ᵐ y ∂(loebMeasure V 𝒰 h𝒰 (R \ S)),
      MeasurableSet (sliceSet V 𝒰 hSR E y) := by
    filter_upwards [hZeroAE] with y hy
    have hSub : sliceSet V 𝒰 hSR E y \ sliceSet V 𝒰 hSR A y ⊆ sliceSet V 𝒰 hSR (B \ A) y := by
      intro x hx
      exact ⟨hEB hx.1, hx.2⟩
    have hDiffMeas : MeasurableSet (sliceSet V 𝒰 hSR E y \ sliceSet V 𝒰 hSR A y) :=
      measurableSet_of_loebMeasure_eq_zero V 𝒰 h𝒰 S (measure_mono_null hSub hy)
    have hSubAE : sliceSet V 𝒰 hSR A y ⊆ sliceSet V 𝒰 hSR E y := fun _ hx ↦ hAE hx
    have hEq : sliceSet V 𝒰 hSR E y =
        sliceSet V 𝒰 hSR A y ∪ (sliceSet V 𝒰 hSR E y \ sliceSet V 𝒰 hSR A y) :=
      (Set.union_sdiff_cancel hSubAE).symm
    rw [hEq]
    exact (hSlA y).union hDiffMeas
  have hAeEq : (fun y ↦ loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR E y)) =ᵐ[loebMeasure V 𝒰 h𝒰 (R \ S)]
      (fun y ↦ loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR A y)) := by
    filter_upwards [hZeroAE] with y hy
    have hSub : sliceSet V 𝒰 hSR E y \ sliceSet V 𝒰 hSR A y ⊆ sliceSet V 𝒰 hSR (B \ A) y :=
      fun x hx ↦ ⟨hEB hx.1, hx.2⟩
    have hDiff0 : loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR E y \ sliceSet V 𝒰 hSR A y) = 0 :=
      measure_mono_null hSub hy
    have hSubAE : sliceSet V 𝒰 hSR A y ⊆ sliceSet V 𝒰 hSR E y := fun _ hx ↦ hAE hx
    have hEq : sliceSet V 𝒰 hSR E y =
        sliceSet V 𝒰 hSR A y ∪ (sliceSet V 𝒰 hSR E y \ sliceSet V 𝒰 hSR A y) :=
      (Set.union_sdiff_cancel hSubAE).symm
    refine le_antisymm ?_ (measure_mono hSubAE)
    calc loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR E y)
        = loebMeasure V 𝒰 h𝒰 S
            (sliceSet V 𝒰 hSR A y ∪ (sliceSet V 𝒰 hSR E y \ sliceSet V 𝒰 hSR A y)) :=
          congrArg _ hEq
      _ ≤ loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR A y) +
            loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR E y \ sliceSet V 𝒰 hSR A y) :=
          measure_union_le _ _
      _ = loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR A y) := by rw [hDiff0, add_zero]
  have hMeas : Measurable (fun y ↦ loebMeasure V 𝒰 h𝒰 S (sliceSet V 𝒰 hSR E y)) :=
    measurable_of_ae_eq_loeb V 𝒰 h𝒰 (R \ S) hFMA hAeEq
  have hEqAE : loebMeasure V 𝒰 h𝒰 R E = loebMeasure V 𝒰 h𝒰 R A := by
    refine le_antisymm ?_ (measure_mono hAE)
    calc loebMeasure V 𝒰 h𝒰 R E
        = loebMeasure V 𝒰 h𝒰 R (A ∪ (E \ A)) := congrArg _ (Set.union_sdiff_cancel hAE).symm
      _ ≤ loebMeasure V 𝒰 h𝒰 R A + loebMeasure V 𝒰 h𝒰 R (E \ A) := measure_union_le _ _
      _ = loebMeasure V 𝒰 h𝒰 R A := by
          rw [measure_mono_null (Set.sdiff_subset_sdiff_left hEB) hBA0, add_zero]
  refine ⟨hAeMeas, hMeas, ?_⟩
  rw [hEqAE, hIntA, lintegral_congr_ae hAeEq.symm]

/-- Keisler's Fubini theorem for `ℝ≥0∞`-valued Loeb-measurable functions. -/
theorem keisler_fubini_lintegral (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    {S R : Finset (Fin m)} (hSR : S ⊆ R) {f : Space V 𝒰 R → ℝ≥0∞} (hf : Measurable f) :
    (∀ᵐ y ∂(loebMeasure V 𝒰 h𝒰 (R \ S)),
      Measurable (fun x ↦ f ((splitSpace V 𝒰 hSR).symm (x, y)))) ∧
    Measurable (fun y ↦ ∫⁻ x, f ((splitSpace V 𝒰 hSR).symm (x, y))
      ∂(loebMeasure V 𝒰 h𝒰 S)) ∧
    ∫⁻ z, f z ∂(loebMeasure V 𝒰 h𝒰 R) =
      ∫⁻ y, (∫⁻ x, f ((splitSpace V 𝒰 hSR).symm (x, y)) ∂(loebMeasure V 𝒰 h𝒰 S))
        ∂(loebMeasure V 𝒰 h𝒰 (R \ S)) := by
  let μR := loebMeasure V 𝒰 h𝒰 R
  let μS := loebMeasure V 𝒰 h𝒰 S
  let μD := loebMeasure V 𝒰 h𝒰 (R \ S)
  have hSimple : ∀ g : SimpleFunc (Space V 𝒰 R) ℝ≥0∞,
      (∀ᵐ y ∂μD, Measurable (fun x ↦ g ((splitSpace V 𝒰 hSR).symm (x, y)))) ∧
      Measurable (fun y ↦ ∫⁻ x, g ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS) ∧
      ∫⁻ z, g z ∂μR = ∫⁻ y, (∫⁻ x, g ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS) ∂μD := by
    intro g
    refine SimpleFunc.induction ?_ ?_ g
    · intro c E hE
      obtain ⟨hAe, hM, hInt⟩ := keisler_fubini_set V 𝒰 h𝒰 hSR hE
      let p : SimpleFunc (Space V 𝒰 R) ℝ≥0∞ :=
        (SimpleFunc.const (Space V 𝒰 R) c).piecewise E hE (SimpleFunc.const (Space V 𝒰 R) 0)
      have hInd : ∀ y, (fun x ↦ p ((splitSpace V 𝒰 hSR).symm (x, y))) =
          (sliceSet V 𝒰 hSR E y).indicator (fun _ ↦ c) := by
        intro y; ext x
        by_cases hx : (splitSpace V 𝒰 hSR).symm (x, y) ∈ E <;> simp [p, hx, mem_sliceSet]
      have hLint : (fun y ↦ ∫⁻ x, p ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS) =ᵐ[μD]
          (fun y ↦ c * μS (sliceSet V 𝒰 hSR E y)) := by
        filter_upwards [hAe] with y hy
        rw [hInd y, lintegral_indicator hy, lintegral_const, Measure.restrict_apply_univ]
      have hLHS : ∫⁻ z, p z ∂μR = c * μR E := by
        have hEq : (fun z ↦ p z) = E.indicator (fun _ ↦ c) := by
          ext z; by_cases hz : z ∈ E <;> simp [p, hz]
        rw [hEq, lintegral_indicator hE, lintegral_const, Measure.restrict_apply_univ]
      refine ⟨?_, ?_, ?_⟩
      · filter_upwards [hAe] with y hy
        change Measurable (fun x ↦ p ((splitSpace V 𝒰 hSR).symm (x, y)))
        rw [hInd y]
        exact measurable_const.indicator hy
      · exact measurable_of_ae_eq_loeb V 𝒰 h𝒰 (R \ S) (measurable_const.mul hM) hLint
      · change ∫⁻ z, p z ∂μR = ∫⁻ y, ∫⁻ x, p ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS ∂μD
        rw [hLHS, hInt, ← lintegral_const_mul c hM, lintegral_congr_ae hLint.symm]
    · intro g₁ g₂ _ ih₁ ih₂
      obtain ⟨hAe₁, hM₁, hInt₁⟩ := ih₁
      obtain ⟨hAe₂, hM₂, hInt₂⟩ := ih₂
      have hAeSum : (fun y ↦ ∫⁻ x, (g₁ + g₂) ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS) =ᵐ[μD]
          (fun y ↦ (∫⁻ x, g₁ ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS) +
            (∫⁻ x, g₂ ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS)) := by
        filter_upwards [hAe₁, hAe₂] with y hy₁ hy₂
        exact lintegral_add_left hy₁ _
      refine ⟨?_, ?_, ?_⟩
      · filter_upwards [hAe₁, hAe₂] with y hy₁ hy₂
        exact hy₁.add hy₂
      · exact measurable_of_ae_eq_loeb V 𝒰 h𝒰 (R \ S) (hM₁.add hM₂) hAeSum
      · simp_rw [FunLike.coe_add, Pi.add_apply]
        rw [lintegral_add_left g₁.measurable, hInt₁, hInt₂, ← lintegral_add_left hM₁]
        exact lintegral_congr_ae hAeSum.symm
  let g := SimpleFunc.eapprox f
  have hAeAll : ∀ᵐ y ∂μD, ∀ n, Measurable (fun x ↦ g n ((splitSpace V 𝒰 hSR).symm (x, y))) :=
    ae_all_iff.mpr fun n ↦ (hSimple (g n)).1
  have hAeMeas : ∀ᵐ y ∂μD, Measurable (fun x ↦ f ((splitSpace V 𝒰 hSR).symm (x, y))) := by
    filter_upwards [hAeAll] with y hy
    have hEq : (fun x ↦ f ((splitSpace V 𝒰 hSR).symm (x, y))) =
        fun x ↦ ⨆ n, g n ((splitSpace V 𝒰 hSR).symm (x, y)) := by
      ext x; exact (SimpleFunc.iSup_eapprox_apply hf _).symm
    rw [hEq]
    exact Measurable.iSup hy
  have hAeSup : (fun y ↦ ∫⁻ x, f ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS) =ᵐ[μD]
      (fun y ↦ ⨆ n, ∫⁻ x, g n ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS) := by
    filter_upwards [hAeAll] with y hy
    have hEq : (fun x ↦ f ((splitSpace V 𝒰 hSR).symm (x, y))) =
        fun x ↦ ⨆ n, g n ((splitSpace V 𝒰 hSR).symm (x, y)) := by
      ext x; exact (SimpleFunc.iSup_eapprox_apply hf _).symm
    rw [hEq, lintegral_iSup hy (fun a b hab x ↦ SimpleFunc.monotone_eapprox f hab _)]
  have hMeas : Measurable (fun y ↦ ∫⁻ x, f ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS) :=
    measurable_of_ae_eq_loeb V 𝒰 h𝒰 (R \ S)
      (Measurable.iSup fun n ↦ (hSimple (g n)).2.1) hAeSup
  refine ⟨hAeMeas, hMeas, ?_⟩
  calc ∫⁻ z, f z ∂μR
      = ∫⁻ z, ⨆ n, (g n : Space V 𝒰 R → ℝ≥0∞) z ∂μR := by
        congr 1; ext z; exact (SimpleFunc.iSup_eapprox_apply hf z).symm
    _ = ⨆ n, ∫⁻ z, g n z ∂μR :=
        lintegral_iSup (fun n ↦ (g n).measurable)
          (fun a b hab z ↦ SimpleFunc.monotone_eapprox f hab z)
    _ = ⨆ n, ∫⁻ y, (∫⁻ x, g n ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS) ∂μD := by
        congr 1; ext n; exact (hSimple (g n)).2.2
    _ = ∫⁻ y, (⨆ n, ∫⁻ x, g n ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS) ∂μD :=
        (lintegral_iSup (fun n ↦ (hSimple (g n)).2.1)
          (fun a b hab y ↦ lintegral_mono fun x ↦ SimpleFunc.monotone_eapprox f hab _)).symm
    _ = ∫⁻ y, (∫⁻ x, f ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS) ∂μD :=
        lintegral_congr_ae hAeSup.symm

/-- Keisler's Fubini theorem for bounded real-valued Loeb-measurable functions. -/
theorem keisler_fubini_integral (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    {S R : Finset (Fin m)} (hSR : S ⊆ R) {f : Space V 𝒰 R → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    (∀ᵐ y ∂(loebMeasure V 𝒰 h𝒰 (R \ S)),
      Measurable (fun x ↦ f ((splitSpace V 𝒰 hSR).symm (x, y)))) ∧
    ∫ z, f z ∂(loebMeasure V 𝒰 h𝒰 R) =
      ∫ y, (∫ x, f ((splitSpace V 𝒰 hSR).symm (x, y)) ∂(loebMeasure V 𝒰 h𝒰 S))
        ∂(loebMeasure V 𝒰 h𝒰 (R \ S)) := by
  let μR := loebMeasure V 𝒰 h𝒰 R
  let μS := loebMeasure V 𝒰 h𝒰 S
  let μD := loebMeasure V 𝒰 h𝒰 (R \ S)
  let fp : Space V 𝒰 R → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (f z)
  let fn : Space V 𝒰 R → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (-f z)
  have hfpM : Measurable fp := ENNReal.measurable_ofReal.comp hf
  have hfnM : Measurable fn := ENNReal.measurable_ofReal.comp hf.neg
  obtain ⟨hAeP, hMP, hIntP⟩ := keisler_fubini_lintegral V 𝒰 h𝒰 hSR hfpM
  obtain ⟨hAeN, hMN, hIntN⟩ := keisler_fubini_lintegral V 𝒰 h𝒰 hSR hfnM
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.arbitrary _))
  have hfpBnd : ∀ z, fp z ≤ ENNReal.ofReal C := fun z ↦
    ENNReal.ofReal_le_ofReal ((le_abs_self (f z)).trans (hC z))
  have hfnBnd : ∀ z, fn z ≤ ENNReal.ofReal C := fun z ↦
    ENNReal.ofReal_le_ofReal ((neg_le_abs (f z)).trans (hC z))
  have hSlicePFin : ∀ y, ∫⁻ x, fp ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS < ⊤ := fun y ↦ by
    calc ∫⁻ x, fp ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS
        ≤ ∫⁻ _x, ENNReal.ofReal C ∂μS := lintegral_mono fun x ↦ hfpBnd _
      _ = ENNReal.ofReal C := by rw [lintegral_const, measure_univ, mul_one]
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hSliceNFin : ∀ y, ∫⁻ x, fn ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS < ⊤ := fun y ↦ by
    calc ∫⁻ x, fn ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS
        ≤ ∫⁻ _x, ENNReal.ofReal C ∂μS := lintegral_mono fun x ↦ hfnBnd _
      _ = ENNReal.ofReal C := by rw [lintegral_const, measure_univ, mul_one]
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hAeMeas : ∀ᵐ y ∂μD, Measurable (fun x ↦ f ((splitSpace V 𝒰 hSR).symm (x, y))) := by
    filter_upwards [hAeP, hAeN] with y hyp hyn
    have hDecomp : (fun x ↦ f ((splitSpace V 𝒰 hSR).symm (x, y))) =
        fun x ↦ (fp ((splitSpace V 𝒰 hSR).symm (x, y))).toReal -
          (fn ((splitSpace V 𝒰 hSR).symm (x, y))).toReal := by
      ext x
      simp only [fp, fn]
      rcases le_total 0 (f ((splitSpace V 𝒰 hSR).symm (x, y))) with h | h
      · rw [ENNReal.toReal_ofReal h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h),
          ENNReal.toReal_zero, sub_zero]
      · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero,
          ENNReal.toReal_ofReal (neg_nonneg.mpr h), zero_sub, neg_neg]
    rw [hDecomp]
    exact hyp.ennreal_toReal.sub hyn.ennreal_toReal
  have hfInt : Integrable f μR :=
    Integrable.of_bound hf.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hC z)
  have hSliceEq : ∀ᵐ y ∂μD,
      ∫ x, f ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS =
      (∫⁻ x, fp ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS).toReal -
        (∫⁻ x, fn ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS).toReal := by
    filter_upwards [hAeMeas] with y hy
    have hIntY : Integrable (fun x ↦ f ((splitSpace V 𝒰 hSR).symm (x, y))) μS :=
      Integrable.of_bound hy.aestronglyMeasurable C
        (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC _)
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hIntY
  have hIntP_toReal : Integrable
      (fun y ↦ (∫⁻ x, fp ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS).toReal) μD := by
    refine Integrable.of_bound hMP.ennreal_toReal.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    have hLe : ∫⁻ x, fp ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS ≤ ENNReal.ofReal C := by
      calc ∫⁻ x, fp ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS
          ≤ ∫⁻ _x, ENNReal.ofReal C ∂μS := lintegral_mono fun x ↦ hfpBnd _
        _ = ENNReal.ofReal C := by rw [lintegral_const, measure_univ, mul_one]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLe).trans_eq (ENNReal.toReal_ofReal hC0)
  have hIntN_toReal : Integrable
      (fun y ↦ (∫⁻ x, fn ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS).toReal) μD := by
    refine Integrable.of_bound hMN.ennreal_toReal.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    have hLe : ∫⁻ x, fn ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS ≤ ENNReal.ofReal C := by
      calc ∫⁻ x, fn ((splitSpace V 𝒰 hSR).symm (x, y)) ∂μS
          ≤ ∫⁻ _x, ENNReal.ofReal C ∂μS := lintegral_mono fun x ↦ hfnBnd _
        _ = ENNReal.ofReal C := by rw [lintegral_const, measure_univ, mul_one]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLe).trans_eq (ENNReal.toReal_ofReal hC0)
  refine ⟨hAeMeas, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfInt, integral_congr_ae hSliceEq,
    integral_sub hIntP_toReal hIntN_toReal,
    integral_toReal hMP.aemeasurable (Filter.Eventually.of_forall hSlicePFin),
    integral_toReal hMN.aemeasurable (Filter.Eventually.of_forall hSliceNFin),
    ← hIntP, ← hIntN]

end KeislerFubini

section ProjectionsAndIndependence

variable {m : ℕ} (V : ℕ → Fin m → Type) [∀ n t, Fintype (V n t)] [∀ n t, Nonempty (V n t)]

lemma measurable_projSub (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    {S R : Finset (Fin m)} (hSR : S ⊆ R) :
    Measurable (projSub V 𝒰 hSR) := by
  have hGenMeas : ∀ {A : Set (Space V 𝒰 S)},
      MeasurableSet[MeasurableSpace.generateFrom {s | IsInternal V 𝒰 S s}] A →
      MeasurableSet[MeasurableSpace.generateFrom {s | IsInternal V 𝒰 R s}]
        (projSub V 𝒰 hSR ⁻¹' A) := by
    intro A hA
    induction hA with
    | basic s hs =>
      rcases hs with ⟨B, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        (isInternal_intSet V 𝒰 R (fun n ↦ projCoord V hSR n ⁻¹' B n))
    | empty => exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom _)
    | compl s _ ih => exact ih.compl
    | iUnion f _ ih =>
      rw [Set.preimage_iUnion]
      exact MeasurableSet.iUnion ih
  have hGenEq : ∀ {A : Set (Space V 𝒰 S)},
      MeasurableSet[MeasurableSpace.generateFrom {s | IsInternal V 𝒰 S s}] A →
      loebMeasure V 𝒰 h𝒰 R (projSub V 𝒰 hSR ⁻¹' A) = loebMeasure V 𝒰 h𝒰 S A := by
    intro A hA
    obtain ⟨_, _, hFub⟩ := keisler_fubini_generateFrom V 𝒰 h𝒰 hSR (hGenMeas hA)
    simp_rw [sliceSet_preimage_projSub] at hFub
    rw [hFub, lintegral_const, measure_univ, mul_one]
  intro E hE
  obtain ⟨A, B, hAm, hBm, hAE, hEB, hBA0⟩ := exists_generateFrom_sandwich V 𝒰 h𝒰 S hE
  have hDiff0 : loebMeasure V 𝒰 h𝒰 R (projSub V 𝒰 hSR ⁻¹' E \ projSub V 𝒰 hSR ⁻¹' A) = 0 := by
    refine measure_mono_null (Set.sdiff_subset_sdiff_left (Set.preimage_mono hEB)) ?_
    rw [← Set.preimage_sdiff, hGenEq (hBm.diff hAm), hBA0]
  have hEq : projSub V 𝒰 hSR ⁻¹' E =
      projSub V 𝒰 hSR ⁻¹' A ∪ (projSub V 𝒰 hSR ⁻¹' E \ projSub V 𝒰 hSR ⁻¹' A) :=
    (Set.union_sdiff_cancel (Set.preimage_mono hAE)).symm
  rw [hEq]
  exact (generateFrom_isInternal_le V 𝒰 R _ (hGenMeas hAm)).union
    (measurableSet_of_loebMeasure_eq_zero V 𝒰 h𝒰 R hDiff0)

lemma loebMeasure_preimage_projSub (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    {S R : Finset (Fin m)} (hSR : S ⊆ R) {E : Set (Space V 𝒰 S)} (hE : MeasurableSet E) :
    loebMeasure V 𝒰 h𝒰 R (projSub V 𝒰 hSR ⁻¹' E) = loebMeasure V 𝒰 h𝒰 S E := by
  obtain ⟨_, _, hFub⟩ := keisler_fubini_set V 𝒰 h𝒰 hSR (measurable_projSub V 𝒰 h𝒰 hSR hE)
  simp_rw [sliceSet_preimage_projSub] at hFub
  rw [hFub, lintegral_const, measure_univ, mul_one]

lemma measurePreserving_projSub (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    {S R : Finset (Fin m)} (hSR : S ⊆ R) :
    MeasurePreserving (projSub V 𝒰 hSR) (loebMeasure V 𝒰 h𝒰 R) (loebMeasure V 𝒰 h𝒰 S) := by
  refine ⟨measurable_projSub V 𝒰 h𝒰 hSR, ?_⟩
  ext E hE
  rw [Measure.map_apply (measurable_projSub V 𝒰 h𝒰 hSR) hE,
    loebMeasure_preimage_projSub V 𝒰 h𝒰 hSR hE]

lemma measurable_projFull (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) :
    Measurable (projFull V 𝒰 S) :=
  measurable_projSub V 𝒰 h𝒰 (Finset.subset_univ S)

lemma measurePreserving_projFull (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) :
    MeasurePreserving (projFull V 𝒰 S) (loebFullMeasure V 𝒰 h𝒰) (loebMeasure V 𝒰 h𝒰 S) :=
  measurePreserving_projSub V 𝒰 h𝒰 (Finset.subset_univ S)

lemma loebMeasure_preimage_projFull (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) {E : Set (Space V 𝒰 S)} (hE : MeasurableSet E) :
    loebFullMeasure V 𝒰 h𝒰 (projFull V 𝒰 S ⁻¹' E) = loebMeasure V 𝒰 h𝒰 S E :=
  loebMeasure_preimage_projSub V 𝒰 h𝒰 (Finset.subset_univ S) hE

/-- The coordinate sub-σ-algebra on `FullSpace V 𝒰` induced by `projFull V 𝒰 S`. -/
@[instance_reducible]
noncomputable def subSigma (𝒰 : Ultrafilter ℕ) (S : Finset (Fin m)) :
    MeasurableSpace (FullSpace V 𝒰) :=
  (instMeasurableSpaceSpace V 𝒰 S).comap (projFull V 𝒰 S)

/-- The sub-σ-algebra generated by all proper subsets of `S`. -/
@[instance_reducible]
noncomputable def ssubSigma (𝒰 : Ultrafilter ℕ) (S : Finset (Fin m)) :
    MeasurableSpace (FullSpace V 𝒰) :=
  ⨆ T ∈ S.ssubsets, subSigma V 𝒰 T

lemma subSigma_le_full (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) :
    subSigma V 𝒰 S ≤ instMeasurableSpaceSpace V 𝒰 Finset.univ :=
  (measurable_projFull V 𝒰 h𝒰 S).comap_le

lemma subSigma_mono (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    {S R : Finset (Fin m)} (hSR : S ⊆ R) :
    subSigma V 𝒰 S ≤ subSigma V 𝒰 R := by
  have hComp : projFull V 𝒰 S = projSub V 𝒰 hSR ∘ projFull V 𝒰 R := rfl
  rw [subSigma, hComp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_projSub V 𝒰 h𝒰 hSR).comap_le

lemma ssubSigma_le_subSigma (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) :
    ssubSigma V 𝒰 S ≤ subSigma V 𝒰 S :=
  iSup₂_le fun _ hT ↦ subSigma_mono V 𝒰 h𝒰 (Finset.mem_ssubsets.mp hT).1

lemma ssubSigma_le_full (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) :
    ssubSigma V 𝒰 S ≤ instMeasurableSpaceSpace V 𝒰 Finset.univ :=
  (ssubSigma_le_subSigma V 𝒰 h𝒰 S).trans (subSigma_le_full V 𝒰 h𝒰 S)

lemma subSigma_empty (𝒰 : Ultrafilter ℕ) : subSigma V 𝒰 ∅ = ⊥ := by
  refine le_antisymm ?_ bot_le
  rintro _ ⟨s, _, rfl⟩
  have hSub : Subsingleton (Space V 𝒰 ∅) := ⟨fun x y ↦ by
    ext n t; exact (Finset.notMem_empty t.1 t.2).elim⟩
  rcases Set.subsingleton_of_subsingleton.eq_empty_or_singleton (s := s) with rfl | ⟨a, rfl⟩
  · exact @MeasurableSet.empty _ ⊥
  · have hEq : projFull V 𝒰 ∅ ⁻¹' {a} = Set.univ := by
      ext ω
      exact ⟨fun _ ↦ trivial, fun _ ↦ Subsingleton.elim _ _⟩
    rw [hEq]
    exact @MeasurableSet.univ _ ⊥

lemma subSigma_le_ssubSigma (𝒰 : Ultrafilter ℕ) {T S : Finset (Fin m)} (hTS : T ⊂ S) :
    subSigma V 𝒰 T ≤ ssubSigma V 𝒰 S :=
  le_iSup₂ (f := fun U (_ : U ∈ S.ssubsets) ↦ subSigma V 𝒰 U) T (Finset.mem_ssubsets.mpr hTS)

lemma ssubSigma_eq_iSup_strictSub (𝒰 : Ultrafilter ℕ) (S : Finset (Fin m)) :
    ssubSigma V 𝒰 S =
      ⨆ T : {T : Finset (Fin m) // 1 ≤ T.card ∧ T ⊂ S}, subSigma V 𝒰 T.1 := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun T hT ↦ ?_
    have hTS : T ⊂ S := Finset.mem_ssubsets.mp hT
    by_cases hEmpty : T = ∅
    · subst hEmpty; rw [subSigma_empty]; exact bot_le
    · have hCard : 1 ≤ T.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
      exact le_iSup (f := fun U : {U : Finset (Fin m) // 1 ≤ U.card ∧ U ⊂ S} ↦ subSigma V 𝒰 U.1)
        ⟨T, hCard, hTS⟩
  · exact iSup_le fun T ↦ subSigma_le_ssubSigma V 𝒰 T.2.2

lemma measurableSet_subSigma_of_isInternal (𝒰 : Ultrafilter ℕ) (S : Finset (Fin m))
    {E : Set (Space V 𝒰 S)} (hE : IsInternal V 𝒰 S E) :
    MeasurableSet[subSigma V 𝒰 S] (projFull V 𝒰 S ⁻¹' E) :=
  ⟨E, measurableSet_of_isInternal V 𝒰 S hE, rfl⟩

lemma exists_internal_cover_of_subSigma_null (𝒰 : Ultrafilter ℕ)
    (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop) (S : Finset (Fin m))
    {N : Set (FullSpace V 𝒰)} (hNm : MeasurableSet[subSigma V 𝒰 S] N)
    (hN0 : loebFullMeasure V 𝒰 h𝒰 N = 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ I : ℕ → Set (Space V 𝒰 S),
      (∀ j, IsInternal V 𝒰 S (I j)) ∧
      N ⊆ ⋃ j, projFull V 𝒰 S ⁻¹' I j ∧
      ∑' j, loebMeasure V 𝒰 h𝒰 S (I j) < ε := by
  rcases hNm with ⟨M, hMm, rfl⟩
  have hM0 : loebMeasure V 𝒰 h𝒰 S M = 0 := by
    rwa [← loebMeasure_preimage_projFull V 𝒰 h𝒰 S hMm]
  obtain ⟨I, hInt, hCov, hSum⟩ := exists_internal_cover_of_null V 𝒰 h𝒰 S hM0 hε
  refine ⟨I, hInt, ?_, hSum⟩
  rw [← Set.preimage_iUnion]
  exact Set.preimage_mono hCov

/-- Any measurable function on a comapped σ-algebra along a map with a right inverse factors
measurably through the map. -/
lemma exists_factor_of_measurable_comap {Ω α β : Type*} {mα : MeasurableSpace α}
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {p : Ω → α} {sec : α → Ω} (hSec : ∀ a, p (sec a) = a)
    {f : Ω → β} (hf : @Measurable Ω β (mα.comap p) _ f) :
    @Measurable α β mα _ (f ∘ sec) ∧ ∀ ω, f ω = (f ∘ sec) (p ω) := by
  constructor
  · intro t ht
    rcases hf ht with ⟨s, hsm, hsEq⟩
    have hPre : (f ∘ sec) ⁻¹' t = s := by
      ext a
      change sec a ∈ f ⁻¹' t ↔ a ∈ s
      rw [← hsEq, Set.mem_preimage, hSec a]
    rwa [hPre]
  · intro ω
    rcases hf (measurableSet_singleton (f ω)) with ⟨s, _, hsEq⟩
    have h1 : p ω ∈ s := by
      have : ω ∈ f ⁻¹' {f ω} := rfl
      rwa [← hsEq] at this
    have h2 : sec (p ω) ∈ f ⁻¹' {f ω} := by
      rw [← hsEq, Set.mem_preimage, hSec (p ω)]
      exact h1
    exact h2.symm

/-- Relative conditional independence on the Loeb product space: integrating a bounded
`subSigma S`-measurable function against a product of bounded `subSigma (R i)`-measurable functions
with `¬ (S ⊆ R i)` is unchanged by replacing `f` with `μ[f | ssubSigma S]`. -/
theorem loeb_integral_mul_eq_condExp_mul
    (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) {ι : Type*} (I : Finset ι) (R : ι → Finset (Fin m))
    (hnot : ∀ i ∈ I, ¬ (S ⊆ R i))
    {f : FullSpace V 𝒰 → ℝ}
    (hf_meas : @Measurable _ _ (subSigma V 𝒰 S) _ f)
    (hf_bdd : ∃ C, ∀ ω, |f ω| ≤ C)
    {h : ι → FullSpace V 𝒰 → ℝ}
    (hh_meas : ∀ i ∈ I, @Measurable _ _ (subSigma V 𝒰 (R i)) _ (h i))
    (hh_bdd : ∀ i ∈ I, ∃ C, ∀ ω, |h i ω| ≤ C) :
    ∫ ω, f ω * ∏ i ∈ I, h i ω ∂(loebFullMeasure V 𝒰 h𝒰) =
      ∫ ω, (loebFullMeasure V 𝒰 h𝒰)[f | ssubSigma V 𝒰 S] ω *
        ∏ i ∈ I, h i ω ∂(loebFullMeasure V 𝒰 h𝒰) := by
  classical
  let μ := loebFullMeasure V 𝒰 h𝒰
  let μS := loebMeasure V 𝒰 h𝒰 S
  let μD := loebMeasure V 𝒰 h𝒰 (Finset.univ \ S)
  have hmSS_le : ssubSigma V 𝒰 S ≤ instMeasurableSpaceSpace V 𝒰 Finset.univ :=
    ssubSigma_le_full V 𝒰 h𝒰 S
  obtain ⟨Cf, hCf⟩ := hf_bdd
  have hCf0 : 0 ≤ Cf := (abs_nonneg _).trans (hCf (Classical.arbitrary _))
  -- Pick uniform bounds for `h i` on `I`.
  have hBoundAll : ∃ Ch : ι → ℝ, (∀ i ∈ I, 0 ≤ Ch i) ∧ ∀ i ∈ I, ∀ ω, |h i ω| ≤ Ch i := by
    refine ⟨fun i ↦ if hi : i ∈ I then max 0 (hh_bdd i hi).choose else 0, ?_, ?_⟩
    · intro i hi; simp [hi]
    · intro i hi ω
      simp only [hi, ↓reduceDIte]
      exact ((hh_bdd i hi).choose_spec ω).trans (le_max_right 0 _)
  obtain ⟨Ch, hCh0, hCh⟩ := hBoundAll
  let g : FullSpace V 𝒰 → ℝ := μ[f | ssubSigma V 𝒰 S]
  have hf_measFull : Measurable f := hf_meas.mono (subSigma_le_full V 𝒰 h𝒰 S) le_rfl
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_measFull.aestronglyMeasurable Cf
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hCf ω)
  -- Clamp `g` to `[-Cf, Cf]` so it is everywhere bounded while remaining `ssubSigma`-measurable.
  let g' : FullSpace V 𝒰 → ℝ := fun ω ↦ max (-Cf) (min Cf (g ω))
  have hg_ae_bdd : ∀ᵐ ω ∂μ, |g ω| ≤ Cf := by
    have hUpper : g ≤ᵐ[μ] fun _ ↦ Cf := by
      have hC_eq : μ[fun _ : FullSpace V 𝒰 ↦ Cf | ssubSigma V 𝒰 S] = fun _ ↦ Cf :=
        condExp_const hmSS_le Cf
      rw [← hC_eq]
      exact condExp_mono hf_int (integrable_const Cf)
        (Filter.Eventually.of_forall fun ω ↦ (le_abs_self (f ω)).trans (hCf ω))
    have hLower : (fun _ ↦ -Cf) ≤ᵐ[μ] g := by
      have hC_eq : μ[fun _ : FullSpace V 𝒰 ↦ -Cf | ssubSigma V 𝒰 S] = fun _ ↦ -Cf :=
        condExp_const hmSS_le (-Cf)
      rw [← hC_eq]
      exact condExp_mono (integrable_const (-Cf)) hf_int
        (Filter.Eventually.of_forall fun ω ↦ (abs_le.mp (hCf ω)).1)
    filter_upwards [hUpper, hLower] with ω hu hl
    exact abs_le.mpr ⟨hl, hu⟩
  have hg'_ae : g' =ᵐ[μ] g := by
    filter_upwards [hg_ae_bdd] with ω hω
    rcases abs_le.mp hω with ⟨hl, hu⟩
    simp [g', min_eq_right hu, max_eq_right hl]
  have hg'_bdd : ∀ ω, |g' ω| ≤ Cf := fun ω ↦ by
    rw [abs_le]
    refine ⟨le_max_left (-Cf) _, max_le (by linarith) (min_le_left Cf _)⟩
  have hg'_measSS : @Measurable _ _ (ssubSigma V 𝒰 S) _ g' := by
    have hgM : @Measurable _ _ (ssubSigma V 𝒰 S) _ g := stronglyMeasurable_condExp.measurable
    exact measurable_const.max (measurable_const.min hgM)
  have hg'_measS : @Measurable _ _ (subSigma V 𝒰 S) _ g' :=
    hg'_measSS.mono (ssubSigma_le_subSigma V 𝒰 h𝒰 S) le_rfl
  have hg'_measFull : Measurable g' := hg'_measSS.mono hmSS_le le_rfl
  -- Factor `f`, `g'`, and each `h i` through their coordinate projections.
  obtain ⟨fS_meas, hfS_eq⟩ := exists_factor_of_measurable_comap
    (projSub_secSub V 𝒰 (Finset.subset_univ S)) hf_meas
  obtain ⟨gS_meas, hgS_eq⟩ := exists_factor_of_measurable_comap
    (projSub_secSub V 𝒰 (Finset.subset_univ S)) hg'_measS
  let fS : Space V 𝒰 S → ℝ := f ∘ secSub V 𝒰 (Finset.subset_univ S)
  let gS : Space V 𝒰 S → ℝ := g' ∘ secSub V 𝒰 (Finset.subset_univ S)
  let hR : ∀ i, Space V 𝒰 (R i) → ℝ := fun i ↦ h i ∘ secSub V 𝒰 (Finset.subset_univ (R i))
  have hhR_meas : ∀ i ∈ I, Measurable (hR i) := fun i hi ↦
    (exists_factor_of_measurable_comap
      (projSub_secSub V 𝒰 (Finset.subset_univ (R i))) (hh_meas i hi)).1
  have hhR_eq : ∀ i ∈ I, ∀ ω, h i ω = hR i (projFull V 𝒰 (R i) ω) := fun i hi ↦
    (exists_factor_of_measurable_comap
      (projSub_secSub V 𝒰 (Finset.subset_univ (R i))) (hh_meas i hi)).2
  -- Product measurability and boundedness on `FullSpace V 𝒰`.
  have hProdMeas : Measurable (fun ω ↦ ∏ i ∈ I, h i ω) :=
    Finset.measurable_prod I fun i hi ↦ (hh_meas i hi).mono (subSigma_le_full V 𝒰 h𝒰 (R i)) le_rfl
  have hProdBnd : ∀ ω, |∏ i ∈ I, h i ω| ≤ ∏ i ∈ I, Ch i := fun ω ↦ by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i hi ↦ hCh i hi ω)
  have hEqRHS : ∫ ω, g ω * ∏ i ∈ I, h i ω ∂μ = ∫ ω, g' ω * ∏ i ∈ I, h i ω ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hg'_ae] with ω hω
    rw [hω]
  rw [hEqRHS]
  -- Apply Keisler Fubini to both sides.
  have hFubL := (keisler_fubini_integral V 𝒰 h𝒰 (Finset.subset_univ S)
    (f := fun ω ↦ f ω * ∏ i ∈ I, h i ω) (hf_measFull.mul hProdMeas)
    (C := Cf * ∏ i ∈ I, Ch i) (fun ω ↦ by
      rw [abs_mul]
      exact mul_le_mul (hCf ω) (hProdBnd ω) (abs_nonneg _) hCf0)).2
  have hFubR := (keisler_fubini_integral V 𝒰 h𝒰 (Finset.subset_univ S)
    (f := fun ω ↦ g' ω * ∏ i ∈ I, h i ω) (hg'_measFull.mul hProdMeas)
    (C := Cf * ∏ i ∈ I, Ch i) (fun ω ↦ by
      rw [abs_mul]
      exact mul_le_mul (hg'_bdd ω) (hProdBnd ω) (abs_nonneg _) hCf0)).2
  change ∫ ω, f ω * ∏ i ∈ I, h i ω ∂(loebMeasure V 𝒰 h𝒰 Finset.univ) =
    ∫ ω, g' ω * ∏ i ∈ I, h i ω ∂(loebMeasure V 𝒰 h𝒰 Finset.univ)
  rw [hFubL, hFubR]
  -- Show that for `μD`-a.e. `y`, the `y`-slice of `∏ i ∈ I, h i` pulls back to an
  -- `ssubSigma`-measurable function of `ω`, allowing `condExp_mul_of_stronglyMeasurable_right`.
  have hSliceGood : ∀ i ∈ I, ∀ᵐ y ∂μD,
      Measurable (fun u : Space V 𝒰 (R i ∩ S) ↦
        hR i ((splitSpace V 𝒰 (Finset.inter_subset_left (s₁ := R i) (s₂ := S))).symm
          (u, projSub V 𝒰 (sdiff_inter_subset_univ_sdiff S (R i)) y))) := by
    intro i hi
    have hFubI := (keisler_fubini_integral V 𝒰 h𝒰
      (Finset.inter_subset_left (s₁ := R i) (s₂ := S)) (hhR_meas i hi)
      (C := Ch i) (fun z ↦ hCh i hi _)).1
    exact (measurePreserving_projSub V 𝒰 h𝒰
      (sdiff_inter_subset_univ_sdiff S (R i))).quasiMeasurePreserving.ae hFubI
  have hAllGood : ∀ᵐ y ∂μD, ∀ i ∈ I,
      Measurable (fun u : Space V 𝒰 (R i ∩ S) ↦
        hR i ((splitSpace V 𝒰 (Finset.inter_subset_left (s₁ := R i) (s₂ := S))).symm
          (u, projSub V 𝒰 (sdiff_inter_subset_univ_sdiff S (R i)) y))) := by
    have hSet : ∀ᵐ y ∂μD, ∀ i ∈ (I : Set ι),
        Measurable (fun u : Space V 𝒰 (R i ∩ S) ↦
          hR i ((splitSpace V 𝒰 (Finset.inter_subset_left (s₁ := R i) (s₂ := S))).symm
            (u, projSub V 𝒰 (sdiff_inter_subset_univ_sdiff S (R i)) y))) :=
      (ae_ball_iff I.countable_toSet).mpr hSliceGood
    filter_upwards [hSet] with y hy i hi
    exact hy i hi
  refine integral_congr_ae ?_
  filter_upwards [hAllGood] with y hy
  let ψS : Space V 𝒰 S → ℝ := fun x ↦
    ∏ i ∈ I, h i ((splitSpace V 𝒰 (Finset.subset_univ S)).symm (x, y))
  let Ψ : FullSpace V 𝒰 → ℝ := fun ω ↦ ψS (projFull V 𝒰 S ω)
  have hΨ_eq : ∀ ω, Ψ ω = ∏ i ∈ I,
      hR i ((splitSpace V 𝒰 (Finset.inter_subset_left (s₁ := R i) (s₂ := S))).symm
        (projFull V 𝒰 (R i ∩ S) ω,
         projSub V 𝒰 (sdiff_inter_subset_univ_sdiff S (R i)) y)) := by
    intro ω
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hhR_eq i hi, projFull_splitSpace_symm_eq V 𝒰 S (R i), projSub_projFull]
  have hΨ_measSS : @Measurable _ _ (ssubSigma V 𝒰 S) _ Ψ := by
    have hEqFun : Ψ = fun ω ↦ ∏ i ∈ I,
        hR i ((splitSpace V 𝒰 (Finset.inter_subset_left (s₁ := R i) (s₂ := S))).symm
          (projFull V 𝒰 (R i ∩ S) ω,
           projSub V 𝒰 (sdiff_inter_subset_univ_sdiff S (R i)) y)) := funext hΨ_eq
    rw [hEqFun]
    have hFactorM : ∀ i ∈ I, @Measurable _ _ (ssubSigma V 𝒰 S) _
        (fun ω ↦ hR i ((splitSpace V 𝒰 (Finset.inter_subset_left (s₁ := R i) (s₂ := S))).symm
          (projFull V 𝒰 (R i ∩ S) ω,
           projSub V 𝒰 (sdiff_inter_subset_univ_sdiff S (R i)) y))) := by
      intro i hi
      have hSub : R i ∩ S ∈ S.ssubsets := by
        rw [Finset.mem_ssubsets, Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.inter_subset_right, fun hEq ↦ hnot i hi ?_⟩
        rw [← hEq]
        exact Finset.inter_subset_left
      have hCompM : @Measurable _ _ (subSigma V 𝒰 (R i ∩ S)) _
          (fun ω ↦ hR i ((splitSpace V 𝒰 (Finset.inter_subset_left (s₁ := R i) (s₂ := S))).symm
            (projFull V 𝒰 (R i ∩ S) ω,
             projSub V 𝒰 (sdiff_inter_subset_univ_sdiff S (R i)) y))) :=
        (hy i hi).comp (comap_measurable (projFull V 𝒰 (R i ∩ S)))
      exact hCompM.mono (le_iSup₂ (f := fun T _ ↦ subSigma V 𝒰 T) (R i ∩ S) hSub) le_rfl
    have hProdSS : ∀ (J : Finset ι) (F : ι → FullSpace V 𝒰 → ℝ),
        (∀ i ∈ J, @Measurable _ _ (ssubSigma V 𝒰 S) _ (F i)) →
        @Measurable _ _ (ssubSigma V 𝒰 S) _ (fun ω ↦ ∏ i ∈ J, F i ω) := by
      intro J F hF
      induction J using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty]
        exact @measurable_const ℝ (FullSpace V 𝒰) _ (ssubSigma V 𝒰 S) 1
      | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (hF a (Finset.mem_insert_self a s)).mul
          (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    exact hProdSS I _ hFactorM
  have hΨ_measFull : Measurable Ψ := hΨ_measSS.mono hmSS_le le_rfl
  have hΨ_bdd : ∀ ω, |Ψ ω| ≤ ∏ i ∈ I, Ch i := fun ω ↦ hProdBnd _
  have hfΨ_int : Integrable (f * Ψ) μ :=
    Integrable.of_bound (hf_measFull.mul hΨ_measFull).aestronglyMeasurable (Cf * ∏ i ∈ I, Ch i)
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hCf ω) (hΨ_bdd ω) (abs_nonneg _) hCf0)
  have hψS_meas : Measurable ψS := by
    have hEqFun : ψS = fun x ↦ ∏ i ∈ I,
        hR i ((splitSpace V 𝒰 (Finset.inter_subset_left (s₁ := R i) (s₂ := S))).symm
          (projSub V 𝒰 Finset.inter_subset_right x,
           projSub V 𝒰 (sdiff_inter_subset_univ_sdiff S (R i)) y)) := by
      ext x
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [hhR_eq i hi, projFull_splitSpace_symm_eq V 𝒰 S (R i)]
    rw [hEqFun]
    exact Finset.measurable_prod I fun i hi ↦
      (hy i hi).comp (measurable_projSub V 𝒰 h𝒰 Finset.inter_subset_right)
  have hMapS : μ.map (projFull V 𝒰 S) = μS := (measurePreserving_projFull V 𝒰 h𝒰 S).map_eq
  have hPullL : ∫ x, f ((splitSpace V 𝒰 (Finset.subset_univ S)).symm (x, y)) * ψS x ∂μS =
      ∫ ω, f ω * Ψ ω ∂μ := by
    have hEqX : (fun x ↦ f ((splitSpace V 𝒰 (Finset.subset_univ S)).symm (x, y)) * ψS x) =
        fun x ↦ fS x * ψS x := by
      ext x; rw [hfS_eq, projSub_splitSpace_symm]
    rw [hEqX, ← hMapS, integral_map (f := fun x ↦ fS x * ψS x)
      (measurable_projFull V 𝒰 h𝒰 S).aemeasurable
      (fS_meas.mul hψS_meas).aestronglyMeasurable]
    congr 1; ext ω; exact congrArg (· * Ψ ω) (hfS_eq ω).symm
  have hPullR : ∫ x, g' ((splitSpace V 𝒰 (Finset.subset_univ S)).symm (x, y)) * ψS x ∂μS =
      ∫ ω, g' ω * Ψ ω ∂μ := by
    have hEqX : (fun x ↦ g' ((splitSpace V 𝒰 (Finset.subset_univ S)).symm (x, y)) * ψS x) =
        fun x ↦ gS x * ψS x := by
      ext x; rw [hgS_eq, projSub_splitSpace_symm]
    rw [hEqX, ← hMapS, integral_map (f := fun x ↦ gS x * ψS x)
      (measurable_projFull V 𝒰 h𝒰 S).aemeasurable
      (gS_meas.mul hψS_meas).aestronglyMeasurable]
    congr 1; ext ω; exact congrArg (· * Ψ ω) (hgS_eq ω).symm
  change ∫ x, f ((splitSpace V 𝒰 (Finset.subset_univ S)).symm (x, y)) * ψS x ∂μS =
    ∫ x, g' ((splitSpace V 𝒰 (Finset.subset_univ S)).symm (x, y)) * ψS x ∂μS
  rw [hPullL, hPullR]
  calc ∫ ω, f ω * Ψ ω ∂μ
      = ∫ ω, μ[f * Ψ | ssubSigma V 𝒰 S] ω ∂μ := (integral_condExp hmSS_le).symm
    _ = ∫ ω, (g * Ψ) ω ∂μ :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_right
          hΨ_measSS.stronglyMeasurable hfΨ_int hf_int)
    _ = ∫ ω, g' ω * Ψ ω ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hg'_ae] with ω hω
        simp [hω]

end ProjectionsAndIndependence

end LoebProduct
