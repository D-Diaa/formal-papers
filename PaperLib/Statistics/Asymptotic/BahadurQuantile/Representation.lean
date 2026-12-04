module

public import PaperLib.Statistics.Asymptotic.BahadurQuantile.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Cdf

/-!
# Bahadur (1966) Strong Representation Theorem for Sample Quantiles

This module proves Bahadur's (1966) almost-sure strong representation theorem
(`ProbabilityTheory.bahadur_quantile_representation`) by combining the Step 1 Hoeffding bound
from `PaperLib.Statistics.Asymptotic.BahadurQuantile.Basic` with a Bernstein grid-oscillation
estimate on `O(n ^ (1 / 4))` grid points, local monotonicity of `upperExceedCount` and `cdf`,
and a second-order Taylor remainder bound.

## Main declarations

* `ProbabilityTheory.bahadur_quantile_representation` — Bahadur (1966) almost-sure representation
  with remainder `O(log n / n ^ (1 / 4))`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma abs_upperExceed_add_cdf_eq_sum {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (n : ℕ) (t ξ : ℝ) (ω : Ω) :
    |(upperExceedCount X t n ω - upperExceedCount X ξ n ω) + (n : ℝ) * (cdf μ t - cdf μ ξ)| =
      |∑ i ∈ Finset.range n,
        ((Set.Ioc (min ξ t) (max ξ t)).indicator (1 : ℝ → ℝ) (X i ω) -
          μ.real (Set.Ioc (min ξ t) (max ξ t)))| := by
  let s : Set ℝ := Set.Ioc (min ξ t) (max ξ t)
  have hμ_s : μ.real s = |cdf μ t - cdf μ ξ| := by
    rw [μ.measureReal_Ioc_eq_cdf_sub min_le_max]
    rcases le_total ξ t with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, abs_of_nonneg (sub_nonneg.mpr (monotone_cdf μ hle))]
    · rw [min_eq_right hle, max_eq_left hle, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (monotone_cdf μ hle))]
  rcases le_total ξ t with hle | hle
  · have hs_eq : s = Set.Ioc ξ t := by dsimp only [s]; rw [min_eq_left hle, max_eq_right hle]
    have hpt (i : ℕ) : (Set.Ioi ξ).indicator (1 : ℝ → ℝ) (X i ω) -
        (Set.Ioi t).indicator (1 : ℝ → ℝ) (X i ω) = s.indicator (1 : ℝ → ℝ) (X i ω) := by
      rw [hs_eq]
      by_cases h1 : ξ < X i ω
      · by_cases h2 : X i ω ≤ t
        · rw [Set.indicator_of_mem (show X i ω ∈ Set.Ioi ξ from h1),
            Set.indicator_of_notMem (show X i ω ∉ Set.Ioi t from not_lt.mpr h2),
            Set.indicator_of_mem (show X i ω ∈ Set.Ioc ξ t from ⟨h1, h2⟩), sub_zero]
        · have h2' : t < X i ω := lt_of_not_ge h2
          rw [Set.indicator_of_mem (show X i ω ∈ Set.Ioi ξ from h1),
            Set.indicator_of_mem (show X i ω ∈ Set.Ioi t from h2'),
            Set.indicator_of_notMem (show X i ω ∉ Set.Ioc ξ t from fun h ↦ h2 h.2), sub_self]
      · have h2 : ¬ t < X i ω := fun h ↦ h1 (hle.trans_lt h)
        rw [Set.indicator_of_notMem (show X i ω ∉ Set.Ioi ξ from h1),
          Set.indicator_of_notMem (show X i ω ∉ Set.Ioi t from h2),
          Set.indicator_of_notMem (show X i ω ∉ Set.Ioc ξ t from fun h ↦ h1 h.1), sub_zero]
    have hsum_ind : upperExceedCount X ξ n ω - upperExceedCount X t n ω =
        ∑ i ∈ Finset.range n, s.indicator (1 : ℝ → ℝ) (X i ω) := by
      rw [upperExceedCount_def, upperExceedCount_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hpt i
    have hμ_eq : μ.real s = cdf μ t - cdf μ ξ := by
      rw [hμ_s, abs_of_nonneg (sub_nonneg.mpr (monotone_cdf μ hle))]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← hsum_ind, hμ_eq, ← abs_neg]
    congr 1; ring
  · have hs_eq : s = Set.Ioc t ξ := by dsimp only [s]; rw [min_eq_right hle, max_eq_left hle]
    have hpt (i : ℕ) : (Set.Ioi t).indicator (1 : ℝ → ℝ) (X i ω) -
        (Set.Ioi ξ).indicator (1 : ℝ → ℝ) (X i ω) = s.indicator (1 : ℝ → ℝ) (X i ω) := by
      rw [hs_eq]
      by_cases h1 : t < X i ω
      · by_cases h2 : X i ω ≤ ξ
        · rw [Set.indicator_of_mem (show X i ω ∈ Set.Ioi t from h1),
            Set.indicator_of_notMem (show X i ω ∉ Set.Ioi ξ from not_lt.mpr h2),
            Set.indicator_of_mem (show X i ω ∈ Set.Ioc t ξ from ⟨h1, h2⟩), sub_zero]
        · have h2' : ξ < X i ω := lt_of_not_ge h2
          rw [Set.indicator_of_mem (show X i ω ∈ Set.Ioi t from h1),
            Set.indicator_of_mem (show X i ω ∈ Set.Ioi ξ from h2'),
            Set.indicator_of_notMem (show X i ω ∉ Set.Ioc t ξ from fun h ↦ h2 h.2), sub_self]
      · have h2 : ¬ ξ < X i ω := fun h ↦ h1 (hle.trans_lt h)
        rw [Set.indicator_of_notMem (show X i ω ∉ Set.Ioi t from h1),
          Set.indicator_of_notMem (show X i ω ∉ Set.Ioi ξ from h2),
          Set.indicator_of_notMem (show X i ω ∉ Set.Ioc t ξ from fun h ↦ h1 h.1), sub_zero]
    have hsum_ind : upperExceedCount X t n ω - upperExceedCount X ξ n ω =
        ∑ i ∈ Finset.range n, s.indicator (1 : ℝ → ℝ) (X i ω) := by
      rw [upperExceedCount_def, upperExceedCount_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hpt i
    have hμ_eq : μ.real s = -(cdf μ t - cdf μ ξ) := by
      rw [hμ_s, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (monotone_cdf μ hle))]
      ring
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← hsum_ind, hμ_eq]
    congr 1; ring

private lemma sqrt_log_le_log {x : ℝ} (hx : 1 ≤ x) : √x ≤ x := by
  have hx0 : 0 ≤ x := by linarith
  have hsq : √x ^ 2 = x := Real.sq_sqrt hx0
  have h1 : 1 ≤ √x := by
    by_contra hlt
    push Not at hlt
    nlinarith [Real.sqrt_nonneg x]
  nlinarith

private lemma step2_step_bound {n : ℕ} {m L' a k : ℝ} (hnR : 0 < (n : ℝ))
    (hlog : 1 ≤ Real.log (n : ℝ)) (hm : 0 < m) (hL' : 0 < L') (hk : (n : ℝ) ^ (1 / 4 : ℝ) ≤ k)
    (ha : a = (2 / m) * √(Real.log (n : ℝ) / (n : ℝ))) :
    (n : ℝ) * (L' * (a / k)) ≤ L' * (2 / m) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) := by
  have hlog0 : 0 ≤ Real.log (n : ℝ) := by linarith
  have hnr4 : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hnR _
  have hsq_n : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = √(n : ℝ) := by
    rw [← Real.rpow_add hnR, Real.sqrt_eq_rpow]
    norm_num
  have hsqrt_le : √(Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := sqrt_log_le_log hlog
  have hn_a : (n : ℝ) * a = (2 / m) * √(n : ℝ) * √(Real.log (n : ℝ)) := by
    rw [ha, Real.sqrt_div hlog0]
    have hs : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnR.le
    have hmul : (n : ℝ) * ((2 / m) * (√(Real.log (n : ℝ)) / √(n : ℝ))) =
        (2 / m) * ((√(n : ℝ) * √(n : ℝ)) / √(n : ℝ)) * √(Real.log (n : ℝ)) := by
      rw [hs]; ring
    rw [hmul, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hnR).ne']
  have hna_nn : 0 ≤ L' * ((n : ℝ) * a) := by
    rw [hn_a]
    have h1 : 0 ≤ (2 / m) * √(n : ℝ) * √(Real.log (n : ℝ)) :=
      mul_nonneg (mul_nonneg (div_nonneg zero_le_two hm.le) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    exact mul_nonneg hL'.le h1
  calc (n : ℝ) * (L' * (a / k))
      = L' * ((n : ℝ) * a) / k := by ring
    _ ≤ L' * ((n : ℝ) * a) / (n : ℝ) ^ (1 / 4 : ℝ) :=
        div_le_div_of_nonneg_left hna_nn hnr4 hk
    _ = L' * (2 / m) * (√(n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) * √(Real.log (n : ℝ)) := by
        rw [hn_a]; ring
    _ = L' * (2 / m) * (n : ℝ) ^ (1 / 4 : ℝ) * √(Real.log (n : ℝ)) := by
        rw [← hsq_n, mul_div_cancel_right₀ _ hnr4.ne']
    _ ≤ L' * (2 / m) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) := by gcongr

private lemma bahadur_step2_oscillation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {p δ m : ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    (hreg : IsSmoothAtQuantile μ p) (hδ_pos : 0 < δ) (hm_pos : 0 < m) :
    ∃ K > 0, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ∀ x : ℝ, |x - μ.quantile p| ≤ (2 / m) * √(Real.log (n : ℝ) / (n : ℝ)) →
        |(upperExceedCount X x n ω - upperExceedCount X (μ.quantile p) n ω) +
          (n : ℝ) * (cdf μ x - cdf μ (μ.quantile p))| ≤
          K * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) := by
  set ξ := μ.quantile p
  rcases (isSmoothAtQuantile_def μ p).mp hreg with
    ⟨_, a', b', ha', hb', f, _, hderiv', _, _, _, ⟨Mf, hMf⟩, _⟩
  set L' : ℝ := max Mf 1
  have hL'_pos : 0 < L' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hL'_ge_Mf : Mf ≤ L' := le_max_left _ _
  have hdist'_pos : 0 < min (ξ - a') (b' - ξ) := lt_min (sub_pos.mpr ha') (sub_pos.mpr hb')
  let δ' : ℝ := min δ (min (ξ - a') (b' - ξ) / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (half_pos hdist'_pos)
  have hδ'_ab' : Set.Icc (ξ - δ') (ξ + δ') ⊆ Set.Ioo a' b' := fun x hx ↦ by
    have h1 : δ' ≤ (ξ - a') / 2 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
    have h2 : δ' ≤ (b' - ξ) / 2 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
    exact ⟨by linarith [hx.1, ha'], by linarith [hx.2, hb']⟩
  have hlip_pair : ∀ x y : ℝ, x ∈ Set.Icc (ξ - δ') (ξ + δ') → y ∈ Set.Icc (ξ - δ') (ξ + δ') →
      |cdf μ y - cdf μ x| ≤ L' * |y - x| := fun x y hx hy ↦ by
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · have hsub : Set.Icc x y ⊆ Set.Ioo a' b' :=
        fun z hz ↦ hδ'_ab' ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
      have hcont : ContinuousOn (cdf μ) (Set.Icc x y) :=
        fun z hz ↦ (hderiv' z (hsub hz)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (cdf μ) f hlt hcont
        (fun z hz ↦ hderiv' z (hsub (Set.Ioo_subset_Icc_self hz)))
      have hdiff : cdf μ y - cdf μ x = f c * (y - x) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      rw [hdiff, abs_mul]
      exact mul_le_mul_of_nonneg_right
        ((hMf c (hsub (Set.Ioo_subset_Icc_self hc))).trans hL'_ge_Mf) (abs_nonneg _)
    · simp
    · have hsub : Set.Icc y x ⊆ Set.Ioo a' b' :=
        fun z hz ↦ hδ'_ab' ⟨hy.1.trans hz.1, hz.2.trans hx.2⟩
      have hcont : ContinuousOn (cdf μ) (Set.Icc y x) :=
        fun z hz ↦ (hderiv' z (hsub hz)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (cdf μ) f hgt hcont
        (fun z hz ↦ hderiv' z (hsub (Set.Ioo_subset_Icc_self hz)))
      have hdiff : cdf μ x - cdf μ y = f c * (x - y) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
      rw [abs_sub_comm, hdiff, abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right
        ((hMf c (hsub (Set.Ioo_subset_Icc_self hc))).trans hL'_ge_Mf) (abs_nonneg _)
  let a_n (n : ℕ) : ℝ := (2 / m) * √(Real.log (n : ℝ) / (n : ℝ))
  let k_n (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1 / 4 : ℝ)⌉₊
  let B : ℝ := 4 * √(2 * L' / m) + 8
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  let K : ℝ := B + 2 * L' * (2 / m)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK_pos, ?_⟩
  let E (n : ℕ) : Set Ω :=
    {ω | ∃ r ∈ Finset.Icc (-(k_n n : ℤ)) (k_n n : ℤ),
      let t : ℝ := ξ + (r : ℝ) * (a_n n / (k_n n : ℝ))
      B * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) ≤
        |(upperExceedCount X t n ω - upperExceedCount X ξ n ω) +
          (n : ℝ) * (cdf μ t - cdf μ ξ)|}
  have ha_tendsto : Tendsto a_n atTop (𝓝 0) := by
    simpa [a_n] using tendsto_sqrt_log_div_zero.const_mul (2 / m)
  have hE_bound : ∀ᶠ n : ℕ in atTop,
      P.real (E n) ≤ 10 * Real.exp (-2 * Real.log (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 16,
      ha_tendsto.eventually (gt_mem_nhds hδ'_pos)] with n hn16 ha_lt
    have hn_pos : 0 < n := by omega
    have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hn16R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have he : Real.exp 1 ≤ 16 := by linarith [Real.exp_one_lt_three]
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (he.trans hn16R)
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge1
    have hnr4_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hnR_pos _
    have hnr4_ge2 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [← h16]
      exact Real.rpow_le_rpow (by norm_num) hn16R (by norm_num)
    have hk_ge : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (k_n n : ℝ) := Nat.le_ceil _
    have hk_pos : (0 : ℝ) < (k_n n : ℝ) := lt_of_lt_of_le hnr4_pos hk_ge
    have hk_le : (k_n n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one hnr4_pos.le).le
    have hcard_Icc : ((Finset.Icc (-(k_n n : ℤ)) (k_n n : ℤ)).card : ℝ) ≤
        5 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Int.card_Icc]
      have hsub : ((k_n n : ℤ) + 1 - -(k_n n : ℤ)).toNat = 2 * k_n n + 1 := by omega
      rw [hsub]
      push_cast
      linarith
    let fE (r : ℤ) : Set Ω :=
      {ω | B * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) ≤
        |(upperExceedCount X (ξ + (r : ℝ) * (a_n n / (k_n n : ℝ))) n ω -
            upperExceedCount X ξ n ω) +
          (n : ℝ) * (cdf μ (ξ + (r : ℝ) * (a_n n / (k_n n : ℝ))) - cdf μ ξ)|}
    have hunion : P.real (E n) ≤
        ∑ r ∈ Finset.Icc (-(k_n n : ℤ)) (k_n n : ℤ), P.real (fE r) := by
      have hsub : E n ⊆ ⋃ r ∈ Finset.Icc (-(k_n n : ℤ)) (k_n n : ℤ), fE r := by
        intro ω hω
        rcases hω with ⟨r, hr, hge⟩
        exact Set.mem_biUnion hr hge
      calc P.real (E n)
          ≤ P.real (⋃ r ∈ Finset.Icc (-(k_n n : ℤ)) (k_n n : ℤ), fE r) :=
              measureReal_mono hsub (measure_ne_top P _)
        _ ≤ ∑ r ∈ Finset.Icc (-(k_n n : ℤ)) (k_n n : ℤ), P.real (fE r) :=
            measureReal_biUnion_finset_le (Finset.Icc (-(k_n n : ℤ)) (k_n n : ℤ)) fE
    let β : ℝ := B * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ)
    have hβ_pos : 0 < β := by dsimp only [β]; positivity
    have hsq_n : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = √(n : ℝ) := by
      rw [← Real.rpow_add hnR_pos, Real.sqrt_eq_rpow]
      norm_num
    have hnr4_le_sqrt : (n : ℝ) ^ (1 / 4 : ℝ) ≤ √(n : ℝ) := by
      have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
      calc (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hge1 hnr4_pos.le
        _ = √(n : ℝ) := hsq_n
    have hn_a : (n : ℝ) * a_n n = (2 / m) * √(n : ℝ) * √(Real.log (n : ℝ)) := by
      dsimp only [a_n]
      rw [Real.sqrt_div hlog_pos.le]
      have hs : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnR_pos.le
      have hmul : (n : ℝ) * ((2 / m) * (√(Real.log (n : ℝ)) / √(n : ℝ))) =
          (2 / m) * ((√(n : ℝ) * √(n : ℝ)) / √(n : ℝ)) * √(Real.log (n : ℝ)) := by
        rw [hs]; ring
      rw [hmul, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hnR_pos).ne']
    have hsqrt_le_log : √(Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := sqrt_log_le_log hlog_ge1
    have hB_quad : 12 * L' / m + 2 * B ≤ B ^ 2 := by
      have hsqrt_sq : √(2 * L' / m) ^ 2 = 2 * L' / m := Real.sq_sqrt (by positivity)
      have hsqrt_nn : 0 ≤ √(2 * L' / m) := Real.sqrt_nonneg _
      have hexpand : B ^ 2 - (12 * L' / m + 2 * B) =
          16 * (2 * L' / m) + 56 * √(2 * L' / m) + 48 - 12 * L' / m := by
        dsimp only [B]
        calc (4 * √(2 * L' / m) + 8) ^ 2 - (12 * L' / m + 2 * (4 * √(2 * L' / m) + 8))
            = 16 * √(2 * L' / m) ^ 2 + 56 * √(2 * L' / m) + 48 - 12 * L' / m := by ring
          _ = 16 * (2 * L' / m) + 56 * √(2 * L' / m) + 48 - 12 * L' / m := by rw [hsqrt_sq]
      have hnonneg : 0 ≤ 16 * (2 * L' / m) + 56 * √(2 * L' / m) + 48 - 12 * L' / m := by
        have h1 : 0 ≤ 20 * L' / m := by positivity
        nlinarith [show 16 * (2 * L' / m) - 12 * L' / m = 20 * L' / m by ring]
      linarith
    have hβ_sq : β ^ 2 = B ^ 2 * √(n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
      dsimp only [β]
      calc (B * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ)) ^ 2
          = B ^ 2 * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) *
              (Real.log (n : ℝ)) ^ 2 := by ring
        _ = B ^ 2 * √(n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by rw [hsq_n]
    have hterm : ∀ r ∈ Finset.Icc (-(k_n n : ℤ)) (k_n n : ℤ),
        P.real (fE r) ≤ 2 * Real.exp (-3 * Real.log (n : ℝ)) := fun r hr ↦ by
      set t : ℝ := ξ + (r : ℝ) * (a_n n / (k_n n : ℝ))
      have hr_abs : |(r : ℝ)| ≤ (k_n n : ℝ) := by
        rw [Finset.mem_Icc] at hr; rw [abs_le]
        exact ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩
      have ha_nn : 0 ≤ a_n n := by dsimp only [a_n]; positivity
      have ht_dist : |t - ξ| ≤ a_n n := by
        have h1 : t - ξ = (r : ℝ) * (a_n n / (k_n n : ℝ)) := by dsimp only [t]; ring
        rw [h1, abs_mul, abs_of_nonneg (div_nonneg ha_nn hk_pos.le)]
        calc |(r : ℝ)| * (a_n n / (k_n n : ℝ))
            ≤ (k_n n : ℝ) * (a_n n / (k_n n : ℝ)) :=
              mul_le_mul_of_nonneg_right hr_abs (div_nonneg ha_nn hk_pos.le)
          _ = a_n n := mul_div_cancel₀ _ hk_pos.ne'
      have ht_mem : t ∈ Set.Icc (ξ - δ') (ξ + δ') := by
        have habs := abs_le.mp (ht_dist.trans ha_lt.le)
        exact ⟨by linarith, by linarith⟩
      have hξ_mem : ξ ∈ Set.Icc (ξ - δ') (ξ + δ') := ⟨by linarith, by linarith⟩
      let s : Set ℝ := Set.Ioc (min ξ t) (max ξ t)
      have hμ_s : μ.real s = |cdf μ t - cdf μ ξ| := by
        rw [μ.measureReal_Ioc_eq_cdf_sub min_le_max]
        rcases le_total ξ t with hle | hle
        · rw [min_eq_left hle, max_eq_right hle,
            abs_of_nonneg (sub_nonneg.mpr (monotone_cdf μ hle))]
        · rw [min_eq_right hle, max_eq_left hle, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (monotone_cdf μ hle))]
      have hμ_s_le : μ.real s ≤ L' * a_n n := by
        rw [hμ_s]
        exact (hlip_pair ξ t hξ_mem ht_mem).trans (mul_le_mul_of_nonneg_left ht_dist hL'_pos.le)
      have hcongr : fE r = {ω | β ≤ |∑ i ∈ Finset.range n,
            (s.indicator (1 : ℝ → ℝ) (X i ω) - μ.real s)|} := by
        ext ω
        change β ≤ |(upperExceedCount X t n ω - upperExceedCount X ξ n ω) +
            (n : ℝ) * (cdf μ t - cdf μ ξ)| ↔
          β ≤ |∑ i ∈ Finset.range n, (s.indicator (1 : ℝ → ℝ) (X i ω) - μ.real s)|
        rw [abs_upperExceed_add_cdf_eq_sum X μ n t ξ ω]
      rw [hcongr]
      have hbern := bernoulli_bernstein_tail hindep hlaw measurableSet_Ioc n hβ_pos.le (s := s)
      refine hbern.trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
      have hden_pos : 0 < 2 * ((n : ℝ) * μ.real s + β / 3) := by
        have : 0 ≤ (n : ℝ) * μ.real s := mul_nonneg hnR_pos.le measureReal_nonneg
        positivity
      rw [show -β ^ 2 / (2 * ((n : ℝ) * μ.real s + β / 3)) =
          -(β ^ 2 / (2 * ((n : ℝ) * μ.real s + β / 3))) from neg_div _ _,
        show -3 * Real.log (n : ℝ) = -(3 * Real.log (n : ℝ)) by ring,
        neg_le_neg_iff, le_div_iff₀ hden_pos]
      have hns_le : (n : ℝ) * μ.real s ≤ (2 * L' / m) * √(n : ℝ) * Real.log (n : ℝ) := by
        calc (n : ℝ) * μ.real s
            ≤ (n : ℝ) * (L' * a_n n) := mul_le_mul_of_nonneg_left hμ_s_le hnR_pos.le
          _ = L' * ((n : ℝ) * a_n n) := by ring
          _ = (2 * L' / m) * √(n : ℝ) * √(Real.log (n : ℝ)) := by rw [hn_a]; ring
          _ ≤ (2 * L' / m) * √(n : ℝ) * Real.log (n : ℝ) := by gcongr
      have hterm1 : 6 * Real.log (n : ℝ) * ((n : ℝ) * μ.real s) ≤
          (12 * L' / m) * √(n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        calc 6 * Real.log (n : ℝ) * ((n : ℝ) * μ.real s)
            ≤ 6 * Real.log (n : ℝ) * ((2 * L' / m) * √(n : ℝ) * Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hns_le (by positivity)
          _ = (12 * L' / m) * √(n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring
      have hterm2 : 2 * Real.log (n : ℝ) * β ≤ (2 * B) * √(n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
        calc 2 * Real.log (n : ℝ) * β
            = (2 * B) * (n : ℝ) ^ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
                dsimp only [β]; ring
          _ ≤ (2 * B) * √(n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by gcongr
      have hmain : (12 * L' / m + 2 * B) * √(n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
          B ^ 2 * √(n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by gcongr
      calc 3 * Real.log (n : ℝ) * (2 * ((n : ℝ) * μ.real s + β / 3))
          = 6 * Real.log (n : ℝ) * ((n : ℝ) * μ.real s) + 2 * Real.log (n : ℝ) * β := by ring
        _ ≤ (12 * L' / m) * √(n : ℝ) * (Real.log (n : ℝ)) ^ 2 +
              (2 * B) * √(n : ℝ) * (Real.log (n : ℝ)) ^ 2 := add_le_add hterm1 hterm2
        _ = (12 * L' / m + 2 * B) * √(n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring
        _ ≤ B ^ 2 * √(n : ℝ) * (Real.log (n : ℝ)) ^ 2 := hmain
        _ = β ^ 2 := hβ_sq.symm
    have hsum_le : P.real (E n) ≤
        ((Finset.Icc (-(k_n n : ℤ)) (k_n n : ℤ)).card : ℝ) *
          (2 * Real.exp (-3 * Real.log (n : ℝ))) := by
      calc P.real (E n)
          ≤ ∑ r ∈ Finset.Icc (-(k_n n : ℤ)) (k_n n : ℤ),
              2 * Real.exp (-3 * Real.log (n : ℝ)) :=
            hunion.trans (Finset.sum_le_sum hterm)
        _ = _ := by simp
    have hnr4_exp : (n : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-3 * Real.log (n : ℝ)) ≤
        Real.exp (-2 * Real.log (n : ℝ)) := by
      have h1 : (n : ℝ) ^ (1 / 4 : ℝ) = Real.exp ((1 / 4 : ℝ) * Real.log (n : ℝ)) := by
        rw [Real.rpow_def_of_pos hnR_pos, mul_comm]
      rw [h1, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc P.real (E n)
        ≤ (5 * (n : ℝ) ^ (1 / 4 : ℝ)) * (2 * Real.exp (-3 * Real.log (n : ℝ))) :=
          hsum_le.trans (mul_le_mul_of_nonneg_right hcard_Icc (by positivity))
      _ = 10 * ((n : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-3 * Real.log (n : ℝ))) := by ring
      _ ≤ 10 * Real.exp (-2 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hnr4_exp (by norm_num)
  have hae := measure_of_eventually_le_summable (by norm_num : (0 : ℝ) ≤ 10) hE_bound
  filter_upwards [hae] with ω hω
  filter_upwards [hω, eventually_ge_atTop 16,
    ha_tendsto.eventually (gt_mem_nhds hδ'_pos)] with n hnE hn16 ha_lt
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn16R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ 16 := by linarith [Real.exp_one_lt_three]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (he.trans hn16R)
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge1
  have hnr4_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hnR_pos _
  have hk_ge : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (k_n n : ℝ) := Nat.le_ceil _
  have hk_pos : (0 : ℝ) < (k_n n : ℝ) := lt_of_lt_of_le hnr4_pos hk_ge
  have ha_pos : 0 < a_n n := by dsimp only [a_n]; positivity
  have hh_pos : 0 < a_n n / (k_n n : ℝ) := div_pos ha_pos hk_pos
  have hgrid : ∀ r ∈ Finset.Icc (-(k_n n : ℤ)) (k_n n : ℤ),
      |(upperExceedCount X (ξ + (r : ℝ) * (a_n n / (k_n n : ℝ))) n ω -
          upperExceedCount X ξ n ω) +
        (n : ℝ) * (cdf μ (ξ + (r : ℝ) * (a_n n / (k_n n : ℝ))) - cdf μ ξ)| <
      B * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) := by
    intro r hr
    by_contra hge
    push Not at hge
    exact hnE ⟨r, hr, hge⟩
  intro x hx
  let h_n : ℝ := a_n n / (k_n n : ℝ)
  have hstep_bound :
      (n : ℝ) * (L' * h_n) ≤ L' * (2 / m) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) :=
    step2_step_bound hnR_pos hlog_ge1 hm_pos hL'_pos hk_ge rfl
  have hcell : ∃ r : ℤ, r ∈ Finset.Icc (-(k_n n : ℤ)) (k_n n : ℤ) ∧
      r + 1 ∈ Finset.Icc (-(k_n n : ℤ)) (k_n n : ℤ) ∧
      ξ + (r : ℝ) * h_n ≤ x ∧ x ≤ ξ + ((r + 1 : ℤ) : ℝ) * h_n := by
    let u : ℝ := (x - ξ) / h_n
    have hu_abs : |u| ≤ (k_n n : ℝ) := by
      dsimp only [u, h_n]
      rw [abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
      calc |x - ξ| ≤ a_n n := hx
        _ = (k_n n : ℝ) * (a_n n / (k_n n : ℝ)) := (mul_div_cancel₀ _ hk_pos.ne').symm
    have hu_lo : -(k_n n : ℝ) ≤ u := (abs_le.mp hu_abs).1
    have hu_hi : u ≤ (k_n n : ℝ) := (abs_le.mp hu_abs).2
    by_cases htop : u = (k_n n : ℝ)
    · have hk_int_pos : (0 : ℤ) < (k_n n : ℤ) := by exact_mod_cast hk_pos
      refine ⟨(k_n n : ℤ) - 1, ?_, ?_, ?_, ?_⟩
      · rw [Finset.mem_Icc]; omega
      · rw [Finset.mem_Icc]; omega
      · have hx_eq : x = ξ + (k_n n : ℝ) * h_n := by
          have : (x - ξ) / h_n = (k_n n : ℝ) := htop
          linarith [(div_eq_iff hh_pos.ne').mp this]
        push_cast; linarith [hh_pos]
      · have hx_eq : x = ξ + (k_n n : ℝ) * h_n := by
          have : (x - ξ) / h_n = (k_n n : ℝ) := htop
          linarith [(div_eq_iff hh_pos.ne').mp this]
        push_cast; linarith
    · have hu_lt : u < (k_n n : ℝ) := lt_of_le_of_ne hu_hi htop
      let r : ℤ := ⌊u⌋
      have hr_le : (r : ℝ) ≤ u := Int.floor_le u
      have hu_lt_r1 : u < (r : ℝ) + 1 := Int.lt_floor_add_one u
      have hr_lo : -(k_n n : ℤ) ≤ r := Int.le_floor.mpr (by exact_mod_cast hu_lo)
      have hr_hi : r + 1 ≤ (k_n n : ℤ) := by
        have hlt_int : r < (k_n n : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hu_lt)
        omega
      refine ⟨r, Finset.mem_Icc.mpr ⟨hr_lo, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, hr_hi⟩, ?_, ?_⟩
      · have h1 : (r : ℝ) * h_n ≤ x - ξ := (le_div_iff₀ hh_pos).mp hr_le
        linarith
      · have h2 : x - ξ ≤ ((r : ℝ) + 1) * h_n := (div_le_iff₀ hh_pos).mp hu_lt_r1.le
        push_cast; linarith
  obtain ⟨r, hr, hr1, hlo_x, hhi_x⟩ := hcell
  set t₀ : ℝ := ξ + (r : ℝ) * h_n
  set t₁ : ℝ := ξ + ((r + 1 : ℤ) : ℝ) * h_n
  have hZ_lo : upperExceedCount X t₁ n ω ≤ upperExceedCount X x n ω :=
    upperExceedCount_antitone X n ω hhi_x
  have hZ_hi : upperExceedCount X x n ω ≤ upperExceedCount X t₀ n ω :=
    upperExceedCount_antitone X n ω hlo_x
  have ht_diff : t₁ - t₀ = h_n := by dsimp only [t₁, t₀]; push_cast; ring
  have ht₀_mem : t₀ ∈ Set.Icc (ξ - δ') (ξ + δ') := by
    have hr_abs : |(r : ℝ)| ≤ (k_n n : ℝ) := by
      rw [Finset.mem_Icc] at hr; rw [abs_le]
      exact ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩
    have hdist : |t₀ - ξ| ≤ a_n n := by
      have : t₀ - ξ = (r : ℝ) * h_n := by dsimp only [t₀]; ring
      rw [this, abs_mul, abs_of_pos hh_pos]
      calc |(r : ℝ)| * h_n ≤ (k_n n : ℝ) * h_n := mul_le_mul_of_nonneg_right hr_abs hh_pos.le
        _ = a_n n := mul_div_cancel₀ _ hk_pos.ne'
    have habs := abs_le.mp (hdist.trans ha_lt.le)
    exact ⟨by linarith, by linarith⟩
  have ht₁_mem : t₁ ∈ Set.Icc (ξ - δ') (ξ + δ') := by
    have hr1_abs : |((r + 1 : ℤ) : ℝ)| ≤ (k_n n : ℝ) := by
      rw [Finset.mem_Icc] at hr1; rw [abs_le]
      exact ⟨by exact_mod_cast hr1.1, by exact_mod_cast hr1.2⟩
    have hdist : |t₁ - ξ| ≤ a_n n := by
      have : t₁ - ξ = ((r + 1 : ℤ) : ℝ) * h_n := by dsimp only [t₁]; ring
      rw [this, abs_mul, abs_of_pos hh_pos]
      calc |((r + 1 : ℤ) : ℝ)| * h_n ≤ (k_n n : ℝ) * h_n :=
            mul_le_mul_of_nonneg_right hr1_abs hh_pos.le
        _ = a_n n := mul_div_cancel₀ _ hk_pos.ne'
    have habs := abs_le.mp (hdist.trans ha_lt.le)
    exact ⟨by linarith, by linarith⟩
  have hcdf_step : cdf μ t₁ - cdf μ t₀ ≤ L' * h_n := by
    have h1 := hlip_pair t₀ t₁ ht₀_mem ht₁_mem
    have hmono : cdf μ t₀ ≤ cdf μ t₁ := monotone_cdf μ (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), ht_diff, abs_of_pos hh_pos] at h1
    exact h1
  have hF_lo : cdf μ t₀ ≤ cdf μ x := monotone_cdf μ hlo_x
  have hF_hi : cdf μ x ≤ cdf μ t₁ := monotone_cdf μ hhi_x
  have hg₀ := hgrid r hr
  have hg₁ := hgrid (r + 1) hr1
  have hstep_n : (n : ℝ) * (cdf μ t₁ - cdf μ t₀) ≤
      L' * (2 / m) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) :=
    (mul_le_mul_of_nonneg_left hcdf_step hnR_pos.le).trans hstep_bound
  have hK_eq : K * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) =
      B * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) +
        2 * (L' * (2 / m) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ)) := by
    dsimp only [K]; ring
  have hpos_step : 0 ≤ L' * (2 / m) * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) := by positivity
  have hup : (upperExceedCount X x n ω - upperExceedCount X ξ n ω) +
      (n : ℝ) * (cdf μ x - cdf μ ξ) ≤ K * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) := by
    have h1 : (upperExceedCount X t₀ n ω - upperExceedCount X ξ n ω) +
        (n : ℝ) * (cdf μ t₀ - cdf μ ξ) ≤ B * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) :=
      (le_abs_self _).trans hg₀.le
    have hFn : (n : ℝ) * (cdf μ x - cdf μ ξ) ≤ (n : ℝ) * (cdf μ t₁ - cdf μ ξ) :=
      mul_le_mul_of_nonneg_left (by linarith) hnR_pos.le
    linarith
  have hlo : -(K * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ)) ≤
      (upperExceedCount X x n ω - upperExceedCount X ξ n ω) +
        (n : ℝ) * (cdf μ x - cdf μ ξ) := by
    have h1 : -(B * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ)) ≤
        (upperExceedCount X t₁ n ω - upperExceedCount X ξ n ω) +
          (n : ℝ) * (cdf μ t₁ - cdf μ ξ) := by
      linarith [(abs_le.mp hg₁.le).1]
    have hFn : (n : ℝ) * (cdf μ t₀ - cdf μ ξ) ≤ (n : ℝ) * (cdf μ x - cdf μ ξ) :=
      mul_le_mul_of_nonneg_left (by linarith) hnR_pos.le
    linarith
  exact abs_le.mpr ⟨hlo, hup⟩

/-- **Bahadur (1966) Strong Representation Theorem for Sample Quantiles.**
For i.i.d. real random variables `X` with law `μ` satisfying `IsSmoothAtQuantile μ p`, let
`ξ = μ.quantile p`, `f₀ = deriv (cdf μ) ξ`, and `q = 1 - p`. Then there exists `C > 0` such that
with probability `1`, the Bahadur linearization remainder
`√n * f₀ * (sampleQuantile X p n ω - ξ) - (upperExceedCount X ξ n ω - n * q) / √n`
is eventually bounded in absolute value by `C * log n / n ^ (1 / 4)`. -/
theorem bahadur_quantile_representation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {p : ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    (hreg : IsSmoothAtQuantile μ p) :
    ∃ C > 0, P {ω | ∀ N : ℕ, ∃ n ≥ N,
      C * Real.log (n : ℝ) / ((n : ℝ) ^ (1 / 4 : ℝ)) ≤
        |√(n : ℝ) * deriv (cdf μ) (μ.quantile p) * (sampleQuantile X p n ω - μ.quantile p) -
          (upperExceedCount X (μ.quantile p) n ω - (n : ℝ) * (1 - p)) / √(n : ℝ)|} = 0 := by
  set ξ := μ.quantile p
  set f₀ := deriv (cdf μ) ξ
  set q := 1 - p
  have hcdf_ξ : cdf μ ξ = p := hreg.cdf_quantile
  have hreg_copy := hreg
  rcases (isSmoothAtQuantile_def μ p).mp hreg with
    ⟨hp, a', b', ha', hb', f, f', hderiv, _, _, hfderiv, ⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩
  have hfξ_eq : f ξ = f₀ := (hderiv ξ ⟨ha', hb'⟩).deriv.symm
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg (f' ξ)).trans (hM₂ ξ ⟨ha', hb'⟩)
  obtain ⟨_, _, δ, m, _, _, hδ_pos, hm_pos, _, hstep1⟩ :=
    bahadur_step1_rate hindep hlaw hreg_copy
  have hdist'_pos : 0 < min (ξ - a') (b' - ξ) := lt_min (sub_pos.mpr ha') (sub_pos.mpr hb')
  let δ₀ : ℝ := min δ (min (ξ - a') (b' - ξ) / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ_pos (half_pos hdist'_pos)
  have hδ₀_ab' : Set.Icc (ξ - δ₀) (ξ + δ₀) ⊆ Set.Ioo a' b' := fun x hx ↦ by
    have h1 : δ₀ ≤ (ξ - a') / 2 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
    have h2 : δ₀ ≤ (b' - ξ) / 2 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
    exact ⟨by linarith [hx.1, ha'], by linarith [hx.2, hb']⟩
  obtain ⟨K, hK_pos, hstep2⟩ :=
    bahadur_step2_oscillation hindep hlaw hreg_copy hδ₀_pos hm_pos
  have hdistinct := ae_distinct_on_Ioo hindep hlaw
    (fun x hx ↦ IsSmoothAtQuantile.measure_singleton_eq_zero hderiv hx)
  let C : ℝ := K + M₂ * (2 / m) ^ 2 + 2
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  have ha_tendsto : Tendsto (fun n : ℕ ↦ (2 / m) * √(Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_sqrt_log_div_zero.const_mul (2 / m)
  have hae : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      |√(n : ℝ) * f₀ * (sampleQuantile X p n ω - ξ) -
          (upperExceedCount X ξ n ω - (n : ℝ) * q) / √(n : ℝ)| <
        C * Real.log (n : ℝ) / ((n : ℝ) ^ (1 / 4 : ℝ)) := by
    filter_upwards [hstep1, hstep2, hdistinct] with ω h1 h2 hdist
    filter_upwards [h1, h2, eventually_ge_atTop 16,
      ha_tendsto.eventually (gt_mem_nhds hδ₀_pos)] with n hn1 hn2 hn16 ha_lt
    have hn_pos : 0 < n := by omega
    have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnR_pos
    have hnr4_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hnR_pos _
    have hn16R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have he : Real.exp 1 ≤ 16 := by linarith [Real.exp_one_lt_three]
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (he.trans hn16R)
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge1
    set Y : ℝ := sampleQuantile X p n ω
    have hY_Icc : Y ∈ Set.Icc (ξ - δ₀) (ξ + δ₀) := by
      have habs := abs_le.mp (hn1.trans ha_lt.le)
      exact ⟨by linarith, by linarith⟩
    have hY_Ioo : Y ∈ Set.Ioo a' b' := hδ₀_ab' hY_Icc
    have hZ_Y_eq : upperExceedCount X Y n ω = (n : ℝ) - ((sampleQuantileIdx n p : ℝ) + 1) := by
      apply le_antisymm
      · exact upperExceedCount_at_sampleQuantile_le X hn_pos hp ω
      · refine upperExceedCount_at_sampleQuantile_ge X hn_pos hp ω fun i j hij hiY ↦ ?_
        have hne_nat : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
        exact hdist i j hne_nat (hiY.symm ▸ hY_Ioo)
    have hZ_Y_approx : |upperExceedCount X Y n ω - (n : ℝ) * q| ≤ 1 := by
      rw [hZ_Y_eq]
      exact sampleQuantileIdx_approx hn_pos hp
    have hosc : |(upperExceedCount X Y n ω - upperExceedCount X ξ n ω) +
        (n : ℝ) * (cdf μ Y - cdf μ ξ)| ≤ K * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) :=
      hn2 Y hn1
    have htaylor : |cdf μ Y - cdf μ ξ - f₀ * (Y - ξ)| ≤
        M₂ * (2 / m) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) := by
      have h1 := (taylor_cdf_bound ⟨ha', hb'⟩ hderiv hfderiv hM₁ hM₂ hY_Ioo).1
      rw [hfξ_eq] at h1
      refine h1.trans ?_
      have hsq : (Y - ξ) ^ 2 ≤ ((2 / m) * √(Real.log (n : ℝ) / (n : ℝ))) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (Y - ξ), hn1]) hn1
      have hsq' : ((2 / m) * √(Real.log (n : ℝ) / (n : ℝ))) ^ 2 =
          (2 / m) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le hnR_pos.le)]
      rw [hsq'] at hsq
      calc M₂ * (Y - ξ) ^ 2 ≤ M₂ * ((2 / m) ^ 2 * (Real.log (n : ℝ) / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hsq hM₂_nn
        _ = M₂ * (2 / m) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) := by ring
    have hident : √(n : ℝ) * f₀ * (Y - ξ) - (upperExceedCount X ξ n ω - (n : ℝ) * q) / √(n : ℝ) =
        (((upperExceedCount X Y n ω - upperExceedCount X ξ n ω) +
            (n : ℝ) * (cdf μ Y - cdf μ ξ)) -
          (n : ℝ) * (cdf μ Y - cdf μ ξ - f₀ * (Y - ξ)) -
          (upperExceedCount X Y n ω - (n : ℝ) * q)) / √(n : ℝ) := by
      have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hnR_pos.le
      field_simp [hsqrt_pos.ne']
      rw [hsq]
      ring
    rw [hident, abs_div, abs_of_pos hsqrt_pos]
    have hnum_le : |((upperExceedCount X Y n ω - upperExceedCount X ξ n ω) +
            (n : ℝ) * (cdf μ Y - cdf μ ξ)) -
          (n : ℝ) * (cdf μ Y - cdf μ ξ - f₀ * (Y - ξ)) -
          (upperExceedCount X Y n ω - (n : ℝ) * q)| ≤
        K * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) +
          M₂ * (2 / m) ^ 2 * Real.log (n : ℝ) + 1 := by
      have htri1 := abs_sub
        (((upperExceedCount X Y n ω - upperExceedCount X ξ n ω) +
            (n : ℝ) * (cdf μ Y - cdf μ ξ)) -
          (n : ℝ) * (cdf μ Y - cdf μ ξ - f₀ * (Y - ξ)))
        (upperExceedCount X Y n ω - (n : ℝ) * q)
      have htri2 := abs_sub
        ((upperExceedCount X Y n ω - upperExceedCount X ξ n ω) +
            (n : ℝ) * (cdf μ Y - cdf μ ξ))
        ((n : ℝ) * (cdf μ Y - cdf μ ξ - f₀ * (Y - ξ)))
      have htaylor_n : |(n : ℝ) * (cdf μ Y - cdf μ ξ - f₀ * (Y - ξ))| ≤
          M₂ * (2 / m) ^ 2 * Real.log (n : ℝ) := by
        rw [abs_mul, abs_of_pos hnR_pos]
        calc (n : ℝ) * |cdf μ Y - cdf μ ξ - f₀ * (Y - ξ)|
            ≤ (n : ℝ) * (M₂ * (2 / m) ^ 2 * (Real.log (n : ℝ) / (n : ℝ))) :=
              mul_le_mul_of_nonneg_left htaylor hnR_pos.le
          _ = M₂ * (2 / m) ^ 2 * Real.log (n : ℝ) := by field_simp [hnR_pos.ne']
      linarith
    have hnr4_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hsq_n : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = √(n : ℝ) := by
      rw [← Real.rpow_add hnR_pos, Real.sqrt_eq_rpow]
      norm_num
    have hrhs_eq : C * Real.log (n : ℝ) / ((n : ℝ) ^ (1 / 4 : ℝ)) =
        (C * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ)) / √(n : ℝ) := by
      rw [← hsq_n]
      field_simp [hnr4_pos.ne']
    rw [hrhs_eq]
    refine div_lt_div_of_pos_right ?_ hsqrt_pos
    have h1 : M₂ * (2 / m) ^ 2 * Real.log (n : ℝ) ≤
        M₂ * (2 / m) ^ 2 * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) := by
      have hnn : 0 ≤ M₂ * (2 / m) ^ 2 * Real.log (n : ℝ) := by positivity
      calc M₂ * (2 / m) ^ 2 * Real.log (n : ℝ)
          = M₂ * (2 / m) ^ 2 * Real.log (n : ℝ) * 1 := (mul_one _).symm
        _ ≤ M₂ * (2 / m) ^ 2 * Real.log (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hnr4_ge1 hnn
        _ = M₂ * (2 / m) ^ 2 * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) := by ring
    have h2 : (1 : ℝ) < 2 * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) := by
      have hprod : 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) := by nlinarith
      linarith
    have hC_expand : C * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) =
        K * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) +
          M₂ * (2 / m) ^ 2 * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) +
          2 * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log (n : ℝ) := by
      dsimp only [C]; ring
    linarith
  rw [ae_iff] at hae
  refine measure_mono_null (fun ω hω ↦ ?_) hae
  change ∀ N : ℕ, ∃ n ≥ N,
    C * Real.log (n : ℝ) / ((n : ℝ) ^ (1 / 4 : ℝ)) ≤
      |√(n : ℝ) * f₀ * (sampleQuantile X p n ω - ξ) -
        (upperExceedCount X ξ n ω - (n : ℝ) * q) / √(n : ℝ)| at hω
  change ¬ ∀ᶠ n : ℕ in atTop,
    |√(n : ℝ) * f₀ * (sampleQuantile X p n ω - ξ) -
      (upperExceedCount X ξ n ω - (n : ℝ) * q) / √(n : ℝ)| <
      C * Real.log (n : ℝ) / ((n : ℝ) ^ (1 / 4 : ℝ))
  rw [eventually_atTop]
  push Not
  exact hω

end ProbabilityTheory
