module

public import PaperLib.Probability.BrownianMotion.ParabolicSurvival.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Parabolic-Drift Brownian Survival Theory and Uniform Gaussian Consistency

This module re-exports the Brownian growth, small-ball tube, linear-drift hitting, and canonical
parabolic-drift survival infrastructure from
`PaperLib.Probability.BrownianMotion.ParabolicSurvival.Basic` (and transitively
`PaperLib.Probability.BrownianMotion.ParabolicSurvival.GrowthTubes` and
`PaperLib.Probability.BrownianMotion.ParabolicDrift`), and establishes quantitative uniform
Gaussian consistency for `parabolicSurvival` in the large-drift regime `λ → +∞`:

* Exact one-sided Gaussian upper bound `parabolicSurvival (x * √λ + λ² / 2) λ ≤ Φ(x)` for all
  `λ > 0` and `x ∈ ℝ` (`parabolicSurvival_gaussian_scale_le_cdf`).
* Uniform quantitative rate
  `|parabolicSurvival (x * √λ + λ² / 2) λ - Φ(x)| ≤ 407 * λ ^ (-(3 / 10 : ℝ))` valid for all
  `λ > 0` and all `x ∈ ℝ` (`abs_parabolicSurvival_gaussian_scale_sub_cdf_le`).
* Uniform convergence over `ℝ` in both Gaussian-scaled and centered coordinates
  (`tendsto_iSup_abs_parabolicSurvival_sub_cdf`,
  `tendsto_iSup_abs_parabolicSurvival_centered_sub_cdf`).
* Domain-authentic Wiener-space witness (`exists_gluedWiener_parabolicSurvival_witness`).

## Main declarations

* `ProbabilityTheory.parabolicSurvival_gaussian_scale_le_cdf`
* `ProbabilityTheory.abs_parabolicSurvival_gaussian_scale_sub_cdf_le`
* `ProbabilityTheory.tendsto_iSup_abs_parabolicSurvival_sub_cdf`
* `ProbabilityTheory.tendsto_iSup_abs_parabolicSurvival_centered_sub_cdf`
* `ProbabilityTheory.exists_gluedWiener_parabolicSurvival_witness`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section UniformGaussianConsistency

/-- Elementary reciprocal upper bound `exp (-u) ≤ 1 / u` for `u > 0`. -/
private lemma exp_neg_le_one_div {u : ℝ} (hu : 0 < u) : exp (-u) ≤ 1 / u := by
  have h1 : u ≤ exp u := by linarith [Real.add_one_le_exp u]
  rw [exp_neg, one_div]
  exact inv_anti₀ hu h1

/-- Standard Gaussian CDF evaluation of the event `{0 < x * √lam + B_lam}` on canonical Wiener
space for `lam > 0`. -/
private lemma measureReal_gluedWiener_add_pos_eq_cdf {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    stdWienerInfinitePi.real
        {ω | 0 < x * √lam + gluedWienerProcess ⟨lam, hlam.le⟩ ω} =
      cdf (gaussianReal 0 1) x := by
  let t : ℝ≥0 := ⟨lam, hlam.le⟩
  have ht_ne : t ≠ 0 := by
    intro h
    have : (t : ℝ) = 0 := congrArg NNReal.toReal h
    exact hlam.ne' this
  have hlaw : HasLaw (gluedWienerProcess t) (gaussianReal 0 t) stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.hasLaw_eval t
  have hpre : {ω | 0 < x * √lam + gluedWienerProcess t ω} =
      gluedWienerProcess t ⁻¹' Ioi (-(x * √lam)) := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_Ioi]
    constructor <;> intro h <;> linarith
  rw [hpre, ← map_measureReal_apply (measurable_gluedWienerProcess t) measurableSet_Ioi,
    hlaw.map_eq, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 ht_ne]
  congr 1
  have hsqrt : 0 < √lam := Real.sqrt_pos.mpr hlam
  change (0 - -(x * √lam)) / √lam = x
  field_simp [hsqrt.ne']
  ring

/-- Anti-concentration bound for `x * √lam + B_lam` on `(0, η * √lam]` with uniform constant `1`
independent of `x` and `lam > 0`. -/
private lemma measureReal_gluedWiener_antiConc_le {lam : ℝ} (hlam : 0 < lam) (x : ℝ)
    {η : ℝ} (hη : 0 < η) :
    stdWienerInfinitePi.real
        {ω | 0 < x * √lam + gluedWienerProcess ⟨lam, hlam.le⟩ ω ∧
          x * √lam + gluedWienerProcess ⟨lam, hlam.le⟩ ω ≤ η * √lam} ≤ η := by
  let t : ℝ≥0 := ⟨lam, hlam.le⟩
  have ht_ne : t ≠ 0 := by
    intro h
    have : (t : ℝ) = 0 := congrArg NNReal.toReal h
    exact hlam.ne' this
  have hsqrt_pos : 0 < √lam := Real.sqrt_pos.mpr hlam
  have hlaw : HasLaw (gluedWienerProcess t) (gaussianReal 0 t) stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.hasLaw_eval t
  have hpre : {ω | 0 < x * √lam + gluedWienerProcess t ω ∧
        x * √lam + gluedWienerProcess t ω ≤ η * √lam} =
      gluedWienerProcess t ⁻¹' Ioc (-(x * √lam)) ((η - x) * √lam) := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_Ioc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  have hlr : -(x * √lam) ≤ (η - x) * √lam := by nlinarith
  rw [hpre, ← map_measureReal_apply (measurable_gluedWienerProcess t) measurableSet_Ioc,
    hlaw.map_eq,
    TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 ht_ne hlr
      Ioo_subset_Ioc_self Ioc_subset_Icc_self]
  have harg1 : ((η - x) * √lam - 0) / √(t : ℝ) = η - x := by
    change ((η - x) * √lam - 0) / √lam = η - x
    field_simp [hsqrt_pos.ne']
    ring
  have harg2 : (-(x * √lam) - 0) / √(t : ℝ) = -x := by
    change (-(x * √lam) - 0) / √lam = -x
    field_simp [hsqrt_pos.ne']
    ring
  rw [harg1, harg2]
  have hdiff_eq : cdf (gaussianReal 0 1) (η - x) - cdf (gaussianReal 0 1) (-x) =
      (gaussianReal 0 1).real (Ioc (-x) (η - x)) := by
    rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
      (by linarith : -x ≤ η - x) Ioo_subset_Ioc_self Ioc_subset_Icc_self]
    simp
  rw [hdiff_eq, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Ioc fun u _ ↦ gaussianPDFReal_nonneg 0 1 u)]
  have hpdf_le : ∀ u : ℝ, gaussianPDFReal 0 1 u ≤ 1 := fun u ↦ by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hsqrt_ge : (1 : ℝ) ≤ √(2 * π) := by
      have h2pi : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
      simpa using Real.sqrt_le_sqrt h2pi
    have hinv_le : (√(2 * π))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt_ge
    have hexp_le : exp (-u ^ 2 / 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
    have hinv_nn : 0 ≤ (√(2 * π))⁻¹ := by positivity
    have hexp_nn : 0 ≤ exp (-u ^ 2 / 2) := (exp_pos _).le
    nlinarith
  calc ∫ u in Ioc (-x) (η - x), gaussianPDFReal 0 1 u
      ≤ ∫ _ in Ioc (-x) (η - x), (1 : ℝ) :=
        setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
          fun u _ ↦ hpdf_le u
    _ = η := by
        rw [setIntegral_const, smul_eq_mul, mul_one,
          Real.volume_real_Ioc_of_le (by linarith : -x ≤ η - x)]
        ring

/-- Countable-union `measureReal` bound from a summable sequence of upper bounds. -/
private lemma measureReal_iUnion_le_tsum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (E : ℕ → Set α) {b : ℕ → ℝ} (hb_nn : ∀ k, 0 ≤ b k)
    (hb_sum : Summable b) (hE : ∀ k, μ.real (E k) ≤ b k) :
    μ.real (⋃ k : ℕ, E k) ≤ ∑' k : ℕ, b k := by
  have hpartial (N : ℕ) : μ.real (⋃ k ∈ Finset.range N, E k) ≤ ∑' k : ℕ, b k :=
    calc μ.real (⋃ k ∈ Finset.range N, E k)
        ≤ ∑ k ∈ Finset.range N, μ.real (E k) := measureReal_biUnion_finset_le (Finset.range N) E
      _ ≤ ∑ k ∈ Finset.range N, b k := Finset.sum_le_sum fun k _ ↦ hE k
      _ ≤ ∑' k : ℕ, b k := hb_sum.sum_le_tsum (Finset.range N) fun k _ ↦ hb_nn k
  have hiUnion_eq : (⋃ k : ℕ, E k) = ⋃ N : ℕ, ⋃ k ∈ Finset.range N, E k := by
    ext ω
    simp only [mem_iUnion, Finset.mem_range]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, hk⟩, fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  have hmono : Monotone (fun N : ℕ ↦ ⋃ k ∈ Finset.range N, E k) :=
    fun _ _ hmn _ hω ↦ by
      simp only [mem_iUnion, Finset.mem_range] at hω ⊢
      obtain ⟨k, hkm, hk⟩ := hω
      exact ⟨k, lt_of_lt_of_le hkm hmn, hk⟩
  have htend : Tendsto (fun N : ℕ ↦ μ.real (⋃ k ∈ Finset.range N, E k))
      atTop (𝓝 (μ.real (⋃ k : ℕ, E k))) := by
    rw [hiUnion_eq]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hmono)
  exact le_of_tendsto htend (Eventually.of_forall hpartial)

/-- Dyadic bracket lemma: any `u > δ > 0` lies in `[2 ^ k * δ, 2 ^ (k + 1) * δ]` for some
`k : ℕ`. -/
private lemma exists_dyadic_bracket {δ u : ℝ} (hδ : 0 < δ) (hu : δ < u) :
    ∃ k : ℕ, (2 : ℝ) ^ k * δ ≤ u ∧ u ≤ (2 : ℝ) ^ (k + 1) * δ := by
  have hex : ∃ n : ℕ, u < (2 : ℝ) ^ n * δ := by
    obtain ⟨n, hn⟩ := exists_nat_gt (u / δ)
    refine ⟨n, ?_⟩
    have h2n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have hlt : u / δ < (2 : ℝ) ^ n := hn.trans h2n
    exact (div_lt_iff₀ hδ).mp hlt
  classical
  let m := Nat.find hex
  have hm_lt : u < (2 : ℝ) ^ m * δ := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [h0, pow_zero, one_mul] at hm_lt
    linarith
  refine ⟨m - 1, ?_, ?_⟩
  · have hprev : ¬ u < (2 : ℝ) ^ (m - 1) * δ := Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one)
    exact not_lt.mp hprev
  · rw [Nat.sub_add_cancel hm_pos]
    exact hm_lt.le

/-- **One-sided Gaussian upper bound for `parabolicSurvival`**: for every `λ > 0` and every
`x ∈ ℝ`, `parabolicSurvival (x * √λ + λ² / 2) λ ≤ Φ(x)`. -/
theorem parabolicSurvival_gaussian_scale_le_cdf {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    parabolicSurvival (x * √lam + lam ^ 2 / 2) lam ≤ cdf (gaussianReal 0 1) x := by
  let t : ℝ≥0 := ⟨lam, hlam.le⟩
  rw [parabolicSurvival_eq_of_isBrownianReal isBrownianReal_gluedWienerProcess,
    ← measureReal_gluedWiener_add_pos_eq_cdf hlam x]
  refine measureReal_mono fun ω hω ↦ ?_
  have ht := hω t
  have hid : (x * √lam + lam ^ 2 / 2) + gluedWienerProcess t ω - lam * (t : ℝ) + (t : ℝ) ^ 2 / 2 =
      x * √lam + gluedWienerProcess t ω := by
    change (x * √lam + lam ^ 2 / 2) + gluedWienerProcess t ω - lam * lam + lam ^ 2 / 2 = _
    ring
  rwa [hid] at ht

/-- **Quantitative uniform Gaussian consistency of `parabolicSurvival`**: for every `λ > 0` and
every `x ∈ ℝ`,
`|parabolicSurvival (x * √λ + λ² / 2) λ - Φ(x)| ≤ 407 * λ ^ (-(3 / 10 : ℝ))`. -/
theorem abs_parabolicSurvival_gaussian_scale_sub_cdf_le {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    |parabolicSurvival (x * √lam + lam ^ 2 / 2) lam - cdf (gaussianReal 0 1) x| ≤
      407 * lam ^ (-(3 / 10 : ℝ)) := by
  have hle_cdf := parabolicSurvival_gaussian_scale_le_cdf hlam x
  rw [abs_of_nonpos (sub_nonpos.mpr hle_cdf), neg_sub]
  -- For 0 < lam < 1, the trivial [0, 1] difference bound suffices since lam ^ (-3/10) ≥ 1.
  by_cases hlam1 : lam < 1
  · have hpow_ge : (1 : ℝ) ≤ lam ^ (-(3 / 10 : ℝ)) := by
      rw [Real.rpow_neg hlam.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hlam _)).mpr
        (Real.rpow_le_one hlam.le hlam1.le (by norm_num))
    have hcdf_le : cdf (gaussianReal 0 1) x ≤ 1 := cdf_le_one _ _
    have hp_nn : 0 ≤ parabolicSurvival (x * √lam + lam ^ 2 / 2) lam :=
      parabolicSurvival_nonneg _ _
    linarith
  push Not at hlam1
  let t : ℝ≥0 := ⟨lam, hlam.le⟩
  set δ : ℝ := lam ^ (1 / 10 : ℝ)
  set η : ℝ := lam ^ (-(3 / 10 : ℝ))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hlam _
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hlam _
  have hδ_le_lam : δ ≤ lam := by
    calc δ = lam ^ (1 / 10 : ℝ) := rfl
      _ ≤ lam ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlam1 (by norm_num)
      _ = lam := Real.rpow_one lam
  let tδ : ℝ≥0 := ⟨δ, hδ_pos.le⟩
  have htδ_pos : 0 < tδ := hδ_pos
  have htδ_le : tδ ≤ t := hδ_le_lam
  let S : Set (ℕ → C(unitInterval, ℝ)) :=
    {ω | ∀ s : ℝ≥0, 0 < (x * √lam + lam ^ 2 / 2) + gluedWienerProcess s ω - lam * (s : ℝ) +
      (s : ℝ) ^ 2 / 2}
  let G : Set (ℕ → C(unitInterval, ℝ)) :=
    {ω | 0 < x * √lam + gluedWienerProcess t ω}
  let A_anti : Set (ℕ → C(unitInterval, ℝ)) :=
    {ω | 0 < x * √lam + gluedWienerProcess t ω ∧
      x * √lam + gluedWienerProcess t ω ≤ η * √lam}
  let E_near_pos : Set (ℕ → C(unitInterval, ℝ)) :=
    {ω | ∃ u ∈ Icc (0 : ℝ≥0) tδ,
      η * √lam ≤ |gluedWienerProcess (t + u) ω - gluedWienerProcess t ω|}
  let E_near_neg : Set (ℕ → C(unitInterval, ℝ)) :=
    {ω | ∃ u ∈ Icc (0 : ℝ≥0) tδ,
      (η * √lam) / 2 ≤ |gluedWienerProcess ((t - tδ) + u) ω - gluedWienerProcess (t - tδ) ω|}
  let E_right : ℕ → Set (ℕ → C(unitInterval, ℝ)) := fun k ↦
    {ω | ∃ u ∈ Icc (0 : ℝ≥0) ((2 : ℝ≥0) ^ (k + 1) * tδ),
      ((2 : ℝ) ^ k * δ) ^ 2 / 2 ≤ |gluedWienerProcess (t + u) ω - gluedWienerProcess t ω|}
  let E_left : ℕ → Set (ℕ → C(unitInterval, ℝ)) := fun k ↦
    let a : ℝ≥0 := t - (2 : ℝ≥0) ^ (k + 1) * tδ
    {ω | ∃ u ∈ Icc (0 : ℝ≥0) ((2 : ℝ≥0) ^ (k + 1) * tδ),
      ((2 : ℝ) ^ k * δ) ^ 2 / 4 ≤ |gluedWienerProcess (a + u) ω - gluedWienerProcess a ω|}
  have hcover : G \ S ⊆
      A_anti ∪ E_near_pos ∪ E_near_neg ∪ (⋃ k : ℕ, E_right k) ∪ (⋃ k : ℕ, E_left k) := by
    rintro ω ⟨hG, hnotS⟩
    by_cases hanti : x * √lam + gluedWienerProcess t ω ≤ η * √lam
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hG, hanti⟩)))
    push Not at hanti
    simp only [S, mem_ofPred_eq, not_forall, not_lt] at hnotS
    obtain ⟨s, hs⟩ := hnotS
    have hid : (x * √lam + lam ^ 2 / 2) + gluedWienerProcess s ω - lam * (s : ℝ) + (s : ℝ) ^ 2 / 2 =
        (x * √lam + gluedWienerProcess t ω) +
          (gluedWienerProcess s ω - gluedWienerProcess t ω) + ((s : ℝ) - lam) ^ 2 / 2 := by
      ring
    rw [hid] at hs
    have hdev : η * √lam + ((s : ℝ) - lam) ^ 2 / 2 ≤
        |gluedWienerProcess s ω - gluedWienerProcess t ω| := by
      linarith [neg_le_abs (gluedWienerProcess s ω - gluedWienerProcess t ω)]
    by_cases hs_ge : t ≤ s
    · set u : ℝ≥0 := s - t
      have htu : t + u = s := add_tsub_cancel_of_le hs_ge
      have hu_coe : (u : ℝ) = (s : ℝ) - lam := NNReal.coe_sub hs_ge
      by_cases hu_le : u ≤ tδ
      · left; left; left; right
        refine ⟨u, ⟨bot_le, hu_le⟩, ?_⟩
        rw [htu]
        have hsq : 0 ≤ ((s : ℝ) - lam) ^ 2 / 2 := by positivity
        linarith
      · left; right
        have hu_gt : δ < (u : ℝ) := by
          have : tδ < u := not_le.mp hu_le
          exact NNReal.coe_lt_coe.mpr this
        obtain ⟨k, hk_lo, hk_hi⟩ := exists_dyadic_bracket hδ_pos hu_gt
        refine mem_iUnion.mpr ⟨k, u, ⟨bot_le, ?_⟩, ?_⟩
        · rw [← NNReal.coe_le_coe]
          simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat]
          exact hk_hi
        · rw [htu]
          have h1 : ((2 : ℝ) ^ k * δ) ^ 2 / 2 ≤ ((s : ℝ) - lam) ^ 2 / 2 := by
            rw [← hu_coe]
            have : 0 ≤ (2 : ℝ) ^ k * δ := by positivity
            nlinarith
          have h2 : 0 ≤ η * √lam := by positivity
          linarith
    · have hs_lt : s < t := not_le.mp hs_ge
      by_cases hs_near : t - tδ ≤ s
      · left; left; right
        set a : ℝ≥0 := t - tδ
        have ha_add : a + tδ = t := tsub_add_cancel_of_le htδ_le
        set u₁ : ℝ≥0 := s - a
        have hau₁ : a + u₁ = s := add_tsub_cancel_of_le hs_near
        have hu₁_le : u₁ ≤ tδ := by
          have : a + u₁ ≤ a + tδ := by rw [hau₁, ha_add]; exact hs_lt.le
          exact le_of_add_le_add_left this
        have htri : |gluedWienerProcess s ω - gluedWienerProcess t ω| ≤
            |gluedWienerProcess (a + u₁) ω - gluedWienerProcess a ω| +
              |gluedWienerProcess (a + tδ) ω - gluedWienerProcess a ω| := by
          rw [hau₁, ha_add]
          have heq : gluedWienerProcess s ω - gluedWienerProcess t ω =
              (gluedWienerProcess s ω - gluedWienerProcess a ω) -
                (gluedWienerProcess t ω - gluedWienerProcess a ω) := by ring
          rw [heq]
          exact abs_sub _ _
        have hsq : 0 ≤ ((s : ℝ) - lam) ^ 2 / 2 := by positivity
        by_cases h1 : (η * √lam) / 2 ≤ |gluedWienerProcess (a + u₁) ω - gluedWienerProcess a ω|
        · exact ⟨u₁, ⟨bot_le, hu₁_le⟩, h1⟩
        · exact ⟨tδ, ⟨bot_le, le_rfl⟩, by linarith⟩
      · right
        have hs_far : s < t - tδ := not_le.mp hs_near
        have hv_gt : δ < lam - (s : ℝ) := by
          have h1 : (s : ℝ) < ((t - tδ : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.mpr hs_far
          rw [NNReal.coe_sub htδ_le] at h1
          change (s : ℝ) < lam - δ at h1
          linarith
        obtain ⟨k, hk_lo, hk_hi⟩ := exists_dyadic_bracket hδ_pos hv_gt
        refine mem_iUnion.mpr ⟨k, ?_⟩
        set c : ℝ≥0 := (2 : ℝ≥0) ^ (k + 1) * tδ
        set a : ℝ≥0 := t - c
        have ha_le_s : a ≤ s := by
          rw [tsub_le_iff_right, ← NNReal.coe_le_coe]
          simp only [NNReal.coe_add]
          change lam ≤ (s : ℝ) + (2 : ℝ) ^ (k + 1) * δ
          linarith
        have ha_le_t : a ≤ t := tsub_le_self
        set u₁ : ℝ≥0 := s - a
        set u₂ : ℝ≥0 := t - a
        have hau₁ : a + u₁ = s := add_tsub_cancel_of_le ha_le_s
        have hau₂ : a + u₂ = t := add_tsub_cancel_of_le ha_le_t
        have hu₂_le : u₂ ≤ c := tsub_tsub_le
        have hu₁_le : u₁ ≤ c := (tsub_le_tsub_right hs_lt.le a).trans hu₂_le
        have htri : |gluedWienerProcess s ω - gluedWienerProcess t ω| ≤
            |gluedWienerProcess (a + u₁) ω - gluedWienerProcess a ω| +
              |gluedWienerProcess (a + u₂) ω - gluedWienerProcess a ω| := by
          rw [hau₁, hau₂]
          have heq : gluedWienerProcess s ω - gluedWienerProcess t ω =
              (gluedWienerProcess s ω - gluedWienerProcess a ω) -
                (gluedWienerProcess t ω - gluedWienerProcess a ω) := by ring
          rw [heq]
          exact abs_sub _ _
        have hpen : ((2 : ℝ) ^ k * δ) ^ 2 / 2 ≤ ((s : ℝ) - lam) ^ 2 / 2 := by
          have h0 : 0 ≤ (2 : ℝ) ^ k * δ := by positivity
          have hsq_eq : ((s : ℝ) - lam) ^ 2 = (lam - (s : ℝ)) ^ 2 := by ring
          rw [hsq_eq]
          nlinarith
        have hη_nn : 0 ≤ η * √lam := by positivity
        by_cases h1 : ((2 : ℝ) ^ k * δ) ^ 2 / 4 ≤
            |gluedWienerProcess (a + u₁) ω - gluedWienerProcess a ω|
        · exact ⟨u₁, ⟨bot_le, hu₁_le⟩, h1⟩
        · exact ⟨u₂, ⟨bot_le, hu₂_le⟩, by linarith⟩
  -- Bound each of the five pieces.
  have hanti_le : stdWienerInfinitePi.real A_anti ≤ η :=
    measureReal_gluedWiener_antiConc_le hlam x hη_pos
  have hnear_pos_le : stdWienerInfinitePi.real E_near_pos ≤ 8 * δ / (η ^ 2 * lam) := by
    have h1 := (isBrownianReal_gluedWienerProcess.shift t).measureReal_exists_abs_ge_le_exp
      htδ_pos (a := η * √lam) (by positivity)
    have h2 : exp (-((η * √lam) ^ 2 / (2 * (tδ : ℝ)))) ≤ 2 * δ / (η ^ 2 * lam) := by
      have hu : 0 < (η * √lam) ^ 2 / (2 * (tδ : ℝ)) := by positivity
      refine (exp_neg_le_one_div hu).trans_eq ?_
      change 1 / ((η * √lam) ^ 2 / (2 * δ)) = 2 * δ / (η ^ 2 * lam)
      rw [mul_pow, Real.sq_sqrt hlam.le]
      field_simp [hη_pos.ne', hlam.ne', hδ_pos.ne']
    calc stdWienerInfinitePi.real E_near_pos
        ≤ 4 * exp (-((η * √lam) ^ 2 / (2 * (tδ : ℝ)))) := h1
      _ ≤ 4 * (2 * δ / (η ^ 2 * lam)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 8 * δ / (η ^ 2 * lam) := by ring
  have hnear_neg_le : stdWienerInfinitePi.real E_near_neg ≤ 32 * δ / (η ^ 2 * lam) := by
    have h1 := (isBrownianReal_gluedWienerProcess.shift (t - tδ)).measureReal_exists_abs_ge_le_exp
      htδ_pos (a := (η * √lam) / 2) (by positivity)
    have h2 : exp (-(((η * √lam) / 2) ^ 2 / (2 * (tδ : ℝ)))) ≤ 8 * δ / (η ^ 2 * lam) := by
      have hu : 0 < ((η * √lam) / 2) ^ 2 / (2 * (tδ : ℝ)) := by positivity
      refine (exp_neg_le_one_div hu).trans_eq ?_
      change 1 / (((η * √lam) / 2) ^ 2 / (2 * δ)) = 8 * δ / (η ^ 2 * lam)
      rw [div_pow, mul_pow, Real.sq_sqrt hlam.le]
      field_simp [hη_pos.ne', hlam.ne', hδ_pos.ne']
      ring
    calc stdWienerInfinitePi.real E_near_neg
        ≤ 4 * exp (-(((η * √lam) / 2) ^ 2 / (2 * (tδ : ℝ)))) := h1
      _ ≤ 4 * (8 * δ / (η ^ 2 * lam)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 32 * δ / (η ^ 2 * lam) := by ring
  have hright_le : stdWienerInfinitePi.real (⋃ k : ℕ, E_right k) ≤ (512 / 7) / δ ^ 3 := by
    have hstep (k : ℕ) : stdWienerInfinitePi.real (E_right k) ≤
        (64 / δ ^ 3) * (1 / 8 : ℝ) ^ k := by
      have hhk : 0 < (2 : ℝ≥0) ^ (k + 1) * tδ := by positivity
      have h1 := (isBrownianReal_gluedWienerProcess.shift t).measureReal_exists_abs_ge_le_exp
        hhk (a := ((2 : ℝ) ^ k * δ) ^ 2 / 2) (by positivity)
      have hu : 0 < (((2 : ℝ) ^ k * δ) ^ 2 / 2) ^ 2 /
          (2 * (((2 : ℝ≥0) ^ (k + 1) * tδ : ℝ≥0) : ℝ)) :=
        by positivity
      have h2 := exp_neg_le_one_div hu
      have halg : 4 * (1 / ((((2 : ℝ) ^ k * δ) ^ 2 / 2) ^ 2 /
          (2 * (((2 : ℝ≥0) ^ (k + 1) * tδ : ℝ≥0) : ℝ)))) = (64 / δ ^ 3) * (1 / 8 : ℝ) ^ k := by
        have hcoe : (((2 : ℝ≥0) ^ (k + 1) * tδ : ℝ≥0) : ℝ) = (2 : ℝ) ^ (k + 1) * δ := by
          simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat]; rfl
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        have hpow : (1 / 8 : ℝ) ^ k = 1 / ((2 : ℝ) ^ k) ^ 3 := by
          rw [one_div, one_div, inv_pow, ← pow_mul, mul_comm k 3, pow_mul]
          norm_num
        rw [hcoe, hpow, pow_succ]
        field_simp [hδ_pos.ne', h2k]
        ring
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_eq halg)
    have hsum : Summable (fun k : ℕ ↦ (64 / δ ^ 3) * (1 / 8 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine (measureReal_iUnion_le_tsum E_right (fun _ ↦ by positivity) hsum hstep).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hleft_le : stdWienerInfinitePi.real (⋃ k : ℕ, E_left k) ≤ (2048 / 7) / δ ^ 3 := by
    have hstep (k : ℕ) : stdWienerInfinitePi.real (E_left k) ≤
        (256 / δ ^ 3) * (1 / 8 : ℝ) ^ k := by
      have hhk : 0 < (2 : ℝ≥0) ^ (k + 1) * tδ := by positivity
      have h1 := (isBrownianReal_gluedWienerProcess.shift
        (t - (2 : ℝ≥0) ^ (k + 1) * tδ)).measureReal_exists_abs_ge_le_exp
        hhk (a := ((2 : ℝ) ^ k * δ) ^ 2 / 4) (by positivity)
      have hu : 0 < (((2 : ℝ) ^ k * δ) ^ 2 / 4) ^ 2 /
          (2 * (((2 : ℝ≥0) ^ (k + 1) * tδ : ℝ≥0) : ℝ)) :=
        by positivity
      have h2 := exp_neg_le_one_div hu
      have halg : 4 * (1 / ((((2 : ℝ) ^ k * δ) ^ 2 / 4) ^ 2 /
          (2 * (((2 : ℝ≥0) ^ (k + 1) * tδ : ℝ≥0) : ℝ)))) = (256 / δ ^ 3) * (1 / 8 : ℝ) ^ k := by
        have hcoe : (((2 : ℝ≥0) ^ (k + 1) * tδ : ℝ≥0) : ℝ) = (2 : ℝ) ^ (k + 1) * δ := by
          simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat]; rfl
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        have hpow : (1 / 8 : ℝ) ^ k = 1 / ((2 : ℝ) ^ k) ^ 3 := by
          rw [one_div, one_div, inv_pow, ← pow_mul, mul_comm k 3, pow_mul]
          norm_num
        rw [hcoe, hpow, pow_succ]
        field_simp [hδ_pos.ne', h2k]
        ring
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_eq halg)
    have hsum : Summable (fun k : ℕ ↦ (256 / δ ^ 3) * (1 / 8 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine (measureReal_iUnion_le_tsum E_left (fun _ ↦ by positivity) hsum hstep).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  -- Combine via union bound on G \ S.
  have hdiff_le : cdf (gaussianReal 0 1) x - parabolicSurvival (x * √lam + lam ^ 2 / 2) lam ≤
      stdWienerInfinitePi.real (G \ S) := by
    rw [← measureReal_gluedWiener_add_pos_eq_cdf hlam x,
      parabolicSurvival_eq_of_isBrownianReal isBrownianReal_gluedWienerProcess]
    have hsub : G ⊆ S ∪ (G \ S) := fun ω hω ↦ by
      by_cases hS : ω ∈ S
      · exact Or.inl hS
      · exact Or.inr ⟨hω, hS⟩
    have hm1 := (measureReal_mono (μ := stdWienerInfinitePi) hsub).trans
      (measureReal_union_le S (G \ S))
    linarith
  have hGs_le : stdWienerInfinitePi.real (G \ S) ≤
      η + 40 * δ / (η ^ 2 * lam) + (2560 / 7) / δ ^ 3 := by
    have h1 := measureReal_mono (μ := stdWienerInfinitePi) hcover
    have h2 := measureReal_union_le (μ := stdWienerInfinitePi)
      (A_anti ∪ E_near_pos ∪ E_near_neg ∪ ⋃ k, E_right k) (⋃ k, E_left k)
    have h3 := measureReal_union_le (μ := stdWienerInfinitePi)
      (A_anti ∪ E_near_pos ∪ E_near_neg) (⋃ k, E_right k)
    have h4 := measureReal_union_le (μ := stdWienerInfinitePi)
      (A_anti ∪ E_near_pos) E_near_neg
    have h5 := measureReal_union_le (μ := stdWienerInfinitePi) A_anti E_near_pos
    have hsum_near : 8 * δ / (η ^ 2 * lam) + 32 * δ / (η ^ 2 * lam) =
        40 * δ / (η ^ 2 * lam) := by ring
    have hsum_tail : (512 / 7 : ℝ) / δ ^ 3 + (2048 / 7 : ℝ) / δ ^ 3 =
        (2560 / 7 : ℝ) / δ ^ 3 := by ring
    linarith [hanti_le, hnear_pos_le, hnear_neg_le, hright_le, hleft_le, hsum_near, hsum_tail]
  -- Simplify powers of lam.
  have hterm2 : δ / (η ^ 2 * lam) = lam ^ (-(3 / 10 : ℝ)) := by
    dsimp only [δ, η]
    rw [← Real.rpow_natCast (lam ^ (-(3 / 10 : ℝ))) 2, ← Real.rpow_mul hlam.le,
      ← Real.rpow_add_one hlam.ne', ← Real.rpow_sub hlam]
    congr 1
    norm_num
  have hterm3 : 1 / δ ^ 3 = lam ^ (-(3 / 10 : ℝ)) := by
    dsimp only [δ]
    rw [← Real.rpow_natCast (lam ^ (1 / 10 : ℝ)) 3, ← Real.rpow_mul hlam.le,
      one_div, ← Real.rpow_neg hlam.le]
    congr 1
    norm_num
  have hfinal : η + 40 * δ / (η ^ 2 * lam) + (2560 / 7) / δ ^ 3 ≤
      407 * lam ^ (-(3 / 10 : ℝ)) := by
    have heq2 : 40 * δ / (η ^ 2 * lam) = 40 * (δ / (η ^ 2 * lam)) := by ring
    have heq3 : (2560 / 7 : ℝ) / δ ^ 3 = (2560 / 7) * (1 / δ ^ 3) := by ring
    rw [heq2, heq3, hterm2, hterm3]
    have hpos : 0 ≤ lam ^ (-(3 / 10 : ℝ)) := (Real.rpow_pos_of_pos hlam _).le
    change lam ^ (-(3 / 10 : ℝ)) + 40 * lam ^ (-(3 / 10 : ℝ)) +
      (2560 / 7) * lam ^ (-(3 / 10 : ℝ)) ≤ 407 * lam ^ (-(3 / 10 : ℝ))
    nlinarith
  linarith

/-- **Uniform Gaussian consistency of `parabolicSurvival` in Gaussian-scaled coordinates**:
`⨆ x : ℝ, |parabolicSurvival (x * √λ + λ² / 2) λ - Φ(x)| → 0` as `λ → +∞`. -/
theorem tendsto_iSup_abs_parabolicSurvival_sub_cdf :
    Tendsto (fun lam : ℝ ↦
        ⨆ x : ℝ, |parabolicSurvival (x * √lam + lam ^ 2 / 2) lam - cdf (gaussianReal 0 1) x|)
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun lam : ℝ ↦ (407 : ℝ) * lam ^ (-(3 / 10 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 10)).const_mul (407 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine Eventually.of_forall fun lam ↦ ?_
    exact Real.iSup_nonneg fun x ↦ abs_nonneg _
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact ciSup_le fun x ↦ abs_parabolicSurvival_gaussian_scale_sub_cdf_le hlam x

/-- **Uniform Gaussian consistency of `parabolicSurvival` in centered coordinates**:
`⨆ x₀ : ℝ, |parabolicSurvival (x₀ + λ² / 2) λ - Φ(x₀ / √λ)| → 0` as `λ → +∞`. -/
theorem tendsto_iSup_abs_parabolicSurvival_centered_sub_cdf :
    Tendsto (fun lam : ℝ ↦
        ⨆ x₀ : ℝ, |parabolicSurvival (x₀ + lam ^ 2 / 2) lam -
          cdf (gaussianReal 0 1) (x₀ / √lam)|)
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun lam : ℝ ↦ (407 : ℝ) * lam ^ (-(3 / 10 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 10)).const_mul (407 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine Eventually.of_forall fun lam ↦ ?_
    exact Real.iSup_nonneg fun x₀ ↦ abs_nonneg _
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    refine ciSup_le fun x₀ ↦ ?_
    have hsqrt : (x₀ / √lam) * √lam = x₀ := div_mul_cancel₀ x₀ (Real.sqrt_pos.mpr hlam).ne'
    simpa only [hsqrt] using abs_parabolicSurvival_gaussian_scale_sub_cdf_le hlam (x₀ / √lam)

/-- **Domain-authentic Wiener-space witness** for the parabolic-drift Brownian survival theory:
the canonical glued Wiener process on `stdWienerInfinitePi` is a standard Brownian motion whose
parabolic survival function `parabolicSurvival` is jointly continuous, vanishes at `x = 0`, takes
values strictly in `(0, 1)` at `(1, 0)`, and satisfies uniform Gaussian consistency as `λ → +∞`. -/
theorem exists_gluedWiener_parabolicSurvival_witness :
    IsBrownianReal gluedWienerProcess stdWienerInfinitePi ∧
      parabolicSurvival 0 0 = 0 ∧
      0 < parabolicSurvival 1 0 ∧
      parabolicSurvival 1 0 < 1 ∧
      Continuous (Function.uncurry parabolicSurvival) ∧
      Tendsto (fun lam : ℝ ↦
          ⨆ x : ℝ, |parabolicSurvival (x * √lam + lam ^ 2 / 2) lam - cdf (gaussianReal 0 1) x|)
        atTop (𝓝 0) :=
  ⟨isBrownianReal_gluedWienerProcess,
    parabolicSurvival_of_nonpos le_rfl 0,
    parabolicSurvival_pos_of_pos zero_lt_one 0,
    parabolicSurvival_lt_one 1 0,
    continuous_parabolicSurvival,
    tendsto_iSup_abs_parabolicSurvival_sub_cdf⟩

end UniformGaussianConsistency

end ProbabilityTheory
