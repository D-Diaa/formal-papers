module

public import PaperLib.Statistics.GoodnessOfFit.PearsonChiSquared.Basic
public import PaperLib.Statistics.Resampling.Bootstrap
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import TauCeti.Probability.Distributions.Multinomial.Moments

/-!
# Uniform Multinomial Pearson Chi-Squared Size, Moments, and Power

Exact expectation, null second-moment bounds, finite-sample size control, and minimax $\ell_1$
separation type-II error bound for the uniform Pearson goodness-of-fit statistic
`ProbabilityTheory.pearsonUniformStat` under `multinomialMeasure n p`:

1. `ProbabilityTheory.integral_pearsonUniformStat_eq`: exact mean formula
   `E[U_{n, L}(W)] = L - 1 + (n - 1) L ∑ i, (p_i - 1 / L)^2`.
2. `ProbabilityTheory.integral_pearsonUniformStat_sub_sq_le`: null second-moment bounds
   `E[(U_{n, L}(W) - (L - 1))^2] ≤ 2 (L - 1)` and `E[(U_{n, L}(W) - L)^2] ≤ 2 L`.
3. `ProbabilityTheory.pearsonChiSquared_uniform_size_le`: finite-sample size bound at level `α`
   with threshold `L + √(2 L / α)`.
4. `ProbabilityTheory.pearsonChiSquared_uniform_typeII_le`: finite-sample type-II error bound `≤ β`
   under the $\ell_1$ separation condition `32 L^{1/4} / √n * max(1/√α, 1/β)^{1/2} ≤ ∑ |p_i - 1/L|`.
5. `ProbabilityTheory.exists_nontrivial_pearsonUniform_witness`: concrete `Fin 2` witnesses.

## Main declarations

* `ProbabilityTheory.integral_pearsonUniformStat_eq`
* `ProbabilityTheory.integral_pearsonUniformStat_sub_sq_le`
* `ProbabilityTheory.pearsonChiSquared_uniform_size_le`
* `ProbabilityTheory.pearsonChiSquared_uniform_typeII_le`
* `ProbabilityTheory.exists_nontrivial_pearsonUniform_witness`
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

private lemma sum_weights_sub_inv_card_sq_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    ∑ i : ι, (p.weights i : ℝ) ^ 2 =
      1 / (Fintype.card ι : ℝ) + ∑ i : ι, ((p.weights i : ℝ) - 1 / (Fintype.card ι : ℝ)) ^ 2 := by
  have hL : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htot : ∑ i : ι, (p.weights i : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  have h1 : ∀ i : ι, ((p.weights i : ℝ) - 1 / (Fintype.card ι : ℝ)) ^ 2 =
      (p.weights i : ℝ) ^ 2 - (2 / (Fintype.card ι : ℝ)) * (p.weights i : ℝ) +
        (1 / (Fintype.card ι : ℝ)) ^ 2 := fun _ ↦ by ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, htot,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hL]; ring

private lemma ae_sum_multinomialMeasure {ι : Type*} [Fintype ι] (n : ℕ)
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    ∀ᵐ w ∂multinomialMeasure n p, ∑ i : ι, w i = n := by
  let _ := isProbabilityMeasure_multinomialMeasure n p
  have h := multinomialMeasure_sum_eq n p
  have hm : MeasurableSet {w : ι → ℕ | ∑ i : ι, w i = n} :=
    (measurableSet_singleton n).preimage
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
  have hcompl : multinomialMeasure n p {w : ι → ℕ | ∑ i : ι, w i = n}ᶜ = 0 := by
    rw [measure_compl hm (measure_ne_top _ _), h, measure_univ, tsub_self]
  exact ae_iff.mpr hcompl

/-- **Exact expectation of the uniform Pearson statistic**: for `W ~ multinomialMeasure n p`
with `n ≥ 1` and `Nonempty ι`,
`E[pearsonUniformStat n (W ω)] = L - 1 + (n - 1) * L * ∑ i, (p_i - 1 / L)^2`. -/
theorem integral_pearsonUniformStat_eq {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n)
    (p : Convexity.StdSimplex ℝ≥0 ι) {W : Ω → ι → ℕ}
    (hW : HasLaw W (multinomialMeasure n p) P) :
    ∫ ω, pearsonUniformStat n (W ω) ∂P =
      (Fintype.card ι : ℝ) - 1 +
        ((n : ℝ) - 1) * (Fintype.card ι : ℝ) *
          ∑ i : ι, ((p.weights i : ℝ) - 1 / (Fintype.card ι : ℝ)) ^ 2 := by
  classical
  let μ := multinomialMeasure n p
  let _ := isProbabilityMeasure_multinomialMeasure n p
  let L : ℝ := Fintype.card ι
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr Fintype.card_pos
  rw [← integral_map hW.aemeasurable (measurable_pearsonUniformStat n).aestronglyMeasurable,
    hW.map_eq]
  change ∫ w, pearsonUniformStat n w ∂μ = _
  have hsplit : ∀ (w : ι → ℕ) (i : ι), ((w i : ℝ) - (n : ℝ) / L) ^ 2 =
      ((w i : ℝ) - (n : ℝ) * p.weights i) ^ 2 +
        2 * (n : ℝ) * ((p.weights i : ℝ) - 1 / L) * ((w i : ℝ) - (n : ℝ) * p.weights i) +
        (n : ℝ) ^ 2 * ((p.weights i : ℝ) - 1 / L) ^ 2 := fun w i ↦ by
    have hdiff : (w i : ℝ) - (n : ℝ) / L =
        ((w i : ℝ) - (n : ℝ) * p.weights i) + (n : ℝ) * ((p.weights i : ℝ) - 1 / L) := by ring
    rw [hdiff]; ring
  simp_rw [pearsonUniformStat_apply, integral_const_mul]
  change (L / n) * ∫ w, ∑ i : ι, ((w i : ℝ) - (n : ℝ) / L) ^ 2 ∂μ = _
  simp_rw [hsplit]; rw [integral_finsetSum _ fun _ _ ↦ integrable_multinomialMeasure _ n p]
  have hterm : ∀ i : ι, ∫ w : ι → ℕ,
      (((w i : ℝ) - (n : ℝ) * p.weights i) ^ 2 +
        2 * (n : ℝ) * ((p.weights i : ℝ) - 1 / L) * ((w i : ℝ) - (n : ℝ) * p.weights i) +
        (n : ℝ) ^ 2 * ((p.weights i : ℝ) - 1 / L) ^ 2) ∂μ =
      (n : ℝ) * ((p.weights i : ℝ) - (p.weights i : ℝ) ^ 2) +
        (n : ℝ) ^ 2 * ((p.weights i : ℝ) - 1 / L) ^ 2 := fun i ↦ by
    have hXm : Measurable (fun w : ι → ℕ ↦ (w i : ℝ)) :=
      measurable_from_top.comp (measurable_pi_apply i)
    have hEX : ∫ w : ι → ℕ, (w i : ℝ) ∂μ = (n : ℝ) * p.weights i :=
      integral_cast_apply_multinomialMeasure n p i
    have hVar : ∫ w : ι → ℕ, ((w i : ℝ) - (n : ℝ) * p.weights i) ^ 2 ∂μ =
        (n : ℝ) * ((p.weights i : ℝ) - (p.weights i : ℝ) ^ 2) := by
      rw [← hEX, ← variance_eq_integral hXm.aemeasurable, ← covariance_self hXm.aemeasurable,
        covariance_cast_apply_multinomialMeasure]
      simp only [↓reduceIte]; ring
    have hLin : ∫ w : ι → ℕ, 2 * (n : ℝ) * ((p.weights i : ℝ) - 1 / L) *
        ((w i : ℝ) - (n : ℝ) * p.weights i) ∂μ = 0 := by
      rw [integral_const_mul, integral_sub (integrable_multinomialMeasure _ n p)
        (integrable_const _), hEX, integral_const, probReal_univ, one_smul, sub_self, mul_zero]
    rw [integral_add (integrable_multinomialMeasure _ n p) (integrable_const _),
      integral_add (integrable_multinomialMeasure _ n p) (integrable_multinomialMeasure _ n p),
      hVar, hLin, integral_const, probReal_univ, one_smul, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have htot : ∑ i : ι, (p.weights i : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  rw [htot, sum_weights_sub_inv_card_sq_eq p]
  change (L / n) * (n * (1 - (1 / L + ∑ i : ι, ((p.weights i : ℝ) - 1 / L) ^ 2)) +
      n ^ 2 * ∑ i : ι, ((p.weights i : ℝ) - 1 / L) ^ 2) =
    L - 1 + (n - 1) * L * ∑ i : ι, ((p.weights i : ℝ) - 1 / L) ^ 2
  field_simp [hn_pos.ne', hL_pos.ne']; ring

/-- **Uniform Pearson variance and second-moment bounds**: under `W ~ multinomialMeasure n
(uniformStdSimplex ι)` with `n ≥ 1` and `Nonempty ι`,
`∫ ω, (pearsonUniformStat n (W ω) - (L - 1)) ^ 2 ∂P ≤ 2 * (L - 1)` and
`∫ ω, (pearsonUniformStat n (W ω) - L) ^ 2 ∂P ≤ 2 * L`. -/
theorem integral_pearsonUniformStat_sub_sq_le {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n)
    {W : Ω → ι → ℕ}
    (hW : HasLaw W (multinomialMeasure n (uniformStdSimplex ι)) P) :
    ∫ ω, (pearsonUniformStat n (W ω) - ((Fintype.card ι : ℝ) - 1)) ^ 2 ∂P ≤
        2 * ((Fintype.card ι : ℝ) - 1) ∧
      ∫ ω, (pearsonUniformStat n (W ω) - (Fintype.card ι : ℝ)) ^ 2 ∂P ≤
        2 * (Fintype.card ι : ℝ) := by
  classical
  let p := uniformStdSimplex ι
  let L : ℝ := Fintype.card ι
  let ν := multinomialMeasure n p
  let _ := isProbabilityMeasure_multinomialMeasure n p
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr Fintype.card_pos
  have hL1 : 0 ≤ L - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
  let aL : ι → ℝ≥0 := fun _ ↦ (Fintype.card ι : ℝ≥0)
  have hp_w : ∀ i : ι, (p.weights i : ℝ) = 1 / L := fun i ↦ by
    simp [p, L, uniformStdSimplex_weights, one_div]
  have ha_w : ∀ i : ι, (aL i : ℝ) = L := fun _ ↦ rfl
  have hp_sq : ∑ i : ι, (aL i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 2 = L := by
    have hp : ∀ i : ι, (aL i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 2 = 1 := fun i ↦ by
      rw [ha_w i, hp_w i]; field_simp [hL_pos.ne']
    simp only [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; rfl
  have hp_cube : ∑ i : ι, (aL i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 3 = 1 := by
    have hp : ∀ i : ι, (aL i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 3 = 1 / L := fun i ↦ by
      rw [ha_w i, hp_w i]; field_simp [hL_pos.ne']
    simp only [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel hL_pos.ne'
  have hp_sum2 : ∑ i : ι, (aL i : ℝ) * (p.weights i : ℝ) ^ 2 = 1 := by
    have hp : ∀ i : ι, (aL i : ℝ) * (p.weights i : ℝ) ^ 2 = 1 / L := fun i ↦ by
      rw [ha_w i, hp_w i]; field_simp [hL_pos.ne']
    simp only [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel hL_pos.ne'
  let C : (ι → ℕ) → ℝ := fun w ↦ ∑ i : ι, (aL i : ℝ) *
    (((w i : ℝ) - n * p.weights i) ^ 2 - (w i : ℝ) + n * (p.weights i : ℝ) ^ 2)
  have hU_ae : ∀ᵐ w ∂ν, (pearsonUniformStat n w - (L - 1)) ^ 2 = (C w / n) ^ 2 := by
    filter_upwards [ae_sum_multinomialMeasure n p] with w hw
    have hsum_w : ∑ i : ι, (w i : ℝ) = n := by exact_mod_cast hw
    have hCw : C w = (n : ℝ) * (pearsonUniformStat n w - (L - 1)) := by
      have hterm : ∀ i : ι, (aL i : ℝ) *
          (((w i : ℝ) - n * p.weights i) ^ 2 - (w i : ℝ) + n * (p.weights i : ℝ) ^ 2) =
          L * ((w i : ℝ) - n / L) ^ 2 - L * (w i : ℝ) + n / L := fun i ↦ by
        rw [ha_w i, hp_w i]; field_simp [hL_pos.ne']
      simp only [C, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hsum_w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change L * ∑ i : ι, ((w i : ℝ) - n / L) ^ 2 - L * n + L * (n / L) =
        (n : ℝ) * (pearsonUniformStat n w - (L - 1))
      rw [pearsonUniformStat_apply, mul_div_cancel₀ _ hL_pos.ne']
      change L * ∑ i : ι, ((w i : ℝ) - n / L) ^ 2 - L * n + n =
        n * ((L / n) * ∑ i : ι, ((w i : ℝ) - n / L) ^ 2 - (L - 1))
      field_simp [hn_pos.ne']; ring
    rw [hCw, mul_div_cancel_left₀ _ hn_pos.ne']
  have hm1 : Measurable (fun w : ι → ℕ ↦ (pearsonUniformStat n w - (L - 1)) ^ 2) :=
    ((measurable_pearsonUniformStat n).sub measurable_const).pow_const 2
  have hbound1_nu : ∫ w, (pearsonUniformStat n w - (L - 1)) ^ 2 ∂ν ≤ 2 * (L - 1) := by
    rw [integral_congr_ae hU_ae]
    simp_rw [div_pow]; rw [integral_div]
    have hC_eq := integral_weightedChiSquaredContrast_sq_eq n p aL (HasLaw.id (μ := ν))
    change ∫ w, C w ^ 2 ∂ν = _ at hC_eq
    simp only [hp_sq, hp_cube, hp_sum2, one_pow, sub_self, mul_zero, sub_zero] at hC_eq
    rw [hC_eq]
    have hvar : (2 * (n : ℝ) * ((n : ℝ) - 1) * (L - 1)) / (n : ℝ) ^ 2 =
        2 * (((n : ℝ) - 1) / (n : ℝ)) * (L - 1) := by field_simp [hn_pos.ne']
    have hn_le : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hn_pos.le
    calc (2 * (n : ℝ) * ((n : ℝ) - 1) * (L - 1)) / (n : ℝ) ^ 2
        = 2 * (((n : ℝ) - 1) / (n : ℝ)) * (L - 1) := hvar
      _ ≤ 2 * 1 * (L - 1) := by gcongr
      _ = 2 * (L - 1) := by ring
  have hbound1 : ∫ ω, (pearsonUniformStat n (W ω) - (L - 1)) ^ 2 ∂P ≤ 2 * (L - 1) := by
    rw [← integral_map hW.aemeasurable hm1.aestronglyMeasurable, hW.map_eq]; exact hbound1_nu
  have hmean : ∫ w, pearsonUniformStat n w ∂ν = L - 1 := by
    have h0 := integral_pearsonUniformStat_eq hn p (HasLaw.id (μ := ν))
    have hw0 : ∀ i : ι, ((p.weights i : ℝ) - 1 / (Fintype.card ι : ℝ)) ^ 2 = 0 := fun i ↦ by
      rw [hp_w i, sub_self, zero_pow two_ne_zero]
    simpa only [L, id_eq, hw0, Finset.sum_const_zero, mul_zero, add_zero] using h0
  have hm2 : Measurable (fun w : ι → ℕ ↦ (pearsonUniformStat n w - L) ^ 2) :=
    ((measurable_pearsonUniformStat n).sub measurable_const).pow_const 2
  have hbound2 : ∫ ω, (pearsonUniformStat n (W ω) - L) ^ 2 ∂P ≤ 2 * L := by
    rw [← integral_map hW.aemeasurable hm2.aestronglyMeasurable, hW.map_eq]
    change ∫ w, (pearsonUniformStat n w - L) ^ 2 ∂ν ≤ 2 * L
    have hexp : ∀ w : ι → ℕ, (pearsonUniformStat n w - L) ^ 2 =
        ((pearsonUniformStat n w - (L - 1)) ^ 2 -
          2 * (pearsonUniformStat n w - (L - 1))) + 1 := fun w ↦ by ring
    have hlin : ∫ w : ι → ℕ, 2 * (pearsonUniformStat n w - (L - 1)) ∂ν = 0 := by
      rw [integral_const_mul, integral_sub (integrable_multinomialMeasure _ n p)
        (integrable_const _), hmean, integral_const, probReal_univ, one_smul, sub_self, mul_zero]
    have hsub1 : ∫ w : ι → ℕ, ((pearsonUniformStat n w - (L - 1)) ^ 2 -
        2 * (pearsonUniformStat n w - (L - 1))) ∂ν =
        ∫ w, (pearsonUniformStat n w - (L - 1)) ^ 2 ∂ν := by
      rw [integral_sub (integrable_multinomialMeasure _ n p) (integrable_multinomialMeasure _ n p),
        hlin, sub_zero]
    simp_rw [hexp]
    rw [integral_add (integrable_multinomialMeasure _ n p) (integrable_const (1 : ℝ)), hsub1,
      integral_const, probReal_univ, one_smul]
    linarith [hbound1_nu]
  exact ⟨hbound1, hbound2⟩

/-- **Finite-sample size bound for the uniform Pearson chi-squared test**: for
`W ~ multinomialMeasure n (uniformStdSimplex ι)` with `n ≥ 1`, `Nonempty ι`, and `α > 0`,
$$
\mathbb{P}\!\left(U_{n, L}(W) \ge L + \sqrt{\frac{2 L}{\alpha}}\right) \le \alpha,
$$
where `L = Fintype.card ι`. -/
theorem pearsonChiSquared_uniform_size_le {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n)
    {W : Ω → ι → ℕ}
    (hW : HasLaw W (multinomialMeasure n (uniformStdSimplex ι)) P)
    {α : ℝ} (hα : 0 < α) :
    P.real {ω | (Fintype.card ι : ℝ) + √(2 * Fintype.card ι / α) ≤
      pearsonUniformStat n (W ω)} ≤ α := by
  let L : ℝ := Fintype.card ι
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr Fintype.card_pos
  let _ := isProbabilityMeasure_multinomialMeasure n (uniformStdSimplex ι)
  let _ := hW.isProbabilityMeasure
  have hint : Integrable (fun ω ↦ (pearsonUniformStat n (W ω) - L) ^ 2) P := by
    have hm : Measurable (fun w : ι → ℕ ↦ (pearsonUniformStat n w - L) ^ 2) :=
      ((measurable_pearsonUniformStat n).sub measurable_const).pow_const 2
    exact (integrable_map_measure hm.aestronglyMeasurable hW.aemeasurable).mp
      (hW.map_eq ▸ integrable_multinomialMeasure _ n (uniformStdSimplex ι))
  have hsub : {ω | L + √(2 * L / α) ≤ pearsonUniformStat n (W ω)} ⊆
      {ω | 2 * L / α ≤ (pearsonUniformStat n (W ω) - L) ^ 2} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (by linarith : √(2 * L / α) ≤ pearsonUniformStat n (W ω) - L) 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (ae_of_all _ fun ω ↦ sq_nonneg (pearsonUniformStat n (W ω) - L)) hint (2 * L / α)
  have hbound : (2 * L / α) * P.real {ω | L + √(2 * L / α) ≤ pearsonUniformStat n (W ω)} ≤
      (2 * L / α) * α := calc
    (2 * L / α) * P.real {ω | L + √(2 * L / α) ≤ pearsonUniformStat n (W ω)}
        ≤ (2 * L / α) * P.real {ω | 2 * L / α ≤ (pearsonUniformStat n (W ω) - L) ^ 2} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)
    _ ≤ ∫ ω, (pearsonUniformStat n (W ω) - L) ^ 2 ∂P := hmarkov
    _ ≤ 2 * L := (integral_pearsonUniformStat_sub_sq_le hn hW).2
    _ = (2 * L / α) * α := by field_simp [hα.ne']
  exact le_of_mul_le_mul_left hbound (by positivity)

private lemma variance_linear_contrast_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    ∫ w, (2 * (Fintype.card ι : ℝ) * ∑ i : ι,
        ((p.weights i : ℝ) - 1 / (Fintype.card ι : ℝ)) * ((w i : ℝ) - (n : ℝ) * p.weights i)) ^ 2
      ∂multinomialMeasure n p ≤
      4 * (n : ℝ) * (Fintype.card ι : ℝ) *
          (∑ i : ι, ((p.weights i : ℝ) - 1 / (Fintype.card ι : ℝ)) ^ 2) +
        4 * (n : ℝ) * (Fintype.card ι : ℝ) ^ 2 *
          (∑ i : ι, ((p.weights i : ℝ) - 1 / (Fintype.card ι : ℝ)) ^ 2) *
          √(∑ i : ι, ((p.weights i : ℝ) - 1 / (Fintype.card ι : ℝ)) ^ 2) := by
  classical
  let L : ℝ := Fintype.card ι
  let δ : ι → ℝ := fun i ↦ (p.weights i : ℝ) - 1 / L
  let Δ₂ : ℝ := ∑ i : ι, δ i ^ 2
  let ν := multinomialMeasure n p
  let _ := isProbabilityMeasure_multinomialMeasure n p
  let Y : ι → (ι → ℕ) → ℝ := fun i w ↦ δ i * (w i : ℝ)
  have hYm : ∀ i, Measurable (Y i) :=
    fun i ↦ (measurable_from_top.comp (measurable_pi_apply i)).const_mul _
  have hYLp : ∀ i, MemLp (Y i) 2 ν := fun i ↦
    (memLp_two_iff_integrable_sq_norm (hYm i).aestronglyMeasurable).2
      (integrable_multinomialMeasure _ n p)
  have hEsum : ∫ v, ∑ i : ι, Y i v ∂ν = ∑ i : ι, δ i * ((n : ℝ) * p.weights i) := by
    rw [integral_finsetSum _ fun _ _ ↦ integrable_multinomialMeasure _ n p]
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp [Y]; rw [integral_const_mul, integral_cast_apply_multinomialMeasure]
  have hVar_eq : ∫ w, (2 * L * ∑ i : ι, δ i * ((w i : ℝ) - (n : ℝ) * p.weights i)) ^ 2 ∂ν =
      4 * L ^ 2 * Var[fun w ↦ ∑ i : ι, Y i w; ν] := by
    have hrew : (fun w : ι → ℕ ↦
        (2 * L * ∑ i : ι, δ i * ((w i : ℝ) - (n : ℝ) * p.weights i)) ^ 2) =
        fun w ↦ (4 * L ^ 2) * ((∑ i : ι, Y i w) - ∫ v, (∑ i : ι, Y i v) ∂ν) ^ 2 := by
      funext w; rw [hEsum]; dsimp [Y]; simp_rw [← Finset.sum_sub_distrib, ← mul_sub]; ring
    rw [hrew, integral_const_mul,
      variance_eq_integral (Finset.measurable_sum Finset.univ fun i _ ↦ hYm i).aemeasurable]
  have hVar_val : Var[fun w ↦ ∑ i : ι, Y i w; ν] =
      (n : ℝ) * (∑ i : ι, δ i ^ 2 * (p.weights i : ℝ) -
        (∑ i : ι, δ i * (p.weights i : ℝ)) ^ 2) := by
    rw [← covariance_self (Finset.measurable_sum Finset.univ fun i _ ↦ hYm i).aemeasurable,
      covariance_fun_sum_fun_sum hYLp hYLp]
    have hcov : ∀ i j : ι, cov[Y i, Y j; ν] =
        (n : ℝ) * ((if i = j then δ i ^ 2 * (p.weights i : ℝ) else 0) -
          (δ i * (p.weights i : ℝ)) * (δ j * (p.weights j : ℝ))) := fun i j ↦ by
      dsimp [Y]; rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_cast_apply_multinomialMeasure]
      split_ifs with h <;> [subst h; skip] <;> ring
    simp_rw [hcov, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_mul_sum, sq]
  have hsum_le : ∑ i : ι, δ i ^ 2 * (p.weights i : ℝ) ≤ Δ₂ / L + Δ₂ * √Δ₂ := by
    have hpw : ∀ i : ι, δ i ^ 2 * (p.weights i : ℝ) = δ i ^ 2 / L + δ i ^ 2 * δ i := fun i ↦ by
      have hp : (p.weights i : ℝ) = 1 / L + δ i := by dsimp [δ]; ring
      rw [hp]; ring
    simp_rw [hpw, Finset.sum_add_distrib, ← Finset.sum_div]
    refine add_le_add le_rfl ?_
    calc ∑ i : ι, δ i ^ 2 * δ i ≤ ∑ i : ι, δ i ^ 2 * √Δ₂ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
            (Finset.single_le_sum (fun j _ ↦ sq_nonneg (δ j)) (Finset.mem_univ i))) (sq_nonneg _)
      _ = Δ₂ * √Δ₂ := by rw [← Finset.sum_mul]
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr Fintype.card_pos
  have hVar_le : Var[fun w ↦ ∑ i : ι, Y i w; ν] ≤ (n : ℝ) * (Δ₂ / L + Δ₂ * √Δ₂) := by
    rw [hVar_val]
    exact mul_le_mul_of_nonneg_left ((sub_le_self _ (sq_nonneg _)).trans hsum_le)
      (Nat.cast_nonneg _)
  rw [hVar_eq]
  calc 4 * L ^ 2 * Var[fun w ↦ ∑ i : ι, Y i w; ν]
      ≤ 4 * L ^ 2 * ((n : ℝ) * (Δ₂ / L + Δ₂ * √Δ₂)) := by gcongr
    _ = 4 * (n : ℝ) * L * Δ₂ + 4 * (n : ℝ) * L ^ 2 * Δ₂ * √Δ₂ := by field_simp [hL_pos.ne']

/-- **Finite-sample type-II error (power) bound for the uniform Pearson chi-squared test**:
if `W ~ multinomialMeasure n p` with `n ≥ 1`, `Nonempty ι`, `α, β > 0`, and
$$
\sum_{i \in \iota} \left|p_i - \frac{1}{L}\right|
  \ge \frac{32 L^{1/4}}{\sqrt{n}}
    \max\!\left(\frac{1}{\sqrt{\alpha}}, \frac{1}{\beta}\right)^{1/2},
$$
then $\mathbb{P}\!\left(U_{n, L}(W) < L + \sqrt{2 L / \alpha}\right) \le \beta$. -/
theorem pearsonChiSquared_uniform_typeII_le {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    (p : Convexity.StdSimplex ℝ≥0 ι) {W : Ω → ι → ℕ}
    (hW : HasLaw W (multinomialMeasure n p) P) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hsep : (32 * (Fintype.card ι : ℝ) ^ ((1 : ℝ) / 4) / √(n : ℝ)) *
      (max (1 / √α) (1 / β)) ^ ((1 : ℝ) / 2) ≤
        ∑ i : ι, |(p.weights i : ℝ) - 1 / (Fintype.card ι : ℝ)|) :
    P.real {ω | pearsonUniformStat n (W ω) <
      (Fintype.card ι : ℝ) + √(2 * Fintype.card ι / α)} ≤ β := by
  classical
  by_cases hβ1 : 1 ≤ β
  · exact (measureReal_mono (Set.subset_univ _)).trans (by simp [hβ1])
  have hβ_lt : β < 1 := lt_of_not_ge hβ1
  let L : ℝ := Fintype.card ι
  let δ : ι → ℝ := fun i ↦ (p.weights i : ℝ) - 1 / L
  let Δ₁ : ℝ := ∑ i : ι, |δ i|
  let Δ₂ : ℝ := ∑ i : ι, δ i ^ 2
  let M : ℝ := max (1 / √α) (1 / β)
  have hL_ge1 : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr Fintype.card_pos
  have hL_pos : 0 < L := lt_of_lt_of_le one_pos hL_ge1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM_gt1 : 1 < M := lt_of_lt_of_le ((one_lt_div hβ).mpr hβ_lt) (le_max_right _ _)
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt1
  have h1β_le_M : 1 / β ≤ M := le_max_right _ _
  have hMβ : 1 ≤ M * β := (div_le_iff₀ hβ).mp h1β_le_M
  have hΔ₁_nn : 0 ≤ Δ₁ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hΔ₁_le2 : Δ₁ ≤ 2 := by
    have htri : ∀ i : ι, |δ i| ≤ (p.weights i : ℝ) + 1 / L := fun i ↦ (abs_sub _ _).trans
      (by rw [abs_of_nonneg (p.weights i).coe_nonneg, abs_of_nonneg (by positivity)])
    have hsum1 : ∑ i : ι, (p.weights i : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
    have hsum2 : ∑ _i : ι, (1 / L : ℝ) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hL_pos.ne']
    exact (Finset.sum_le_sum fun i _ ↦ htri i).trans (by
      rw [Finset.sum_add_distrib, hsum1, hsum2]; norm_num)
  have hsep_sq : 1024 * √L / (n : ℝ) * M ≤ Δ₁ ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity) hsep 2
    have hL14 : (L ^ ((1 : ℝ) / 4)) ^ 2 = √L := by
      rw [← Real.rpow_natCast (L ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hL_pos.le]
      norm_num [Real.sqrt_eq_rpow]
    have hM12 : (M ^ ((1 : ℝ) / 2)) ^ 2 = M := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hM_pos.le]
    have heq : (32 * L ^ ((1 : ℝ) / 4) / √(n : ℝ) * M ^ ((1 : ℝ) / 2)) ^ 2 =
        1024 * √L / (n : ℝ) * M := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hn_pos.le, hL14, hM12]; ring
    exact heq ▸ hpow
  have hΔ₁_sq_le : Δ₁ ^ 2 ≤ L * Δ₂ := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun _ ↦ (1 : ℝ)) (fun i ↦ |δ i|)
  have hΔ₂_lb : 1024 * M / ((n : ℝ) * √L) ≤ Δ₂ := by
    have h1 : 1024 * √L / (n : ℝ) * M ≤ Δ₂ * L := (mul_comm Δ₂ L) ▸ hsep_sq.trans hΔ₁_sq_le
    have h2 : (1024 * √L / (n : ℝ) * M) / L = 1024 * M / ((n : ℝ) * √L) := by
      have hsq : √L * √L = L := Real.mul_self_sqrt hL_pos.le
      field_simp [hL_pos.ne', hn_pos.ne', (Real.sqrt_pos.mpr hL_pos).ne']; nlinarith only [hsq]
    exact h2 ▸ (div_le_iff₀ hL_pos).mpr h1
  have hn_over_sqrtL : 256 * M ≤ (n : ℝ) / √L := by
    have h4 : 1024 * √L * M / (n : ℝ) ≤ 4 := by
      have hsq4 : Δ₁ ^ 2 ≤ 4 := by nlinarith only [hΔ₁_nn, hΔ₁_le2]
      linarith only [hsep_sq.trans hsq4,
        show 1024 * √L * M / (n : ℝ) = 1024 * √L / (n : ℝ) * M by ring]
    have h5 : 1024 * M * √L ≤ 4 * (n : ℝ) := by linarith only [(div_le_iff₀ hn_pos).mp h4]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hL_pos)).mpr (by linarith only [h5])
  have hn_ge256 : (256 : ℝ) ≤ n := by
    have h1 := (le_div_iff₀ (Real.sqrt_pos.mpr hL_pos)).mp hn_over_sqrtL
    nlinarith only [h1, hM_gt1, Real.one_le_sqrt.mpr hL_ge1]
  have hn_ge2 : 2 ≤ n := by exact_mod_cast (by linarith only [hn_ge256] : (2 : ℝ) ≤ n)
  have hΔ₂_pos : 0 < Δ₂ := lt_of_lt_of_le (by positivity) hΔ₂_lb
  let ν := multinomialMeasure n p
  let _ := isProbabilityMeasure_multinomialMeasure n p
  let θ : ℝ := L + √(2 * L / α)
  let E_U : ℝ := L - 1 + ((n : ℝ) - 1) * L * Δ₂
  have hnLΔ₂_lb : 1024 * M * √L ≤ (n : ℝ) * L * Δ₂ := by
    have h1 : 1024 * M ≤ (n : ℝ) * √L * Δ₂ := by
      linarith only [(div_le_iff₀' (mul_pos hn_pos (Real.sqrt_pos.mpr hL_pos))).mp hΔ₂_lb]
    calc 1024 * M * √L ≤ ((n : ℝ) * √L * Δ₂) * √L :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = (n : ℝ) * (√L * √L) * Δ₂ := by ring
      _ = (n : ℝ) * L * Δ₂ := by rw [Real.mul_self_sqrt hL_pos.le]
  have hθ_gap : 1 + √(2 * L / α) < 3 * M * √L := by
    have h1 : 1 < M * √L := by nlinarith only [hM_gt1, Real.one_le_sqrt.mpr hL_ge1]
    have h2 : √(2 * L / α) = √2 * (√L * (1 / √α)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]; ring
    have hsqrt2 : √2 < 2 := by rw [Real.sqrt_lt' zero_lt_two]; norm_num
    have h2' : √(2 * L / α) < 2 * M * √L := by
      rw [h2]
      calc √2 * (√L * (1 / √α)) ≤ √2 * (√L * M) := by gcongr; exact le_max_left _ _
        _ < 2 * (√L * M) :=
            mul_lt_mul_of_pos_right hsqrt2 (mul_pos (Real.sqrt_pos.mpr hL_pos) hM_pos)
        _ = 2 * M * √L := by ring
    linarith only [h1, h2']
  let D : ℝ := (n : ℝ) * L * Δ₂
  have hd_lb : (1 / 2 : ℝ) * D ≤ E_U - θ := by
    have h_ratio : (255 / 256 : ℝ) * D ≤ ((n : ℝ) - 1) * L * Δ₂ := by
      have : (255 / 256 : ℝ) * n ≤ (n : ℝ) - 1 := by linarith only [hn_ge256]
      calc (255 / 256 : ℝ) * D = ((255 / 256 : ℝ) * n) * (L * Δ₂) := by dsimp [D]; ring
        _ ≤ ((n : ℝ) - 1) * (L * Δ₂) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = ((n : ℝ) - 1) * L * Δ₂ := by ring
    have h_θ : 1 + √(2 * L / α) ≤ (3 / 1024 : ℝ) * D := by linarith only [hθ_gap, hnLΔ₂_lb]
    have hDnn : 0 ≤ D := by dsimp [D]; positivity
    calc (1 / 2 : ℝ) * D ≤ (255 / 256 : ℝ) * D - (3 / 1024 : ℝ) * D := by linarith only [hDnn]
      _ ≤ ((n : ℝ) - 1) * L * Δ₂ - (1 + √(2 * L / α)) := by linarith only [h_ratio, h_θ]
      _ = E_U - θ := by dsimp [E_U, θ]; ring
  have hd_pos : 0 < E_U - θ := lt_of_lt_of_le (by positivity) hd_lb
  let aL : ι → ℝ≥0 := fun _ ↦ (Fintype.card ι : ℝ≥0)
  let C₁ : (ι → ℕ) → ℝ := fun w ↦ ∑ i : ι, (aL i : ℝ) *
    (((w i : ℝ) - n * p.weights i) ^ 2 - (w i : ℝ) + n * (p.weights i : ℝ) ^ 2)
  let C₂ : (ι → ℕ) → ℝ := fun w ↦ 2 * L * ∑ i : ι, δ i * ((w i : ℝ) - (n : ℝ) * p.weights i)
  have hU_diff_ae : ∀ᵐ w ∂ν,
      (pearsonUniformStat n w - E_U) ^ 2 ≤ 2 * (C₁ w / n) ^ 2 + 2 * C₂ w ^ 2 := by
    filter_upwards [ae_sum_multinomialMeasure n p] with w hw
    have hsum_w : ∑ i : ι, (w i : ℝ) = n := by exact_mod_cast hw
    have hdiff : pearsonUniformStat n w - E_U = C₁ w / n + C₂ w := by
      have hterm1 : ∀ i : ι, (aL i : ℝ) *
          (((w i : ℝ) - n * p.weights i) ^ 2 - (w i : ℝ) + n * (p.weights i : ℝ) ^ 2) =
          L * ((w i : ℝ) - n * p.weights i) ^ 2 - L * (w i : ℝ) + n * L * (p.weights i : ℝ) ^ 2 :=
        fun i ↦ by change L * _ = _; ring
      have hterm2 : ∀ i : ι, L * ((w i : ℝ) - n / L) ^ 2 =
          L * ((w i : ℝ) - n * p.weights i) ^ 2 +
            2 * n * L * δ i * ((w i : ℝ) - n * p.weights i) + n ^ 2 * L * δ i ^ 2 := fun i ↦ by
        have h1 : (w i : ℝ) - n / L = ((w i : ℝ) - n * p.weights i) + n * δ i := by
          dsimp [δ]; ring
        rw [h1]; ring
      have hU_mul : (n : ℝ) * pearsonUniformStat n w = ∑ i : ι, L * ((w i : ℝ) - n / L) ^ 2 := by
        rw [pearsonUniformStat_apply, ← mul_assoc, mul_div_cancel₀ _ hn_pos.ne', Finset.mul_sum]
      have hp_sq_sum : ∑ i : ι, n * L * (p.weights i : ℝ) ^ 2 = n + n * L * Δ₂ := by
        rw [← Finset.mul_sum, sum_weights_sub_inv_card_sq_eq p]
        change n * L * (1 / L + Δ₂) = n + n * L * Δ₂
        field_simp [hL_pos.ne']
      have hC₁_val : C₁ w = (∑ i : ι, L * ((w i : ℝ) - n * p.weights i) ^ 2) - n * L +
          (n + n * L * Δ₂) := by
        simp only [C₁, hterm1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hsum_w, hp_sq_sum]
        ring
      have hC₂_val : (n : ℝ) * C₂ w = ∑ i : ι, 2 * n * L * δ i * ((w i : ℝ) - n * p.weights i) := by
        simp only [C₂, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hn_eq : (n : ℝ) * (pearsonUniformStat n w - E_U) = C₁ w + n * C₂ w := by
        rw [mul_sub, hU_mul]
        simp_rw [hterm2, Finset.sum_add_distrib]
        rw [← Finset.mul_sum Finset.univ (fun i ↦ δ i ^ 2) ((n : ℝ) ^ 2 * L)]
        change _ + (n : ℝ) ^ 2 * L * Δ₂ - (n : ℝ) * (L - 1 + ((n : ℝ) - 1) * L * Δ₂) = _
        rw [hC₁_val, hC₂_val]; ring
      have hdiv : (n : ℝ) * (C₁ w / n + C₂ w) = C₁ w + n * C₂ w := by field_simp [hn_pos.ne']
      exact mul_left_cancel₀ hn_pos.ne' (hn_eq.trans hdiv.symm)
    rw [hdiff]; nlinarith only [sq_nonneg (C₁ w / n - C₂ w)]
  have hvar_C₁ : ∫ w, (C₁ w / n) ^ 2 ∂ν ≤ 2 * (L + L ^ 2 * Δ₂) := by
    simp_rw [div_pow]; rw [integral_div]
    have hsum_aL : ∑ i : ι, (aL i : ℝ) ^ 2 * (p.weights i : ℝ) ^ 2 = L + L ^ 2 * Δ₂ := by
      simp_rw [aL, NNReal.coe_natCast, ← Finset.mul_sum]
      change L ^ 2 * ∑ i : ι, (p.weights i : ℝ) ^ 2 = L + L ^ 2 * Δ₂
      rw [sum_weights_sub_inv_card_sq_eq p]
      change L ^ 2 * (1 / L + Δ₂) = L + L ^ 2 * Δ₂; field_simp [hL_pos.ne']
    have h1 : ∫ w, C₁ w ^ 2 ∂ν ≤ 2 * (n : ℝ) ^ 2 * (L + L ^ 2 * Δ₂) :=
      hsum_aL ▸ integral_weightedChiSquaredContrast_sq_le hn_ge2 p aL (HasLaw.id (μ := ν))
    calc (∫ w, C₁ w ^ 2 ∂ν) / (n : ℝ) ^ 2
        ≤ (2 * (n : ℝ) ^ 2 * (L + L ^ 2 * Δ₂)) / (n : ℝ) ^ 2 := by gcongr
      _ = 2 * (L + L ^ 2 * Δ₂) := by field_simp [hn_pos.ne']
  have hvar_U : ∫ w, (pearsonUniformStat n w - E_U) ^ 2 ∂ν ≤
      4 * L + 4 * L ^ 2 * Δ₂ + 8 * (n : ℝ) * L * Δ₂ + 8 * (n : ℝ) * L ^ 2 * Δ₂ * √Δ₂ := by
    have hmono := integral_mono_ae (integrable_multinomialMeasure _ n p)
      (integrable_multinomialMeasure _ n p) hU_diff_ae
    rw [integral_add (integrable_multinomialMeasure _ n p) (integrable_multinomialMeasure _ n p),
      integral_const_mul, integral_const_mul] at hmono
    calc ∫ w, (pearsonUniformStat n w - E_U) ^ 2 ∂ν
        ≤ 2 * (∫ w, (C₁ w / n) ^ 2 ∂ν) + 2 * (∫ w, C₂ w ^ 2 ∂ν) := hmono
      _ ≤ 2 * (2 * (L + L ^ 2 * Δ₂)) +
            2 * (4 * (n : ℝ) * L * Δ₂ + 4 * (n : ℝ) * L ^ 2 * Δ₂ * √Δ₂) :=
            add_le_add (mul_le_mul_of_nonneg_left hvar_C₁ zero_le_two)
              (mul_le_mul_of_nonneg_left (variance_linear_contrast_le n p) zero_le_two)
      _ = 4 * L + 4 * L ^ 2 * Δ₂ + 8 * (n : ℝ) * L * Δ₂ +
            8 * (n : ℝ) * L ^ 2 * Δ₂ * √Δ₂ := by ring
  have hn_sq_Δ₂ : 256 * 1024 * M ^ 2 ≤ (n : ℝ) ^ 2 * Δ₂ := by
    have h1 : 1024 * M ≤ (n : ℝ) * √L * Δ₂ := by
      linarith only [(div_le_iff₀' (mul_pos hn_pos (Real.sqrt_pos.mpr hL_pos))).mp hΔ₂_lb]
    have h2 : (n : ℝ) ^ 2 * Δ₂ = ((n : ℝ) / √L) * ((n : ℝ) * √L * Δ₂) := by
      field_simp [(Real.sqrt_pos.mpr hL_pos).ne']
    rw [h2]
    exact (by ring : 256 * 1024 * M ^ 2 = (256 * M) * (1024 * M)) ▸
      mul_le_mul hn_over_sqrtL h1 (by positivity) (by positivity)
  have hM_le_M2 : M ≤ M ^ 2 := by nlinarith only [hM_gt1]
  have hT1 : 4 * L ≤ (1 / 16 : ℝ) * D ^ 2 * β := by
    have hD2 : 1024 ^ 2 * M * L ≤ D ^ 2 := calc
      1024 ^ 2 * M * L ≤ 1024 ^ 2 * M ^ 2 * L := by gcongr
      _ = (1024 * M * √L) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hL_pos.le]
      _ ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) hnLΔ₂_lb 2
    have h1 : 64 * L ≤ 1024 ^ 2 * (M * β) * L := calc
      64 * L ≤ 1024 ^ 2 * 1 * L := mul_le_mul_of_nonneg_right (by norm_num) hL_pos.le
      _ ≤ 1024 ^ 2 * (M * β) * L := by gcongr
    have h2 : 1024 ^ 2 * (M * β) * L ≤ D ^ 2 * β := by
      rw [show 1024 ^ 2 * (M * β) * L = (1024 ^ 2 * M * L) * β by ring]; gcongr
    linarith only [h1, h2]
  have hT2 : 4 * L ^ 2 * Δ₂ ≤ (1 / 16 : ℝ) * D ^ 2 * β := by
    have hle : 256 * 1024 * M ≤ (n : ℝ) ^ 2 * Δ₂ := le_trans (by linarith only [hM_le_M2]) hn_sq_Δ₂
    have hD2 : 4 * L ^ 2 * Δ₂ * (256 * 1024 * M) ≤ 4 * D ^ 2 := calc
      4 * L ^ 2 * Δ₂ * (256 * 1024 * M) ≤ 4 * L ^ 2 * Δ₂ * ((n : ℝ) ^ 2 * Δ₂) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 4 * D ^ 2 := by dsimp [D]; ring
    have h1 : 64 * (4 * L ^ 2 * Δ₂) ≤ 4 * L ^ 2 * Δ₂ * (256 * 1024 * M) * β := calc
      64 * (4 * L ^ 2 * Δ₂) ≤ 256 * 1024 * (M * β) * (4 * L ^ 2 * Δ₂) :=
        mul_le_mul_of_nonneg_right (by linarith only [hMβ]) (by positivity)
      _ = 4 * L ^ 2 * Δ₂ * (256 * 1024 * M) * β := by ring
    linarith only [h1, mul_le_mul_of_nonneg_right hD2 hβ.le]
  have hT3 : 8 * (n : ℝ) * L * Δ₂ ≤ (1 / 16 : ℝ) * D ^ 2 * β := by
    have hD_lb : 1024 * M ≤ D :=
      (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hL_ge1)).trans hnLΔ₂_lb
    have hDnn : 0 ≤ D := by dsimp [D]; positivity
    have h1 : 128 * (8 * D) ≤ 8 * D * (1024 * M) * β := calc
      128 * (8 * D) ≤ 1024 * (M * β) * (8 * D) :=
        mul_le_mul_of_nonneg_right (by linarith only [hMβ]) (by positivity)
      _ = 8 * D * (1024 * M) * β := by ring
    have h2 : 8 * D * (1024 * M) * β ≤ 8 * D ^ 2 * β := by
      rw [show 8 * D ^ 2 * β = 8 * D * D * β by ring]; gcongr
    rw [show 8 * (n : ℝ) * L * Δ₂ = 8 * D by dsimp [D]; ring]; linarith only [h1, h2]
  have hT4 : 8 * (n : ℝ) * L ^ 2 * Δ₂ * √Δ₂ ≤ (1 / 16 : ℝ) * D ^ 2 * β := by
    have hn_sqrtΔ₂ : 512 * M ≤ (n : ℝ) * √Δ₂ := by
      have hsq : (512 * M) ^ 2 ≤ (n : ℝ) ^ 2 * Δ₂ := by
        have hMsq : 0 ≤ M ^ 2 := sq_nonneg M; linarith only [hn_sq_Δ₂, hMsq]
      refine (Real.le_sqrt_of_sq_le hsq).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le]
    have hprod : 8 * (n : ℝ) * L ^ 2 * Δ₂ * √Δ₂ * (512 * M) ≤ 8 * D ^ 2 := calc
      8 * (n : ℝ) * L ^ 2 * Δ₂ * √Δ₂ * (512 * M)
          ≤ 8 * (n : ℝ) * L ^ 2 * Δ₂ * √Δ₂ * ((n : ℝ) * √Δ₂) :=
            mul_le_mul_of_nonneg_left hn_sqrtΔ₂ (by positivity)
      _ = 8 * (n : ℝ) ^ 2 * L ^ 2 * Δ₂ * (√Δ₂ * √Δ₂) := by ring
      _ = 8 * D ^ 2 := by rw [Real.mul_self_sqrt hΔ₂_pos.le]; dsimp [D]; ring
    have h1 : 128 * (8 * (n : ℝ) * L ^ 2 * Δ₂ * √Δ₂) ≤
        8 * (n : ℝ) * L ^ 2 * Δ₂ * √Δ₂ * (512 * M) * β := calc
      128 * (8 * (n : ℝ) * L ^ 2 * Δ₂ * √Δ₂) ≤
          512 * (M * β) * (8 * (n : ℝ) * L ^ 2 * Δ₂ * √Δ₂) :=
        mul_le_mul_of_nonneg_right (by linarith only [hMβ]) (by positivity)
      _ = 8 * (n : ℝ) * L ^ 2 * Δ₂ * √Δ₂ * (512 * M) * β := by ring
    linarith only [h1, mul_le_mul_of_nonneg_right hprod hβ.le]
  have hvar_final : ∫ w, (pearsonUniformStat n w - E_U) ^ 2 ∂ν ≤ (E_U - θ) ^ 2 * β := by
    have hD_d : (1 / 4 : ℝ) * D ^ 2 ≤ (E_U - θ) ^ 2 := by
      have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (1 / 2 : ℝ) * D) hd_lb 2
      linarith only [hpow]
    exact (hvar_U.trans (by linarith only [hT1, hT2, hT3, hT4])).trans
      (mul_le_mul_of_nonneg_right hD_d hβ.le)
  have hmap_real : P.real {ω | pearsonUniformStat n (W ω) < θ} =
      ν.real {w | pearsonUniformStat n w < θ} := by
    have hset : MeasurableSet {w : ι → ℕ | pearsonUniformStat n w < θ} :=
      measurableSet_lt (measurable_pearsonUniformStat n) measurable_const
    change (P (W ⁻¹' {w | pearsonUniformStat n w < θ})).toReal =
      ν.real {w | pearsonUniformStat n w < θ}
    rw [← Measure.map_apply_of_aemeasurable hW.aemeasurable hset, hW.map_eq, ← measureReal_def]
  rw [hmap_real]
  have hsub : {w : ι → ℕ | pearsonUniformStat n w < θ} ⊆
      {w : ι → ℕ | (E_U - θ) ^ 2 ≤ (pearsonUniformStat n w - E_U) ^ 2} := by
    intro w hw; simp only [Set.mem_ofPred_eq] at hw ⊢
    calc (E_U - θ) ^ 2 ≤ (-(pearsonUniformStat n w - E_U)) ^ 2 :=
          pow_le_pow_left₀ hd_pos.le (by linarith only [hw]) 2
      _ = (pearsonUniformStat n w - E_U) ^ 2 := neg_sq _
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := ν)
    (ae_of_all _ fun w ↦ sq_nonneg (pearsonUniformStat n w - E_U))
    (integrable_multinomialMeasure _ n p) ((E_U - θ) ^ 2)
  have hbound : (E_U - θ) ^ 2 * ν.real {w | pearsonUniformStat n w < θ} ≤
      (E_U - θ) ^ 2 * β := calc
    (E_U - θ) ^ 2 * ν.real {w | pearsonUniformStat n w < θ}
        ≤ (E_U - θ) ^ 2 * ν.real {w | (E_U - θ) ^ 2 ≤ (pearsonUniformStat n w - E_U) ^ 2} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg _)
    _ ≤ ∫ w, (pearsonUniformStat n w - E_U) ^ 2 ∂ν := hmarkov
    _ ≤ (E_U - θ) ^ 2 * β := hvar_final
  exact le_of_mul_le_mul_left hbound (sq_pos_of_pos hd_pos)

/-! ### Non-Vacuity Witness -/

/-- Concrete non-vacuity witness on `Fin 2` verifying exact expectation, null variance,
finite-sample size control, and the $\ell_1$ separation power guarantee on
`Convexity.StdSimplex.single 0`. -/
theorem exists_nontrivial_pearsonUniform_witness :
    Nontrivial (Fin 2) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (α : ℝ), 0 < α →
        (multinomialMeasure n (uniformStdSimplex (Fin 2))).real
          {w | (2 : ℝ) + √(2 * 2 / α) ≤ pearsonUniformStat n w} ≤ α) ∧
      ((multinomialMeasure 16384 (Convexity.StdSimplex.single (0 : Fin 2))).real
        {w | pearsonUniformStat 16384 w < (2 : ℝ) + √(2 * 2 / (1 / 4 : ℝ))} ≤ (1 / 4 : ℝ)) := by
  let _ : ∀ n, IsProbabilityMeasure (multinomialMeasure n (uniformStdSimplex (Fin 2))) :=
    fun n ↦ isProbabilityMeasure_multinomialMeasure n _
  refine ⟨inferInstance, fun n hn α hα ↦ ?_, ?_⟩
  · simpa only [Fintype.card_fin, Nat.cast_ofNat, id_eq] using
      pearsonChiSquared_uniform_size_le hn (HasLaw.id (μ := multinomialMeasure n
        (uniformStdSimplex (Fin 2)))) hα
  · let p₀ : Convexity.StdSimplex ℝ≥0 (Fin 2) := Convexity.StdSimplex.single (0 : Fin 2)
    let _ := isProbabilityMeasure_multinomialMeasure 16384 p₀
    have hsep : (32 * (Fintype.card (Fin 2) : ℝ) ^ ((1 : ℝ) / 4) / √(16384 : ℝ)) *
        (max (1 / √(1 / 4 : ℝ)) (1 / (1 / 4 : ℝ))) ^ ((1 : ℝ) / 2) ≤
        ∑ i : Fin 2, |(p₀.weights i : ℝ) - 1 / (Fintype.card (Fin 2) : ℝ)| := by
      have hsum : ∑ i : Fin 2, |(p₀.weights i : ℝ) - 1 / (Fintype.card (Fin 2) : ℝ)| = 1 := by
        simp [p₀, Fin.sum_univ_two]; norm_num
      have h2_14 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) / 4 ≤ 1)
      have hsqrt16384 : √(16384 : ℝ) = 128 := by
        rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
      have hsqrt14 : √(1 / 4 : ℝ) = 1 / 2 := by
        rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
      have hmax : max (1 / √(1 / 4 : ℝ)) (1 / (1 / 4 : ℝ)) = 4 := by rw [hsqrt14]; norm_num
      have hr4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
        norm_num
      rw [hsum, Fintype.card_fin, Nat.cast_ofNat, hsqrt16384, hmax, hr4]
      nlinarith only [h2_14]
    simpa only [Fintype.card_fin, Nat.cast_ofNat, id_eq] using
      pearsonChiSquared_uniform_typeII_le (by norm_num : 1 ≤ 16384) p₀
        (HasLaw.id (μ := multinomialMeasure 16384 p₀)) (by norm_num) (by norm_num) hsep

end ProbabilityTheory

end
