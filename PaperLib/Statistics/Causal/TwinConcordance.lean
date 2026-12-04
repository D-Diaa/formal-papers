module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Twin Concordance Measures and Propensity Variance Bounds

This module defines classical twin-study concordance and prevalence statistics—including
unaffected twin pair counts, probandwise concordance, pairwise concordance, homogeneous twin
pair proportion, and twin trait prevalence—and proves the Allen–Harvald–Shields (1967)
conversion identities relating probandwise and pairwise concordance rates.

It further establishes finite-population and probability-space homozygosity–variance
identities and sharp upper bounds on the variance of pair-level exposure propensities in
terms of mean homozygosity and observed twin concordance counts.

All proofs use standard Lean axioms.
-/

public section

namespace ProbabilityTheory

open MeasureTheory

/-! ### Twin-Study Concordance Measures -/

/-- Number of concordant unaffected twin pairs `U = n - C - D` among `n` total twin pairs,
where `C` is the count of concordant affected pairs and `D` is the count of discordant pairs. -/
@[expose] def unaffectedTwinPairs (n C D : ℝ) : ℝ := n - C - D

/-- Unapplied definitional equation for `unaffectedTwinPairs`. -/
theorem unaffectedTwinPairs_def (n C D : ℝ) :
    unaffectedTwinPairs n C D = n - C - D := rfl

/-- Evaluation lemma for `unaffectedTwinPairs`. -/
@[simp, grind =]
theorem unaffectedTwinPairs_apply (n C D : ℝ) :
    unaffectedTwinPairs n C D = n - C - D := rfl

/-- Probandwise concordance rate `2 * C / (2 * C + D)` for `C` concordant affected twin pairs
and `D` discordant twin pairs. -/
@[expose] noncomputable def probandwiseConcordance (C D : ℝ) : ℝ := 2 * C / (2 * C + D)

/-- Unapplied definitional equation for `probandwiseConcordance`. -/
theorem probandwiseConcordance_def (C D : ℝ) :
    probandwiseConcordance C D = 2 * C / (2 * C + D) := rfl

/-- Evaluation lemma for `probandwiseConcordance`. -/
@[simp, grind =]
theorem probandwiseConcordance_apply (C D : ℝ) :
    probandwiseConcordance C D = 2 * C / (2 * C + D) := rfl

/-- Pairwise concordance rate `C / (C + D)` for `C` concordant affected twin pairs and `D`
discordant twin pairs. -/
@[expose] noncomputable def pairwiseConcordance (C D : ℝ) : ℝ := C / (C + D)

/-- Unapplied definitional equation for `pairwiseConcordance`. -/
theorem pairwiseConcordance_def (C D : ℝ) :
    pairwiseConcordance C D = C / (C + D) := rfl

/-- Evaluation lemma for `pairwiseConcordance`. -/
@[simp, grind =]
theorem pairwiseConcordance_apply (C D : ℝ) :
    pairwiseConcordance C D = C / (C + D) := rfl

/-- Proportion `(unaffectedTwinPairs n C D + C) / n` of homogeneous (concordant) twin pairs
among `n` total twin pairs. -/
@[expose] noncomputable def homogeneousTwinProportion (n C D : ℝ) : ℝ :=
  (unaffectedTwinPairs n C D + C) / n

/-- Unapplied definitional equation for `homogeneousTwinProportion`. -/
theorem homogeneousTwinProportion_def (n C D : ℝ) :
    homogeneousTwinProportion n C D = (unaffectedTwinPairs n C D + C) / n := rfl

/-- Evaluation lemma for `homogeneousTwinProportion`. -/
@[simp, grind =]
theorem homogeneousTwinProportion_apply (n C D : ℝ) :
    homogeneousTwinProportion n C D = (unaffectedTwinPairs n C D + C) / n := rfl

/-- Individual trait prevalence `(2 * C + D) / (2 * n)` across all `2 * n` twins in `n` pairs. -/
@[expose] noncomputable def twinTraitPrevalence (n C D : ℝ) : ℝ := (2 * C + D) / (2 * n)

/-- Unapplied definitional equation for `twinTraitPrevalence`. -/
theorem twinTraitPrevalence_def (n C D : ℝ) :
    twinTraitPrevalence n C D = (2 * C + D) / (2 * n) := rfl

/-- Evaluation lemma for `twinTraitPrevalence`. -/
@[simp, grind =]
theorem twinTraitPrevalence_apply (n C D : ℝ) :
    twinTraitPrevalence n C D = (2 * C + D) / (2 * n) := rfl

/-! ### Allen–Harvald–Shields Conversion Identities -/

/-- Odds-like ratio `(1 - R_w) / (1 + R_w)` of pairwise concordance `R_w = C / (C + D)` equals
`D / (2 * C + D)`. -/
theorem one_sub_pairwiseConcordance_div_one_add {C D : ℝ}
    (hCD : C + D ≠ 0) :
    (1 - pairwiseConcordance C D) / (1 + pairwiseConcordance C D) = D / (2 * C + D) := by
  rw [pairwiseConcordance_def]
  field_simp
  ring

/-- The Allen–Harvald–Shields identity `(1 - R_w) / (1 + R_w) = 1 - R_p` connecting pairwise
concordance `R_w` and probandwise concordance `R_p`. -/
theorem one_sub_pairwiseConcordance_div_eq_one_sub_probandwiseConcordance {C D : ℝ}
    (hCD : C + D ≠ 0) (h2CD : 2 * C + D ≠ 0) :
    (1 - pairwiseConcordance C D) / (1 + pairwiseConcordance C D) =
      1 - probandwiseConcordance C D := by
  rw [one_sub_pairwiseConcordance_div_one_add hCD, probandwiseConcordance_def]
  field_simp
  ring

/-- Expression of probandwise concordance in terms of pairwise concordance:
`R_p = 2 * R_w / (1 + R_w)`. -/
theorem probandwiseConcordance_eq_of_pairwiseConcordance {C D : ℝ}
    (hCD : C + D ≠ 0) (h2CD : 2 * C + D ≠ 0) :
    probandwiseConcordance C D =
      2 * pairwiseConcordance C D / (1 + pairwiseConcordance C D) := by
  rw [probandwiseConcordance_def, pairwiseConcordance_def]
  have h1 : 1 + C / (C + D) = (2 * C + D) / (C + D) := by
    field_simp
    ring
  rw [h1]
  field_simp

/-- Expression of pairwise concordance in terms of probandwise concordance:
`R_w = R_p / (2 - R_p)`. -/
theorem pairwiseConcordance_eq_of_probandwiseConcordance {C D : ℝ}
    (hCD : C + D ≠ 0) (h2CD : 2 * C + D ≠ 0) :
    pairwiseConcordance C D =
      probandwiseConcordance C D / (2 - probandwiseConcordance C D) := by
  rw [pairwiseConcordance_def, probandwiseConcordance_def]
  have h1 : 2 - 2 * C / (2 * C + D) = 2 * (C + D) / (2 * C + D) := by
    field_simp
    ring
  rw [h1, div_div_div_cancel_right₀ h2CD]
  have hden : 2 * (C + D) ≠ 0 := mul_ne_zero two_ne_zero hCD
  field_simp

/-- The homogeneous twin proportion equals `1 - D / n` when `n ≠ 0`. -/
theorem homogeneousTwinProportion_eq_one_sub_div {n C D : ℝ} (hn : n ≠ 0) :
    homogeneousTwinProportion n C D = 1 - D / n := by
  rw [homogeneousTwinProportion_def, unaffectedTwinPairs_def]
  field_simp
  ring

/-- The homogeneous twin proportion expressed in terms of trait prevalence and probandwise
concordance: `H = 1 - 2 * π * (1 - R_p)`. -/
theorem homogeneousTwinProportion_eq_one_sub_two_mul_twinTraitPrevalence {n C D : ℝ}
    (hn : n ≠ 0) (h2CD : 2 * C + D ≠ 0) :
    homogeneousTwinProportion n C D =
      1 - 2 * twinTraitPrevalence n C D * (1 - probandwiseConcordance C D) := by
  rw [homogeneousTwinProportion_eq_one_sub_div hn, twinTraitPrevalence_def,
    probandwiseConcordance_def]
  field_simp
  ring

/-! ### Finite-Population Homozygosity and Propensity Variance -/

/-- Arithmetic mean `(∑ i, ψ i) / Fintype.card ι` of a real-valued function on a finite type. -/
@[expose] noncomputable def finitePopMean {ι : Type*} [Fintype ι] (ψ : ι → ℝ) : ℝ :=
  (∑ i : ι, ψ i) / (Fintype.card ι : ℝ)

/-- Unapplied definitional equation for `finitePopMean`. -/
theorem finitePopMean_def {ι : Type*} [Fintype ι] (ψ : ι → ℝ) :
    finitePopMean ψ = (∑ i : ι, ψ i) / (Fintype.card ι : ℝ) := rfl

/-- Evaluation lemma for `finitePopMean`. -/
@[simp, grind =]
theorem finitePopMean_apply {ι : Type*} [Fintype ι] (ψ : ι → ℝ) :
    finitePopMean ψ = (∑ i : ι, ψ i) / (Fintype.card ι : ℝ) := rfl

/-- Finite-population variance `(∑ i, (ψ i - finitePopMean ψ) ^ 2) / Fintype.card ι`. -/
@[expose] noncomputable def finitePopVariance {ι : Type*} [Fintype ι] (ψ : ι → ℝ) : ℝ :=
  (∑ i : ι, (ψ i - finitePopMean ψ) ^ 2) / (Fintype.card ι : ℝ)

/-- Unapplied definitional equation for `finitePopVariance`. -/
theorem finitePopVariance_def {ι : Type*} [Fintype ι] (ψ : ι → ℝ) :
    finitePopVariance ψ = (∑ i : ι, (ψ i - finitePopMean ψ) ^ 2) / (Fintype.card ι : ℝ) := rfl

/-- Evaluation lemma for `finitePopVariance`. -/
@[simp, grind =]
theorem finitePopVariance_apply {ι : Type*} [Fintype ι] (ψ : ι → ℝ) :
    finitePopVariance ψ = (∑ i : ι, (ψ i - finitePopMean ψ) ^ 2) / (Fintype.card ι : ℝ) := rfl

/-- Mean homozygosity `(∑ i, (ψ i ^ 2 + (1 - ψ i) ^ 2)) / Fintype.card ι` across twin pairs
with exposure propensities `ψ i`. -/
@[expose] noncomputable def finiteMeanHomozygosity {ι : Type*} [Fintype ι] (ψ : ι → ℝ) : ℝ :=
  (∑ i : ι, (ψ i ^ 2 + (1 - ψ i) ^ 2)) / (Fintype.card ι : ℝ)

/-- Unapplied definitional equation for `finiteMeanHomozygosity`. -/
theorem finiteMeanHomozygosity_def {ι : Type*} [Fintype ι] (ψ : ι → ℝ) :
    finiteMeanHomozygosity ψ =
      (∑ i : ι, (ψ i ^ 2 + (1 - ψ i) ^ 2)) / (Fintype.card ι : ℝ) := rfl

/-- Evaluation lemma for `finiteMeanHomozygosity`. -/
@[simp, grind =]
theorem finiteMeanHomozygosity_apply {ι : Type*} [Fintype ι] (ψ : ι → ℝ) :
    finiteMeanHomozygosity ψ =
      (∑ i : ι, (ψ i ^ 2 + (1 - ψ i) ^ 2)) / (Fintype.card ι : ℝ) := rfl

private theorem finitePopVariance_nonneg {ι : Type*} [Fintype ι] (ψ : ι → ℝ) :
    0 ≤ finitePopVariance ψ := by
  rw [finitePopVariance_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- König–Huygens variance identity `Var(ψ) = E[ψ^2] - (E[ψ])^2` on a finite population. -/
theorem finitePopVariance_eq_mean_sq_sub_sq {ι : Type*} [Fintype ι] (ψ : ι → ℝ) :
    finitePopVariance ψ = finitePopMean (fun i ↦ ψ i ^ 2) - finitePopMean ψ ^ 2 := by
  by_cases hcard : Fintype.card ι = 0
  · rw [finitePopVariance_def, finitePopMean_def, finitePopMean_def, hcard]
    simp
  · have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
    set m := finitePopMean ψ
    have hsum_ψ : ∑ i : ι, ψ i = (Fintype.card ι : ℝ) * m := by
      rw [show m = (∑ i : ι, ψ i) / (Fintype.card ι : ℝ) from rfl, mul_div_cancel₀ _ hN]
    have hsum_sq :
        ∑ i : ι, (ψ i - m) ^ 2 = (∑ i : ι, ψ i ^ 2) - (Fintype.card ι : ℝ) * m ^ 2 := by
      have hexp : ∀ i : ι, (ψ i - m) ^ 2 = ψ i ^ 2 - 2 * m * ψ i + m ^ 2 := fun i ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_ψ]
      ring
    rw [finitePopVariance_def]
    change (∑ i : ι, (ψ i - m) ^ 2) / (Fintype.card ι : ℝ) =
      finitePopMean (fun i ↦ ψ i ^ 2) - m ^ 2
    rw [hsum_sq, finitePopMean_def]
    field_simp

/-- Decomposition of finite-population mean homozygosity in terms of variance and mean:
`finiteMeanHomozygosity ψ =
  2 * finitePopVariance ψ - 2 * finitePopMean ψ * (1 - finitePopMean ψ) + 1`. -/
theorem finiteMeanHomozygosity_eq_two_mul_variance_sub {ι : Type*} [Fintype ι] [Nonempty ι]
    (ψ : ι → ℝ) :
    finiteMeanHomozygosity ψ =
      2 * finitePopVariance ψ - 2 * finitePopMean ψ * (1 - finitePopMean ψ) + 1 := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexp :
      ∑ i : ι, (ψ i ^ 2 + (1 - ψ i) ^ 2) =
        2 * (∑ i : ι, ψ i ^ 2) - 2 * (∑ i : ι, ψ i) + (Fintype.card ι : ℝ) := by
    have hpt : ∀ i : ι, ψ i ^ 2 + (1 - ψ i) ^ 2 = 2 * ψ i ^ 2 - 2 * ψ i + 1 := fun i ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hhom :
      finiteMeanHomozygosity ψ =
        2 * finitePopMean (fun i ↦ ψ i ^ 2) - 2 * finitePopMean ψ + 1 := by
    rw [finiteMeanHomozygosity_def, finitePopMean_def, finitePopMean_def, hexp]
    field_simp
  rw [hhom, finitePopVariance_eq_mean_sq_sub_sq]
  ring

/-- Sharp upper bound on finite-population variance from an upper bound on mean homozygosity:
if `finiteMeanHomozygosity ψ ≤ H`, then `finitePopVariance ψ ≤ (2 * H - 1) / 4`. -/
theorem finitePopVariance_le_of_homozygosity_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {ψ : ι → ℝ} {H : ℝ} (hH : finiteMeanHomozygosity ψ ≤ H) :
    finitePopVariance ψ ≤ (2 * H - 1) / 4 := by
  rw [finiteMeanHomozygosity_eq_two_mul_variance_sub] at hH
  nlinarith [sq_nonneg (finitePopMean ψ - 1 / 2)]

/-- Upper bound on finite-population propensity variance when mean homozygosity is bounded by
the observed homogeneous twin pair proportion. -/
theorem finitePopVariance_le_of_twinCounts {ι : Type*} [Fintype ι] [Nonempty ι]
    {ψ : ι → ℝ} {n C D : ℝ}
    (hH : finiteMeanHomozygosity ψ ≤ homogeneousTwinProportion n C D) :
    finitePopVariance ψ ≤ (2 * homogeneousTwinProportion n C D - 1) / 4 :=
  finitePopVariance_le_of_homozygosity_le hH

/-- Upper bound on finite-population mean propensity by probandwise concordance when observed
trait prevalence does not exceed `finitePopMean ψ` and mean squared propensity does not exceed
the concordant affected pair rate `C / n`. -/
theorem finitePopMean_le_probandwiseConcordance {ι : Type*} [Fintype ι]
    {ψ : ι → ℝ} {n C D : ℝ} (hn : 0 < n) (h2CD : 0 < 2 * C + D)
    (hprev : twinTraitPrevalence n C D ≤ finitePopMean ψ)
    (hC : finitePopMean (fun i ↦ ψ i ^ 2) ≤ C / n) :
    finitePopMean ψ ≤ probandwiseConcordance C D := by
  have hvar : 0 ≤ finitePopVariance ψ := finitePopVariance_nonneg ψ
  rw [finitePopVariance_eq_mean_sq_sub_sq] at hvar
  have hmean_sq : finitePopMean ψ ^ 2 ≤ C / n := by linarith
  have h2n : 0 < 2 * n := by linarith
  have hprev' : 2 * C + D ≤ 2 * n * finitePopMean ψ := by
    rw [twinTraitPrevalence_def] at hprev
    have hmul := (div_le_iff₀ h2n).mp hprev
    linarith
  have hmean_pos : 0 < finitePopMean ψ := by
    have hpos : 0 < (2 * C + D) / (2 * n) := div_pos h2CD h2n
    rw [twinTraitPrevalence_def] at hprev
    linarith
  have hstep1 : finitePopMean ψ * (2 * C + D) ≤ 2 * n * finitePopMean ψ ^ 2 := by
    nlinarith
  have hstep2 : 2 * n * finitePopMean ψ ^ 2 ≤ 2 * C := by
    have hmul := (le_div_iff₀ hn).mp hC
    nlinarith
  rw [probandwiseConcordance_def]
  exact (le_div_iff₀ h2CD).mpr (hstep1.trans hstep2)

/-! ### Probability-Space Homozygosity and Variance Bounds -/

/-- Decomposition of expected homozygosity on a probability space in terms of variance and
expectation. -/
theorem integral_homozygosity_eq_two_mul_variance_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ψ : Ω → ℝ}
    (hψ : Integrable ψ μ) (hψ2 : Integrable (fun ω ↦ ψ ω ^ 2) μ) :
    ∫ ω, (ψ ω ^ 2 + (1 - ψ ω) ^ 2) ∂μ =
      2 * (∫ ω, (ψ ω - ∫ ω', ψ ω' ∂μ) ^ 2 ∂μ) -
        2 * (∫ ω, ψ ω ∂μ) * (1 - ∫ ω, ψ ω ∂μ) + 1 := by
  set m := ∫ ω', ψ ω' ∂μ
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) μ := integrable_const 1
  have hm2 : Integrable (fun _ : Ω ↦ m ^ 2) μ := integrable_const (m ^ 2)
  have h2ψ2 : Integrable (fun ω ↦ 2 * ψ ω ^ 2) μ := hψ2.const_mul 2
  have h2ψ : Integrable (fun ω ↦ 2 * ψ ω) μ := hψ.const_mul 2
  have h2mψ : Integrable (fun ω ↦ 2 * m * ψ ω) μ := hψ.const_mul (2 * m)
  have hpt1 :
      (fun ω ↦ ψ ω ^ 2 + (1 - ψ ω) ^ 2) = fun ω ↦ 2 * ψ ω ^ 2 - 2 * ψ ω + 1 := by
    ext ω
    ring
  have hpt2 :
      (fun ω ↦ (ψ ω - m) ^ 2) = fun ω ↦ ψ ω ^ 2 - 2 * m * ψ ω + m ^ 2 := by
    ext ω
    ring
  have h2ψ_sub : Integrable (fun ω ↦ 2 * ψ ω ^ 2 - 2 * ψ ω) μ := h2ψ2.sub h2ψ
  have hψ2_sub : Integrable (fun ω ↦ ψ ω ^ 2 - 2 * m * ψ ω) μ := hψ2.sub h2mψ
  have hint1 : ∫ ω, (ψ ω ^ 2 + (1 - ψ ω) ^ 2) ∂μ = 2 * (∫ ω, ψ ω ^ 2 ∂μ) - 2 * m + 1 := by
    rw [hpt1, integral_add h2ψ_sub h1, integral_sub h2ψ2 h2ψ, integral_const_mul,
      integral_const_mul, integral_const]
    simp [m]
  have hint2 : ∫ ω, (ψ ω - m) ^ 2 ∂μ = (∫ ω, ψ ω ^ 2 ∂μ) - m ^ 2 := by
    rw [hpt2, integral_add hψ2_sub hm2, integral_sub hψ2 h2mψ, integral_const_mul,
      integral_const]
    simp only [probReal_univ, one_smul]
    change (∫ ω, ψ ω ^ 2 ∂μ) - 2 * m * m + m ^ 2 = (∫ ω, ψ ω ^ 2 ∂μ) - m ^ 2
    ring
  rw [hint1, hint2]
  ring

/-- Sharp upper bound on probability-space variance from an upper bound on expected
homozygosity: if `∫ ω, (ψ ω ^ 2 + (1 - ψ ω) ^ 2) ∂μ ≤ H`, then
`∫ ω, (ψ ω - ∫ ω', ψ ω' ∂μ) ^ 2 ∂μ ≤ (2 * H - 1) / 4`. -/
theorem integral_sq_sub_le_of_homozygosity_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ψ : Ω → ℝ} {H : ℝ}
    (hψ : Integrable ψ μ) (hψ2 : Integrable (fun ω ↦ ψ ω ^ 2) μ)
    (hH : ∫ ω, (ψ ω ^ 2 + (1 - ψ ω) ^ 2) ∂μ ≤ H) :
    ∫ ω, (ψ ω - ∫ ω', ψ ω' ∂μ) ^ 2 ∂μ ≤ (2 * H - 1) / 4 := by
  rw [integral_homozygosity_eq_two_mul_variance_sub hψ hψ2] at hH
  nlinarith [sq_nonneg ((∫ ω', ψ ω' ∂μ) - 1 / 2)]

/-! ### Non-Triviality Witness -/

/-- Concrete non-trivial witness on `8` twin pairs (`n = 8, C = 3, D = 2`) with exposure
propensities `3/4` on four pairs and `1/4` on four pairs, realizing strictly positive variance
`1/16` and satisfying all concordance and homozygosity bounds jointly. -/
theorem exists_twinConcordance_nontrivial :
    ∃ (n C D : ℝ) (ψ : Fin 8 → ℝ),
      0 < n ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ unaffectedTwinPairs n C D ∧
      C + D ≠ 0 ∧ 2 * C + D ≠ 0 ∧
      finitePopVariance ψ = 1 / 16 ∧ 0 < finitePopVariance ψ ∧
      finiteMeanHomozygosity ψ ≤ homogeneousTwinProportion n C D ∧
      twinTraitPrevalence n C D ≤ finitePopMean ψ ∧
      finitePopMean (fun i ↦ ψ i ^ 2) ≤ C / n := by
  let ψ : Fin 8 → ℝ := fun i ↦ if i.val < 4 then 3 / 4 else 1 / 4
  refine ⟨8, 3, 2, ψ, ?_⟩
  have hmean : finitePopMean ψ = 1 / 2 := by
    rw [finitePopMean_def, Fin.sum_univ_eight]
    norm_num [ψ]
  have hvar : finitePopVariance ψ = 1 / 16 := by
    rw [finitePopVariance_def, hmean, Fin.sum_univ_eight]
    norm_num [ψ]
  have hhom : finiteMeanHomozygosity ψ = 5 / 8 := by
    rw [finiteMeanHomozygosity_def, Fin.sum_univ_eight]
    norm_num [ψ]
  have hmsq : finitePopMean (fun i ↦ ψ i ^ 2) = 5 / 16 := by
    rw [finitePopMean_def, Fin.sum_univ_eight]
    norm_num [ψ]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num,
    hvar, ?_, ?_, ?_, ?_⟩
  · rw [unaffectedTwinPairs_def]
    norm_num
  · linarith
  · rw [hhom, homogeneousTwinProportion_def, unaffectedTwinPairs_def]
    norm_num
  · rw [hmean, twinTraitPrevalence_def]
    norm_num
  · rw [hmsq]
    norm_num

end ProbabilityTheory
