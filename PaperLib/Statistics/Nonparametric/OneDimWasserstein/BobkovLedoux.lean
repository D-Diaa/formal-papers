/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Statistics.Nonparametric.EmpiricalCdf
import PaperLib.Statistics.Nonparametric.OneDimWasserstein.BernoulliMAD
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Bobkov–Ledoux Characterization of One-Dimensional Empirical Wasserstein Expectations

This module establishes the Bobkov–Ledoux two-sided characterization of the expected
$1$-Wasserstein distance $\mathbb{E}[W_1(\mu, \hat{\mu}_n)]$ between any Borel probability
measure $\mu$ on $\mathbb{R}$ and the empirical measure $\hat{\mu}_n$ of $n \ge 1$ independent
observations with law $\mu$, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. Definition and finiteness of the extended tail functional
   $\mathrm{Tail}_n^{\infty}(\mu) = 2 \int_{\{F_\mu(t)(1 - F_\mu(t)) \le 1/(4n)\}}
   F_\mu(t)(1 - F_\mu(t))\,dt$
   (`ProbabilityTheory.bobkovLedouxTailTerm`) and extended bulk functional
   $\mathrm{Bulk}_n^{\infty}(\mu) = n^{-1/2} \int_{\{F_\mu(t)(1 - F_\mu(t)) > 1/(4n)\}}
   \sqrt{F_\mu(t)(1 - F_\mu(t))}\,dt$
   (`ProbabilityTheory.bobkovLedouxBulkTerm`), together with their finite real-valued counterparts
   (`ProbabilityTheory.bobkovLedouxTailReal`, `ProbabilityTheory.bobkovLedouxBulkReal`).
2. Two-sided characterization in extended nonnegative reals (`ℝ≥0∞`) valid for all Borel
   probability measures $\mu$ without moment assumptions:
   $$\frac{1}{8}\bigl(\mathrm{Tail}_n^{\infty}(\mu) + \mathrm{Bulk}_n^{\infty}(\mu)\bigr) \le
   \mathbb{E}\bigl[W_1(\mu, \hat{\mu}_n)\bigr] \le
   \mathrm{Tail}_n^{\infty}(\mu) + \mathrm{Bulk}_n^{\infty}(\mu).$$
3. Integrability and real Bochner expectation counterparts when $\mu$ has finite first moment.

## Main definitions

* `ProbabilityTheory.bobkovLedouxTailTerm`, `ProbabilityTheory.bobkovLedouxBulkTerm`: tail and
  bulk functionals in `ℝ≥0∞`.
* `ProbabilityTheory.bobkovLedouxTailReal`, `ProbabilityTheory.bobkovLedouxBulkReal`: real-valued
  tail and bulk functionals.

## Main results

* `ProbabilityTheory.bobkovLedouxTailTerm_def`, `ProbabilityTheory.bobkovLedouxBulkTerm_def`,
  `ProbabilityTheory.bobkovLedouxTailReal_def`, `ProbabilityTheory.bobkovLedouxBulkReal_def`,
  `ProbabilityTheory.bobkovLedouxTailTerm_zero`, `ProbabilityTheory.bobkovLedouxBulkTerm_zero`,
  `ProbabilityTheory.bobkovLedouxTailReal_zero`, `ProbabilityTheory.bobkovLedouxBulkReal_zero`:
  definitional unfolding and `n = 0` boundary identities.
* `ProbabilityTheory.lintegral_wassersteinEDist_one_empiricalMeasure_between`,
  `ProbabilityTheory.le_lintegral_wassersteinEDist_one_empiricalMeasure`,
  `ProbabilityTheory.lintegral_wassersteinEDist_one_empiricalMeasure_le`: two-sided `ℝ≥0∞` bounds
  on $\mathbb{E}[W_1(\mu, \hat{\mu}_n)]$.
* `ProbabilityTheory.bobkovLedouxTailTerm_ne_top`, `ProbabilityTheory.bobkovLedouxBulkTerm_ne_top`,
  `ProbabilityTheory.bobkovLedouxTailReal_eq_integral`,
  `ProbabilityTheory.bobkovLedouxBulkReal_eq_integral`,
  `ProbabilityTheory.integrable_wassersteinDist_one_empiricalMeasure`,
  `ProbabilityTheory.integral_wassersteinDist_one_empiricalMeasure_between`: finiteness, Bochner
  integral representations, integrability, and two-sided real Bochner expectation bounds on
  $\mathbb{E}[W_1(\mu, \hat{\mu}_n)]$ under finite first moment.

## References

* S. Bobkov and M. Ledoux, *One-dimensional empirical measures, order statistics, and Kantorovich
  transport distances*, Mem. Amer. Math. Soc. **261** (2019), no. 1259,
  `doi:10.1090/memo/1259`.
* G. R. Shorack and J. A. Wellner, *Empirical Processes with Applications to Statistics*,
  Society for Industrial and Applied Mathematics, 2009, `doi:10.1137/1.9780898719017`,
  ISBN `978-0-89871-684-9`.

## Tags

Wasserstein distance, empirical measure, Bobkov–Ledoux, nonparametric statistics
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-- Extended tail contribution
$2 \int_{\{F_\mu(t)(1 - F_\mu(t)) \le 1/(4n)\}} F_\mu(t)(1 - F_\mu(t))\,dt$ in `ℝ≥0∞` in the
Bobkov–Ledoux characterization of $\mathbb{E}[W_1(\mu, \hat{\mu}_n)]$. -/
@[expose] def bobkovLedouxTailTerm (μ : Measure ℝ) (n : ℕ) : ℝ≥0∞ :=
  2 * ∫⁻ t in {t : ℝ | cdf μ t * (1 - cdf μ t) ≤ 1 / (4 * (n : ℝ))},
    ENNReal.ofReal (cdf μ t * (1 - cdf μ t))

/-- Definitional unfolding of `bobkovLedouxTailTerm`. -/
theorem bobkovLedouxTailTerm_def (μ : Measure ℝ) (n : ℕ) :
    bobkovLedouxTailTerm μ n =
      2 * ∫⁻ t in {t : ℝ | cdf μ t * (1 - cdf μ t) ≤ 1 / (4 * (n : ℝ))},
        ENNReal.ofReal (cdf μ t * (1 - cdf μ t)) :=
  rfl

/-- Extended bulk contribution
$n^{-1/2} \int_{\{F_\mu(t)(1 - F_\mu(t)) > 1/(4n)\}} \sqrt{F_\mu(t)(1 - F_\mu(t))}\,dt$ in
`ℝ≥0∞` in the Bobkov–Ledoux characterization of $\mathbb{E}[W_1(\mu, \hat{\mu}_n)]$. -/
@[expose] def bobkovLedouxBulkTerm (μ : Measure ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / Real.sqrt n) *
    ∫⁻ t in {t : ℝ | 1 / (4 * (n : ℝ)) < cdf μ t * (1 - cdf μ t)},
      ENNReal.ofReal (Real.sqrt (cdf μ t * (1 - cdf μ t)))

/-- Definitional unfolding of `bobkovLedouxBulkTerm`. -/
theorem bobkovLedouxBulkTerm_def (μ : Measure ℝ) (n : ℕ) :
    bobkovLedouxBulkTerm μ n =
      ENNReal.ofReal (1 / Real.sqrt n) *
        ∫⁻ t in {t : ℝ | 1 / (4 * (n : ℝ)) < cdf μ t * (1 - cdf μ t)},
          ENNReal.ofReal (Real.sqrt (cdf μ t * (1 - cdf μ t))) :=
  rfl

/-- Real-valued tail contribution in the Bobkov–Ledoux $W_1$ characterization. -/
@[expose] def bobkovLedouxTailReal (μ : Measure ℝ) (n : ℕ) : ℝ :=
  (bobkovLedouxTailTerm μ n).toReal

/-- Definitional unfolding of `bobkovLedouxTailReal`. -/
theorem bobkovLedouxTailReal_def (μ : Measure ℝ) (n : ℕ) :
    bobkovLedouxTailReal μ n = (bobkovLedouxTailTerm μ n).toReal :=
  rfl

/-- Real-valued bulk contribution in the Bobkov–Ledoux $W_1$ characterization. -/
@[expose] def bobkovLedouxBulkReal (μ : Measure ℝ) (n : ℕ) : ℝ :=
  (bobkovLedouxBulkTerm μ n).toReal

/-- Definitional unfolding of `bobkovLedouxBulkReal`. -/
theorem bobkovLedouxBulkReal_def (μ : Measure ℝ) (n : ℕ) :
    bobkovLedouxBulkReal μ n = (bobkovLedouxBulkTerm μ n).toReal :=
  rfl

private lemma measurable_cdf_mul_one_sub (μ : Measure ℝ) :
    Measurable fun t : ℝ ↦ cdf μ t * (1 - cdf μ t) :=
  (monotone_cdf μ).measurable.mul (measurable_const.sub (monotone_cdf μ).measurable)

@[simp]
theorem bobkovLedouxTailTerm_zero (μ : Measure ℝ) :
    bobkovLedouxTailTerm μ 0 = 0 := by
  rw [bobkovLedouxTailTerm_def]
  have hzero : ∫⁻ t in {t : ℝ | cdf μ t * (1 - cdf μ t) ≤ 1 / (4 * ((0 : ℕ) : ℝ))},
      ENNReal.ofReal (cdf μ t * (1 - cdf μ t)) = 0 := by
    refine (setLIntegral_eq_zero_iff'
      (measurableSet_le (measurable_cdf_mul_one_sub μ) measurable_const)
      (measurable_cdf_mul_one_sub μ).ennreal_ofReal.aemeasurable.restrict).mpr ?_
    refine ae_of_all _ fun t ht ↦ ?_
    have hv_nonneg : 0 ≤ cdf μ t * (1 - cdf μ t) :=
      mul_nonneg (cdf_nonneg μ t) (sub_nonneg.mpr (cdf_le_one μ t))
    have hv_le : cdf μ t * (1 - cdf μ t) ≤ 0 := by simpa using ht
    have hv0 : cdf μ t * (1 - cdf μ t) = 0 := le_antisymm hv_le hv_nonneg
    simp [hv0]
  rw [hzero, mul_zero]

@[simp]
theorem bobkovLedouxBulkTerm_zero (μ : Measure ℝ) :
    bobkovLedouxBulkTerm μ 0 = 0 := by
  simp [bobkovLedouxBulkTerm_def]

@[simp]
theorem bobkovLedouxTailReal_zero (μ : Measure ℝ) :
    bobkovLedouxTailReal μ 0 = 0 := by
  simp [bobkovLedouxTailReal_def]

@[simp]
theorem bobkovLedouxBulkReal_zero (μ : Measure ℝ) :
    bobkovLedouxBulkReal μ 0 = 0 := by
  simp [bobkovLedouxBulkReal_def]

private lemma min_two_mul_eq_of_le {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv0 : 0 ≤ v)
    (hv : v ≤ 1 / (4 * (n : ℝ))) :
    min (2 * v) (Real.sqrt v / Real.sqrt n) = 2 * v := by
  refine min_eq_left ?_
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : (2 * v) ^ 2 ≤ (Real.sqrt v / Real.sqrt n) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hv0, Real.sq_sqrt hn_pos.le]
    have h4 : 4 * v ≤ 1 / (n : ℝ) := by
      have h4n : 4 * (1 / (4 * (n : ℝ))) = 1 / (n : ℝ) := by field_simp
      linarith [mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 4)]
    calc
      (2 * v) ^ 2 = v * (4 * v) := by ring
      _ ≤ v * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left h4 hv0
      _ = v / (n : ℝ) := by ring
  exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2

private lemma min_two_mul_eq_of_gt {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv0 : 0 ≤ v)
    (hv : 1 / (4 * (n : ℝ)) < v) :
    min (2 * v) (Real.sqrt v / Real.sqrt n) = Real.sqrt v / Real.sqrt n := by
  refine min_eq_right ?_
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : (Real.sqrt v / Real.sqrt n) ^ 2 ≤ (2 * v) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hv0, Real.sq_sqrt hn_pos.le]
    have h4 : 1 / (n : ℝ) < 4 * v := by
      have h4n : 4 * (1 / (4 * (n : ℝ))) = 1 / (n : ℝ) := by field_simp
      linarith [mul_lt_mul_of_pos_left hv (by norm_num : (0 : ℝ) < 4)]
    calc
      v / (n : ℝ) = v * (1 / (n : ℝ)) := by ring
      _ ≤ v * (4 * v) := mul_le_mul_of_nonneg_left h4.le hv0
      _ = (2 * v) ^ 2 := by ring
  exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2

private lemma bobkovLedouxTailTerm_add_bulkTerm_eq (μ : Measure ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    bobkovLedouxTailTerm μ n + bobkovLedouxBulkTerm μ n =
      ∫⁻ t : ℝ, ENNReal.ofReal
        (min (2 * (cdf μ t * (1 - cdf μ t)))
          (Real.sqrt (cdf μ t * (1 - cdf μ t)) / Real.sqrt n)) := by
  set S : Set ℝ := {t : ℝ | cdf μ t * (1 - cdf μ t) ≤ 1 / (4 * (n : ℝ))}
  have hS : MeasurableSet S := measurableSet_le (measurable_cdf_mul_one_sub μ) measurable_const
  have hSc : Sᶜ = {t : ℝ | 1 / (4 * (n : ℝ)) < cdf μ t * (1 - cdf μ t)} := by
    ext t
    simp [S, not_le]
  let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal
    (min (2 * (cdf μ t * (1 - cdf μ t)))
      (Real.sqrt (cdf μ t * (1 - cdf μ t)) / Real.sqrt n))
  have htail : bobkovLedouxTailTerm μ n = ∫⁻ t in S, g t := by
    rw [bobkovLedouxTailTerm_def,
      ← lintegral_const_mul _ (measurable_cdf_mul_one_sub μ).ennreal_ofReal]
    refine setLIntegral_congr_fun hS fun t ht ↦ ?_
    have hv0 : 0 ≤ cdf μ t * (1 - cdf μ t) :=
      mul_nonneg (cdf_nonneg μ t) (sub_nonneg.mpr (cdf_le_one μ t))
    dsimp only [g]
    rw [min_two_mul_eq_of_le hn hv0 ht, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num)]
  have hbulk : bobkovLedouxBulkTerm μ n = ∫⁻ t in Sᶜ, g t := by
    have hSc_meas : MeasurableSet {t : ℝ | 1 / (4 * (n : ℝ)) < cdf μ t * (1 - cdf μ t)} :=
      measurableSet_lt measurable_const (measurable_cdf_mul_one_sub μ)
    rw [bobkovLedouxBulkTerm_def, hSc,
      ← lintegral_const_mul _ (measurable_cdf_mul_one_sub μ).sqrt.ennreal_ofReal]
    refine setLIntegral_congr_fun hSc_meas fun t ht ↦ ?_
    have hv0 : 0 ≤ cdf μ t * (1 - cdf μ t) :=
      mul_nonneg (cdf_nonneg μ t) (sub_nonneg.mpr (cdf_le_one μ t))
    dsimp only [g]
    rw [min_two_mul_eq_of_gt hn hv0 ht, ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
  rw [htail, hbulk]
  exact lintegral_add_compl g hS

private lemma aemeasurable_enorm_cdf_sub_empiricalCdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (μ : Measure ℝ) (n : ℕ) [NeZero n]
    {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) :
    AEMeasurable (fun z : Ω × ℝ ↦
      ‖cdf μ z.2 - empiricalCdfOfFintype (fun i ↦ X i z.1) z.2‖ₑ) (P.prod volume) := by
  let Y : Fin n → Ω → ℝ := fun i ↦ (hX i).mk (X i)
  have hYm : ∀ i, Measurable (Y i) := fun i ↦ (hX i).measurable_mk
  have hae : ∀ i, (fun z : Ω × ℝ ↦ X i z.1) =ᵐ[P.prod volume] fun z ↦ Y i z.1 :=
    fun i ↦ Measure.quasiMeasurePreserving_fst.ae (hX i).ae_eq_mk
  have hae_all : ∀ᵐ z ∂(P.prod volume), ∀ i : Fin n, X i z.1 = Y i z.1 :=
    ae_all_iff.mpr hae
  have hmeas_Y : Measurable fun z : Ω × ℝ ↦
      ‖cdf μ z.2 - empiricalCdfOfFintype (fun i ↦ Y i z.1) z.2‖ₑ := by
    have hcdf : Measurable fun z : Ω × ℝ ↦ cdf μ z.2 :=
      (monotone_cdf μ).measurable.comp measurable_snd
    have hemp : Measurable fun z : Ω × ℝ ↦ empiricalCdfOfFintype (fun i ↦ Y i z.1) z.2 := by
      simp_rw [empiricalCdfOfFintype_apply]
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
      have hle : MeasurableSet {z : Ω × ℝ | Y i z.1 ≤ z.2} :=
        measurableSet_le ((hYm i).comp measurable_fst) measurable_snd
      have hind_eq : (fun z : Ω × ℝ ↦ (Set.Iic z.2).indicator (1 : ℝ → ℝ) (Y i z.1)) =
          {z : Ω × ℝ | Y i z.1 ≤ z.2}.indicator 1 := by
        ext z
        by_cases hz : Y i z.1 ≤ z.2 <;> simp [hz]
      rw [hind_eq]
      exact measurable_const.indicator hle
    exact continuous_eNorm.measurable.comp (hcdf.sub hemp)
  refine hmeas_Y.aemeasurable.congr ?_
  filter_upwards [hae_all] with z hz
  have hfun : (fun i ↦ Y i z.1) = (fun i ↦ X i z.1) := funext fun i ↦ (hz i).symm
  rw [hfun]

private lemma lintegral_enorm_cdf_sub_empiricalCdf_at_t {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) [NeZero n] {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) μ P) (t : ℝ) :
    (1 / 8 : ℝ≥0∞) * ENNReal.ofReal
        (min (2 * (cdf μ t * (1 - cdf μ t)))
          (Real.sqrt (cdf μ t * (1 - cdf μ t)) / Real.sqrt n)) ≤
      ∫⁻ ω, ‖cdf μ t - empiricalCdfOfFintype (fun i ↦ X i ω) t‖ₑ ∂P ∧
    ∫⁻ ω, ‖cdf μ t - empiricalCdfOfFintype (fun i ↦ X i ω) t‖ₑ ∂P ≤
      ENNReal.ofReal
        (min (2 * (cdf μ t * (1 - cdf μ t)))
          (Real.sqrt (cdf μ t * (1 - cdf μ t)) / Real.sqrt n)) := by
  set p : ℝ := cdf μ t
  have hp0 : 0 ≤ p := cdf_nonneg μ t
  have hp1 : p ≤ 1 := cdf_le_one μ t
  let B : Fin n → Ω → ℝ := fun i ω ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (X i ω)
  have hindB : iIndepFun B P :=
    hindep.comp (fun _ ↦ (Set.Iic t).indicator (1 : ℝ → ℝ))
      (fun _ ↦ measurable_const.indicator measurableSet_Iic)
  have hB : ∀ i, HasLaw (B i) (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩) P := by
    intro i
    have hBm : AEMeasurable (B i) P :=
      (measurable_const.indicator measurableSet_Iic).comp_aemeasurable (hX i).aemeasurable
    refine (hasLaw_bernoulliMeasure_iff_measureReal_eq hBm hp0 hp1).mpr ⟨?_, ?_⟩
    · have hset : {ω | B i ω = 1} = {ω | X i ω ≤ t} := by
        ext ω
        by_cases h : X i ω ≤ t <;> simp [B, h]
      rw [hset]
      exact ((hX i).measureReal_eq measurableSet_Iic).trans (cdf_eq_real μ t).symm
    · have hset : {ω | B i ω = 0} = {ω | X i ω ∉ Set.Iic t} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_Iic, B, Set.indicator_apply]
        split_ifs with h <;> simp [h]
      have hcompl_eq : P.real {ω | X i ω ∉ Set.Iic t} = μ.real (Set.Iic t)ᶜ :=
        (hX i).measureReal_eq measurableSet_Iic.compl
      rw [hset, hcompl_eq, measureReal_compl measurableSet_Iic,
        measureReal_def (s := Set.univ), measure_univ, ENNReal.toReal_one, ← cdf_eq_real]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have heq_integrand : (fun ω ↦ ‖cdf μ t - empiricalCdfOfFintype (fun i ↦ X i ω) t‖ₑ) =
      fun ω ↦ ENNReal.ofReal ((n : ℝ)⁻¹ * |∑ i : Fin n, B i ω - (n : ℝ) * p|) := by
    ext ω
    rw [Real.eNorm_eq_ofReal_abs]
    congr 1
    rw [empiricalCdfOfFintype_apply, Fintype.card_fin]
    have hdiff : p - (n : ℝ)⁻¹ * ∑ i : Fin n, B i ω =
        -((n : ℝ)⁻¹ * (∑ i : Fin n, B i ω - (n : ℝ) * p)) := by
      field_simp
      ring
    rw [hdiff, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  have hint_abs : Integrable (fun ω ↦ |∑ i : Fin n, B i ω - (n : ℝ) * p|) P := by
    have hBi : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable (B i) P := fun i _ ↦
      (hB i).integrable (integrable_bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩ id)
    exact ((integrable_finsetSum Finset.univ hBi).sub (integrable_const ((n : ℝ) * p))).abs
  have hlint_eq : ∫⁻ ω, ‖cdf μ t - empiricalCdfOfFintype (fun i ↦ X i ω) t‖ₑ ∂P =
      ENNReal.ofReal ((n : ℝ)⁻¹ * ∫ ω, |∑ i : Fin n, B i ω - (n : ℝ) * p| ∂P) := by
    rw [heq_integrand]
    simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le)]
    rw [lintegral_const_mul'' _ hint_abs.aemeasurable.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hint_abs (ae_of_all _ fun _ ↦ abs_nonneg _),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le)]
  have hmin_eq : (n : ℝ)⁻¹ * min (2 * (n : ℝ) * p * (1 - p))
      (Real.sqrt ((n : ℝ) * p * (1 - p))) =
      min (2 * (p * (1 - p))) (Real.sqrt (p * (1 - p)) / Real.sqrt n) := by
    rw [mul_min_of_nonneg _ _ (inv_nonneg.mpr hn_pos.le)]
    congr 1
    · field_simp
    · have hmul : (n : ℝ) * p * (1 - p) = (n : ℝ) * (p * (1 - p)) := mul_assoc _ _ _
      rw [hmul, Real.sqrt_mul hn_pos.le]
      have hsqrt_inv : (n : ℝ)⁻¹ * Real.sqrt n = 1 / Real.sqrt n := by
        have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        field_simp
        nlinarith
      calc
        (n : ℝ)⁻¹ * (Real.sqrt n * Real.sqrt (p * (1 - p)))
          = ((n : ℝ)⁻¹ * Real.sqrt n) * Real.sqrt (p * (1 - p)) := by ring
        _ = (1 / Real.sqrt n) * Real.sqrt (p * (1 - p)) := by rw [hsqrt_inv]
        _ = Real.sqrt (p * (1 - p)) / Real.sqrt n := one_div_mul_eq_div _ _
  have hup := bernoulli_sum_abs_sub_mean_le hp0 hp1 hindB hB
  have hlow := le_bernoulli_sum_abs_sub_mean (NeZero.one_le) hp0 hp1 hindB hB
  rw [hlint_eq, ← hmin_eq]
  constructor
  · have h18 : (1 / 8 : ℝ≥0∞) = ENNReal.ofReal (1 / 8 : ℝ) := by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [h18, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [inv_nonneg.mpr hn_pos.le]
  · refine ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul_of_nonneg_left hup (inv_nonneg.mpr hn_pos.le)

/-- **Bobkov–Ledoux 1D Empirical $W_1$ Characterization (`ℝ≥0∞` form)**: for any Borel probability
measure $\mu$ on $\mathbb{R}$, $n \ge 1$, and $n$ i.i.d. observations $X_1, \dots, X_n$ with law
$\mu$,
$$\frac{1}{8}\bigl(\mathrm{Tail}_n^{\infty}(\mu) + \mathrm{Bulk}_n^{\infty}(\mu)\bigr) \le
\mathbb{E}\bigl[W_1(\mu, \hat{\mu}_n)\bigr] \le
\mathrm{Tail}_n^{\infty}(\mu) + \mathrm{Bulk}_n^{\infty}(\mu).$$ -/
theorem lintegral_wassersteinEDist_one_empiricalMeasure_between
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P) :
    (1 / 8 : ℝ≥0∞) * (bobkovLedouxTailTerm μ n + bobkovLedouxBulkTerm μ n) ≤
      ∫⁻ ω, TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) ∂P ∧
    ∫⁻ ω, TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) ∂P ≤
      bobkovLedouxTailTerm μ n + bobkovLedouxBulkTerm μ n := by
  -- Step 1: Rewrite W₁ via the 1D CDF L¹ identity and swap expectations by Tonelli's theorem.
  have hw_eq : (fun ω ↦ TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)) =
      fun ω ↦ ∫⁻ t, ‖cdf μ t - empiricalCdfOfFintype (fun i ↦ X i ω) t‖ₑ := by
    ext ω
    rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub, empiricalCdfOfFintype_def]
  have hae_curried : AEMeasurable
      (Function.uncurry fun ω t ↦ ‖cdf μ t - empiricalCdfOfFintype (fun i ↦ X i ω) t‖ₑ)
      (P.prod volume) :=
    aemeasurable_enorm_cdf_sub_empiricalCdf μ n fun i ↦ (hX i).aemeasurable
  have hswap : (∫⁻ ω, (∫⁻ t, ‖cdf μ t - empiricalCdfOfFintype (fun i ↦ X i ω) t‖ₑ) ∂P) =
      ∫⁻ t, ∫⁻ ω, ‖cdf μ t - empiricalCdfOfFintype (fun i ↦ X i ω) t‖ₑ ∂P :=
    lintegral_lintegral_swap hae_curried
  -- Step 2: Express Tail + Bulk as a single pointwise minimum and apply the Bernoulli MAD bounds.
  have hsum_eq := bobkovLedouxTailTerm_add_bulkTerm_eq μ (NeZero.one_le (n := n))
  have hm_min : Measurable fun t : ℝ ↦ ENNReal.ofReal
      (min (2 * (cdf μ t * (1 - cdf μ t)))
        (Real.sqrt (cdf μ t * (1 - cdf μ t)) / Real.sqrt n)) := by
    have hm1 : Measurable fun t : ℝ ↦ 2 * (cdf μ t * (1 - cdf μ t)) :=
      measurable_const.mul (measurable_cdf_mul_one_sub μ)
    have hm2 : Measurable fun t : ℝ ↦ Real.sqrt (cdf μ t * (1 - cdf μ t)) / Real.sqrt n :=
      (measurable_cdf_mul_one_sub μ).sqrt.div_const _
    exact (hm1.min hm2).ennreal_ofReal
  rw [hw_eq, hswap, hsum_eq, ← lintegral_const_mul (1 / 8 : ℝ≥0∞) hm_min]
  constructor
  · exact lintegral_mono fun t ↦ (lintegral_enorm_cdf_sub_empiricalCdf_at_t μ n hindep hX t).1
  · exact lintegral_mono fun t ↦ (lintegral_enorm_cdf_sub_empiricalCdf_at_t μ n hindep hX t).2

/-- Lower bound half of `lintegral_wassersteinEDist_one_empiricalMeasure_between`. -/
theorem le_lintegral_wassersteinEDist_one_empiricalMeasure
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P) :
    (1 / 8 : ℝ≥0∞) * (bobkovLedouxTailTerm μ n + bobkovLedouxBulkTerm μ n) ≤
      ∫⁻ ω, TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) ∂P :=
  (lintegral_wassersteinEDist_one_empiricalMeasure_between μ n hindep hX).1

/-- Upper bound half of `lintegral_wassersteinEDist_one_empiricalMeasure_between`. -/
theorem lintegral_wassersteinEDist_one_empiricalMeasure_le
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P) :
    ∫⁻ ω, TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) ∂P ≤
      bobkovLedouxTailTerm μ n + bobkovLedouxBulkTerm μ n :=
  (lintegral_wassersteinEDist_one_empiricalMeasure_between μ n hindep hX).2

private lemma lintegral_cdf_mul_one_sub_ne_top (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) :
    ∫⁻ s : ℝ, ENNReal.ofReal (cdf μ s * (1 - cdf μ s)) ≠ ∞ := by
  have hsymm := TauCeti.lintegral_enorm_sub_eq_lintegral_measure_symmDiff
    (μ.prod μ) measurable_fst.aemeasurable measurable_snd.aemeasurable
  have hprod_eq : ∀ s : ℝ,
      (μ.prod μ) (symmDiff {z : ℝ × ℝ | z.1 ≤ s} {z : ℝ × ℝ | z.2 ≤ s}) =
        2 * ENNReal.ofReal (cdf μ s * (1 - cdf μ s)) := fun s ↦ by
    have hset : symmDiff {z : ℝ × ℝ | z.1 ≤ s} {z : ℝ × ℝ | z.2 ≤ s} =
        (Set.Iic s ×ˢ Set.Ioi s) ∪ (Set.Ioi s ×ˢ Set.Iic s) := by
      ext ⟨x, y⟩
      simp only [Set.mem_symmDiff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod,
        Set.mem_Iic, Set.mem_Ioi, not_le]
      tauto
    have hdisj : Disjoint (Set.Iic s ×ˢ Set.Ioi s) (Set.Ioi s ×ˢ Set.Iic s) := by
      rw [Set.disjoint_prod]
      left
      exact Set.Iic_disjoint_Ioi le_rfl
    have hm2 : MeasurableSet (Set.Ioi s ×ˢ Set.Iic s) := measurableSet_Ioi.prod measurableSet_Iic
    have hIoi : μ (Set.Ioi s) = ENNReal.ofReal (1 - cdf μ s) := by
      rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top μ _), measure_univ,
        ← ENNReal.ofReal_one, ← ofReal_cdf]
      exact (ENNReal.ofReal_sub 1 (cdf_nonneg μ s)).symm
    have hIic : μ (Set.Iic s) = ENNReal.ofReal (cdf μ s) := (ofReal_cdf μ s).symm
    rw [hset, measure_union hdisj hm2, Measure.prod_prod, Measure.prod_prod, hIic, hIoi,
      mul_comm (ENNReal.ofReal (1 - cdf μ s)), ← two_mul, ← ENNReal.ofReal_mul (cdf_nonneg μ s)]
  obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.mp hμ
  have hx₀_int : ∫⁻ y, edist x₀ y ∂μ < ⊤ := by
    have h1 : ∫⁻ y, edist x₀ y ∂μ = eLpNorm (fun y ↦ edist x₀ y) 1 μ :=
      (eLpNorm_one_eq_lintegral_eNorm hx₀.aestronglyMeasurable).symm
    rw [h1]
    exact hx₀.eLpNorm_lt_top
  have hfin_prod : ∫⁻ z : ℝ × ℝ, ‖z.1 - z.2‖ₑ ∂(μ.prod μ) < ⊤ := by
    have htri : ∀ z : ℝ × ℝ, ‖z.1 - z.2‖ₑ ≤ edist x₀ z.1 + edist x₀ z.2 := fun z ↦ by
      rw [← eDist_eq_eNorm_sub]
      exact (edist_triangle z.1 x₀ z.2).trans_eq (by rw [edist_comm z.1 x₀])
    have h1 : ∫⁻ z : ℝ × ℝ, edist x₀ z.1 ∂(μ.prod μ) = ∫⁻ y, edist x₀ y ∂μ := by
      rw [lintegral_prod (fun z : ℝ × ℝ ↦ edist x₀ z.1) (by fun_prop)]
      simp
    have h2 : ∫⁻ z : ℝ × ℝ, edist x₀ z.2 ∂(μ.prod μ) = ∫⁻ y, edist x₀ y ∂μ := by
      rw [lintegral_prod_symm (fun z : ℝ × ℝ ↦ edist x₀ z.2) (by fun_prop)]
      simp
    calc
      ∫⁻ z : ℝ × ℝ, ‖z.1 - z.2‖ₑ ∂(μ.prod μ)
        ≤ ∫⁻ z : ℝ × ℝ, (edist x₀ z.1 + edist x₀ z.2) ∂(μ.prod μ) := lintegral_mono htri
      _ = ∫⁻ z : ℝ × ℝ, edist x₀ z.1 ∂(μ.prod μ) +
            ∫⁻ z : ℝ × ℝ, edist x₀ z.2 ∂(μ.prod μ) :=
          lintegral_add_left (measurable_edist_right.comp measurable_fst) _
      _ = ∫⁻ y, edist x₀ y ∂μ + ∫⁻ y, edist x₀ y ∂μ := by rw [h1, h2]
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hx₀_int, hx₀_int⟩
  simp_rw [hprod_eq] at hsymm
  rw [lintegral_const_mul _ (measurable_cdf_mul_one_sub μ).ennreal_ofReal] at hsymm
  have h2_lt : 2 * ∫⁻ s : ℝ, ENNReal.ofReal (cdf μ s * (1 - cdf μ s)) < ⊤ :=
    hsymm ▸ hfin_prod
  intro htop
  rw [htop] at h2_lt
  simp at h2_lt

/-- When $\mu$ has finite first moment, `bobkovLedouxTailTerm μ n` is finite for every $n$. -/
theorem bobkovLedouxTailTerm_ne_top (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (n : ℕ) :
    bobkovLedouxTailTerm μ n ≠ ∞ := by
  rw [bobkovLedouxTailTerm_def]
  refine ENNReal.mul_ne_top (by simp) ?_
  exact ne_top_of_le_ne_top (lintegral_cdf_mul_one_sub_ne_top μ hμ)
    (setLIntegral_le_lintegral _ _)

/-- When $\mu$ has finite first moment, `bobkovLedouxBulkTerm μ n` is finite for every $n$. -/
theorem bobkovLedouxBulkTerm_ne_top (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (n : ℕ) :
    bobkovLedouxBulkTerm μ n ≠ ∞ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hsum_le : bobkovLedouxTailTerm μ n + bobkovLedouxBulkTerm μ n ≤
        2 * ∫⁻ t : ℝ, ENNReal.ofReal (cdf μ t * (1 - cdf μ t)) := by
      rw [bobkovLedouxTailTerm_add_bulkTerm_eq μ hn,
        ← lintegral_const_mul _ (measurable_cdf_mul_one_sub μ).ennreal_ofReal]
      refine lintegral_mono fun t ↦ ?_
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
    have hsum_ne : bobkovLedouxTailTerm μ n + bobkovLedouxBulkTerm μ n ≠ ∞ :=
      ne_top_of_le_ne_top
        (ENNReal.mul_ne_top (by simp) (lintegral_cdf_mul_one_sub_ne_top μ hμ)) hsum_le
    exact (ENNReal.add_ne_top.mp hsum_ne).2

private lemma setIntegral_toReal_eq_of_nonneg_ne_top {f : ℝ → ℝ} {S : Set ℝ}
    (hS : MeasurableSet S) (hf_meas : Measurable f) (hf_nonneg : ∀ t, 0 ≤ f t)
    (hint_ne : ∫⁻ t in S, ENNReal.ofReal (f t) ≠ ∞) :
    (∫⁻ t in S, ENNReal.ofReal (f t)).toReal = ∫ t in S, f t := by
  have hint : IntegrableOn f S volume := by
    refine ⟨hf_meas.aestronglyMeasurable.restrict, ?_⟩
    rw [HasFiniteIntegral, lt_top_iff_ne_top]
    have hcongr : (∫⁻ t in S, ‖f t‖ₑ) = ∫⁻ t in S, ENNReal.ofReal (f t) :=
      setLIntegral_congr_fun hS fun t _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nonneg t)]
    rwa [hcongr]
  have hof := ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_ae (ae_of_all _ hf_nonneg))
  rw [← hof]
  exact ENNReal.toReal_ofReal (setIntegral_nonneg hS fun t _ ↦ hf_nonneg t)

/-- Bochner integral representation of `bobkovLedouxTailReal μ n` under finite first moment. -/
theorem bobkovLedouxTailReal_eq_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (n : ℕ) :
    bobkovLedouxTailReal μ n =
      2 * ∫ t in {t : ℝ | cdf μ t * (1 - cdf μ t) ≤ 1 / (4 * (n : ℝ))},
        cdf μ t * (1 - cdf μ t) := by
  rw [bobkovLedouxTailReal_def, bobkovLedouxTailTerm_def, ENNReal.toReal_mul]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  set S : Set ℝ := {t : ℝ | cdf μ t * (1 - cdf μ t) ≤ 1 / (4 * (n : ℝ))}
  have hS : MeasurableSet S := measurableSet_le (measurable_cdf_mul_one_sub μ) measurable_const
  have hint_ne : ∫⁻ t in S, ENNReal.ofReal (cdf μ t * (1 - cdf μ t)) ≠ ∞ :=
    ne_top_of_le_ne_top (lintegral_cdf_mul_one_sub_ne_top μ hμ) (setLIntegral_le_lintegral _ _)
  exact setIntegral_toReal_eq_of_nonneg_ne_top hS (measurable_cdf_mul_one_sub μ)
    (fun t ↦ mul_nonneg (cdf_nonneg μ t) (sub_nonneg.mpr (cdf_le_one μ t))) hint_ne

/-- Bochner integral representation of `bobkovLedouxBulkReal μ n` under finite first moment. -/
theorem bobkovLedouxBulkReal_eq_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (n : ℕ) :
    bobkovLedouxBulkReal μ n =
      (1 / Real.sqrt n) * ∫ t in {t : ℝ | 1 / (4 * (n : ℝ)) < cdf μ t * (1 - cdf μ t)},
        Real.sqrt (cdf μ t * (1 - cdf μ t)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [bobkovLedouxBulkReal_def, bobkovLedouxBulkTerm_def, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    congr 1
    set S : Set ℝ := {t : ℝ | 1 / (4 * (n : ℝ)) < cdf μ t * (1 - cdf μ t)}
    have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_cdf_mul_one_sub μ)
    have hbulk_ne : bobkovLedouxBulkTerm μ n ≠ ∞ := bobkovLedouxBulkTerm_ne_top μ hμ n
    rw [bobkovLedouxBulkTerm_def] at hbulk_ne
    have hc0 : ENNReal.ofReal (1 / Real.sqrt n) ≠ 0 :=
      ENNReal.ofReal_pos.mpr (one_div_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))) |>.ne'
    have hint_ne : ∫⁻ t in S, ENNReal.ofReal (Real.sqrt (cdf μ t * (1 - cdf μ t))) ≠ ∞ := by
      intro htop
      rw [htop, ENNReal.mul_top hc0] at hbulk_ne
      exact hbulk_ne rfl
    exact setIntegral_toReal_eq_of_nonneg_ne_top hS (measurable_cdf_mul_one_sub μ).sqrt
      (fun t ↦ Real.sqrt_nonneg _) hint_ne

/-- Integrability of the empirical $1$-Wasserstein distance when $\mu$ has finite first moment. -/
theorem integrable_wassersteinDist_one_empiricalMeasure
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 1 μ)
    (n : ℕ) [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P) :
    Integrable (fun ω ↦ (TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)).toReal) P := by
  have hw_eq : (fun ω ↦ TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)) =
      fun ω ↦ ∫⁻ t, ‖cdf μ t - empiricalCdfOfFintype (fun i ↦ X i ω) t‖ₑ := by
    ext ω
    rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub, empiricalCdfOfFintype_def]
  have hae_w : AEMeasurable (fun ω ↦ TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)) P := by
    rw [hw_eq]
    exact AEMeasurable.lintegral_prod_right'
      (aemeasurable_enorm_cdf_sub_empiricalCdf μ n fun i ↦ (hX i).aemeasurable)
  have hle := lintegral_wassersteinEDist_one_empiricalMeasure_le μ n hindep hX
  have htop : ∫⁻ ω, TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) ∂P ≠ ∞ :=
    ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨bobkovLedouxTailTerm_ne_top μ hμ n,
        bobkovLedouxBulkTerm_ne_top μ hμ n⟩) hle
  refine ⟨hae_w.ennreal_toReal.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lt_top_iff_ne_top]
  have htoReal : (fun ω ↦ ‖(TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)).toReal‖ₑ) ≤
      fun ω ↦ TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) := fun ω ↦ by
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  exact ne_top_of_le_ne_top htop (lintegral_mono htoReal)

private lemma wassersteinEDist_one_empiricalMeasure_ne_top
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 1 μ)
    (n : ℕ) [NeZero n] (x : Fin n → ℝ) :
    TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) ≠ ∞ := by
  let ν : ProbabilityMeasure ℝ := TauCeti.Probability.empiricalMeasureOfFintype x
  have hsupp : ∀ᵐ y ∂(ν : Measure ℝ),
      y ∈ (Finset.image x Finset.univ : Finset ℝ) := by
    have hmeas_set : MeasurableSet ((Finset.image x Finset.univ : Finset ℝ) : Set ℝ) :=
      Finset.measurableSet _
    rw [ae_iff]
    have hzero : (ν : Measure ℝ) (Finset.image x Finset.univ : Set ℝ)ᶜ = 0 := by
      rw [measure_compl hmeas_set (measure_ne_top _ _), measure_univ,
        TauCeti.Probability.empiricalMeasureOfFintype_apply hmeas_set, Fintype.card_fin]
      have hsum : ∑ i : Fin n, (Finset.image x Finset.univ : Set ℝ).indicator
          (1 : ℝ → ℝ≥0∞) (x i) = n := by
        have h1 : ∀ i : Fin n, (Finset.image x Finset.univ : Set ℝ).indicator
            (1 : ℝ → ℝ≥0∞) (x i) = 1 := fun i ↦
          Set.indicator_of_mem
            (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))) 1
        rw [Finset.sum_congr rfl fun i _ ↦ h1 i]
        simp
      rw [hsum, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (by simp), tsub_self]
    exact hzero
  have hν_mom : TauCeti.HasFiniteMoment 1 (ν : Measure ℝ) :=
    TauCeti.hasFiniteMoment_of_ae_mem_finset (0 : ℝ) hsupp
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hμ).mp hν_mom

/-- **Bobkov–Ledoux 1D Empirical $W_1$ Characterization (`ℝ` form)**: when $\mu$ has finite first
moment, the Bochner expectation of $W_1(\mu, \hat{\mu}_n)$ satisfies
$$\frac{1}{8}\bigl(\mathrm{Tail}_n^{\mathbb{R}}(\mu) + \mathrm{Bulk}_n^{\mathbb{R}}(\mu)\bigr) \le
\mathbb{E}\bigl[W_1(\mu, \hat{\mu}_n)\bigr] \le
\mathrm{Tail}_n^{\mathbb{R}}(\mu) + \mathrm{Bulk}_n^{\mathbb{R}}(\mu).$$ -/
theorem integral_wassersteinDist_one_empiricalMeasure_between
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 1 μ)
    (n : ℕ) [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P) :
    (1 / 8 : ℝ) * (bobkovLedouxTailReal μ n + bobkovLedouxBulkReal μ n) ≤
      ∫ ω, (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)).toReal ∂P ∧
    ∫ ω, (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)).toReal ∂P ≤
      bobkovLedouxTailReal μ n + bobkovLedouxBulkReal μ n := by
  -- Step 1: Verify integrability and finite a.e. W₁ values to lift Bochner integral to ℝ≥0∞.
  have hint := integrable_wassersteinDist_one_empiricalMeasure μ hμ n hindep hX
  have hfin : ∀ ω, TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) ≠ ∞ :=
    fun ω ↦ wassersteinEDist_one_empiricalMeasure_ne_top μ hμ n (fun i ↦ X i ω)
  have hofReal : ENNReal.ofReal (∫ ω, (TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)).toReal ∂P) =
      ∫⁻ ω, TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ) ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
    refine lintegral_congr fun ω ↦ ENNReal.ofReal_toReal (hfin ω)
  -- Step 2: Combine finiteness of the tail/bulk functionals with the ℝ≥0∞ characterization.
  have htail_ne : bobkovLedouxTailTerm μ n ≠ ∞ := bobkovLedouxTailTerm_ne_top μ hμ n
  have hbulk_ne : bobkovLedouxBulkTerm μ n ≠ ∞ := bobkovLedouxBulkTerm_ne_top μ hμ n
  have hsum_ofReal : ENNReal.ofReal (bobkovLedouxTailReal μ n + bobkovLedouxBulkReal μ n) =
      bobkovLedouxTailTerm μ n + bobkovLedouxBulkTerm μ n := by
    rw [bobkovLedouxTailReal_def, bobkovLedouxBulkReal_def,
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal htail_ne, ENNReal.ofReal_toReal hbulk_ne]
  have hbetween := lintegral_wassersteinEDist_one_empiricalMeasure_between μ n hindep hX
  constructor
  · have h18 : (1 / 8 : ℝ≥0∞) = ENNReal.ofReal (1 / 8 : ℝ) := by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    have hlow' :
        ENNReal.ofReal ((1 / 8 : ℝ) * (bobkovLedouxTailReal μ n + bobkovLedouxBulkReal μ n)) ≤
        ENNReal.ofReal (∫ ω, (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype
            (fun i ↦ X i ω) : Measure ℝ)).toReal ∂P) := by
      rw [ENNReal.ofReal_mul (by norm_num), ← h18, hsum_ofReal, hofReal]
      exact hbetween.1
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)).mp hlow'
  · have hup' : ENNReal.ofReal (∫ ω, (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ X i ω) : Measure ℝ)).toReal ∂P) ≤
        ENNReal.ofReal (bobkovLedouxTailReal μ n + bobkovLedouxBulkReal μ n) := by
      rw [hofReal, hsum_ofReal]
      exact hbetween.2
    exact (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).mp hup'

end ProbabilityTheory
