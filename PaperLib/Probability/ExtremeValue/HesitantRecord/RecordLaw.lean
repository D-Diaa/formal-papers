module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Probability.ExtremeValue.HesitantRecord.MarkovChain
public import Mathlib.Probability.Distributions.Poisson.Basic

import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Renyi
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# HASPLID Record Laws, Poisson Record Counts, and Record-Value Densities

This module establishes the exponential-increment and Gamma laws for strict lower record values
`nthLowerRecordValue` of the HASPLID chain `hesitantChainMeasure ρ α lam`, Zabinsky–Bulger–
Khompatraporn (2010) Propositions 2, 3, and 7, and Radon–Nikodym densities of
`nthLowerRecordValue · k`:

1. **Exponential transformation and Gamma laws**:
   `lowerRecordExp ρ lam Y k := -lam * Real.log (cdf ρ (nthLowerRecordValue Y k))` and
   `lowerRecordExpIncrement ρ lam Y k := lowerRecordExp ρ lam Y (k + 1) - lowerRecordExp ρ lam Y k`
   are independent `expMeasure 1` random variables (`hasLaw_prefixLowerRecordExpIncrements`,
   `iIndepFun_lowerRecordExpIncrements`), giving `hasLaw_lowerRecordExp` (`gammaMeasure (k + 1) 1`).
2. **Proposition 3 (Regularized Gamma survival and CDF)**:
   `probReal_gt_nthLowerRecordValue_eq`, `probReal_gt_nthLowerRecordValue_eq_sum`, boundary
   `probReal_gt_nthLowerRecordValue_of_cdf_eq_zero`, and `cdf_map_nthLowerRecordValue_eq`.
3. **Proposition 2 (Poisson record count above `y`)**:
   `measurable_lowerRecordCountAbove`, `ae_finite_setOf_gt_nthLowerRecordValue`,
   `ae_le_lowerRecordCountAbove_iff_gt_nthLowerRecordValue`, `hasLaw_lowerRecordCountAbove`,
   `probReal_lowerRecordCountAbove_eq`, and `probReal_lowerRecordCountAbove_eq_rpow`.
4. **Proposition 7 (Multi-run independent failure product)**:
   `probReal_pi_forall_gt_nthLowerRecordValue_eq`.
5. **Radon–Nikodym densities and witnesses**:
   `map_nthLowerRecordValue_eq_withDensity`, Lebesgue densities from `HasDerivAt` on `(a, b)`,
   `(a, ∞)`, and `ℝ`, and concrete witnesses on `uniformMeasure 0 1` and `expMeasure 1`.

## Main declarations

* `PaperLib.ProbabilityTheory.lowerRecordExp`, `PaperLib.ProbabilityTheory.lowerRecordExpIncrement`,
  `PaperLib.ProbabilityTheory.hasLaw_prefixLowerRecordExpIncrements`,
  `PaperLib.ProbabilityTheory.hasLaw_lowerRecordExp_zero`,
  `PaperLib.ProbabilityTheory.hasLaw_lowerRecordExpIncrement`,
  `PaperLib.ProbabilityTheory.iIndepFun_lowerRecordExpIncrements`,
  `PaperLib.ProbabilityTheory.hasLaw_lowerRecordExp`.
* `PaperLib.ProbabilityTheory.absolutelyContinuous_map_nthLowerRecordValue`,
  `PaperLib.ProbabilityTheory.probReal_gt_nthLowerRecordValue_eq`,
  `PaperLib.ProbabilityTheory.probReal_gt_nthLowerRecordValue_eq_sum`,
  `PaperLib.ProbabilityTheory.probReal_gt_nthLowerRecordValue_of_cdf_eq_zero`,
  `PaperLib.ProbabilityTheory.cdf_map_nthLowerRecordValue_eq`,
  `PaperLib.ProbabilityTheory.continuous_cdf_map_nthLowerRecordValue`.
* `PaperLib.ProbabilityTheory.measurable_lowerRecordCountAbove`,
  `PaperLib.ProbabilityTheory.ae_finite_setOf_gt_nthLowerRecordValue`,
  `PaperLib.ProbabilityTheory.ae_le_lowerRecordCountAbove_iff_gt_nthLowerRecordValue`,
  `PaperLib.ProbabilityTheory.hasLaw_lowerRecordCountAbove`,
  `PaperLib.ProbabilityTheory.probReal_lowerRecordCountAbove_eq`,
  `PaperLib.ProbabilityTheory.probReal_lowerRecordCountAbove_eq_rpow`.
* `PaperLib.ProbabilityTheory.probReal_pi_forall_gt_nthLowerRecordValue_eq`.
* `PaperLib.ProbabilityTheory.map_nthLowerRecordValue_eq_withDensity`,
  `PaperLib.ProbabilityTheory.map_nthLowerRecordValue_eq_withDensity_of_hasDerivAt`,
  `PaperLib.ProbabilityTheory.map_nthLowerRecordValue_eq_withDensity_Ioi_of_hasDerivAt`,
  `PaperLib.ProbabilityTheory.map_nthLowerRecordValue_eq_withDensity_univ_of_hasDerivAt`.

## References

* Z. B. Zabinsky, D. W. Bulger, and C. Khompatraporn, *Stopping and restarting strategy for
  stochastic sequential search in global optimization*, Journal of Global Optimization 46 (2010),
  273–286.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Exponential Transformation and Gamma Laws of HASPLID Lower Records -/

section ExpTransformAndGamma

/-- Exponentially transformed `k`-th strict lower record value
`-lam * Real.log (cdf ρ (nthLowerRecordValue Y k))`. -/
def lowerRecordExp (ρ : Measure ℝ) (lam : ℝ) (Y : ℕ → ℝ) (k : ℕ) : ℝ :=
  -lam * Real.log (cdf ρ (nthLowerRecordValue Y k))

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.lowerRecordExp`. -/
theorem lowerRecordExp_def (ρ : Measure ℝ) (lam : ℝ) (Y : ℕ → ℝ) :
    lowerRecordExp ρ lam Y = fun k ↦ -lam * Real.log (cdf ρ (nthLowerRecordValue Y k)) := (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.lowerRecordExp`. -/
@[simp, grind =]
theorem lowerRecordExp_apply (ρ : Measure ℝ) (lam : ℝ) (Y : ℕ → ℝ) (k : ℕ) :
    lowerRecordExp ρ lam Y k = -lam * Real.log (cdf ρ (nthLowerRecordValue Y k)) := (rfl)

/-- `fun Y ↦ lowerRecordExp ρ lam Y k` is measurable on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_lowerRecordExp (ρ : Measure ℝ) (lam : ℝ) (k : ℕ) :
    Measurable (fun Y : ℕ → ℝ ↦ lowerRecordExp ρ lam Y k) :=
  measurable_const.mul
    (Real.measurable_log.comp ((monotone_cdf ρ).measurable.comp (measurable_nthLowerRecordValue k)))

/-- Exponential increment `lowerRecordExp ρ lam Y (k + 1) - lowerRecordExp ρ lam Y k` between
successive HASPLID strict lower records. -/
def lowerRecordExpIncrement (ρ : Measure ℝ) (lam : ℝ) (Y : ℕ → ℝ) (k : ℕ) : ℝ :=
  lowerRecordExp ρ lam Y (k + 1) - lowerRecordExp ρ lam Y k

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.lowerRecordExpIncrement`. -/
theorem lowerRecordExpIncrement_def (ρ : Measure ℝ) (lam : ℝ) (Y : ℕ → ℝ) :
    lowerRecordExpIncrement ρ lam Y =
      fun k ↦ lowerRecordExp ρ lam Y (k + 1) - lowerRecordExp ρ lam Y k := (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.lowerRecordExpIncrement`. -/
@[simp, grind =]
theorem lowerRecordExpIncrement_apply (ρ : Measure ℝ) (lam : ℝ) (Y : ℕ → ℝ) (k : ℕ) :
    lowerRecordExpIncrement ρ lam Y k =
      lowerRecordExp ρ lam Y (k + 1) - lowerRecordExp ρ lam Y k := (rfl)

/-- `fun Y ↦ lowerRecordExpIncrement ρ lam Y k` is measurable on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_lowerRecordExpIncrement (ρ : Measure ℝ) (lam : ℝ) (k : ℕ) :
    Measurable (fun Y : ℕ → ℝ ↦ lowerRecordExpIncrement ρ lam Y k) :=
  (measurable_lowerRecordExp ρ lam (k + 1)).sub (measurable_lowerRecordExp ρ lam k)

private def prefixLowerRecordExpIncrements (ρ : Measure ℝ) (lam : ℝ) (k : ℕ) (Y : ℕ → ℝ)
    (i : Fin (k + 1)) : ℝ :=
  if i.1 = 0 then lowerRecordExp ρ lam Y 0 else lowerRecordExpIncrement ρ lam Y (i.1 - 1)

private lemma measurable_prefixLowerRecordExpIncrements (ρ : Measure ℝ) (lam : ℝ) (k : ℕ) :
    Measurable (prefixLowerRecordExpIncrements ρ lam k) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  dsimp only [prefixLowerRecordExpIncrements]
  split_ifs <;>
    [exact measurable_lowerRecordExp ρ lam 0; exact measurable_lowerRecordExpIncrement ρ lam _]

private lemma sum_prefixLowerRecordExpIncrements (ρ : Measure ℝ) (lam : ℝ) (Y : ℕ → ℝ) (k : ℕ) :
    ∑ i : Fin (k + 1), prefixLowerRecordExpIncrements ρ lam k Y i =
      lowerRecordExp ρ lam Y k := by
  induction k with
  | zero => simp [prefixLowerRecordExpIncrements]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hfront : ∑ i : Fin (k + 1),
        prefixLowerRecordExpIncrements ρ lam (k + 1) Y i.castSucc =
        lowerRecordExp ρ lam Y k := by
      simpa only [prefixLowerRecordExpIncrements, Fin.val_castSucc] using ih
    have hlast : prefixLowerRecordExpIncrements ρ lam (k + 1) Y (Fin.last (k + 1)) =
        lowerRecordExpIncrement ρ lam Y k := by simp [prefixLowerRecordExpIncrements]
    rw [hfront, hlast, lowerRecordExpIncrement_apply]
    ring

private lemma map_neg_mul_log_betaMeasure {lam : ℝ} (hlam : 0 < lam) :
    (betaMeasure lam 1).map (fun u ↦ -lam * Real.log u) = expMeasure 1 := by
  have _ : IsProbabilityMeasure (betaMeasure lam 1) := isProbabilityMeasureBeta hlam one_pos
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : NullSingletonClass (betaMeasure lam 1) := ⟨fun x ↦
    (Measure.continuousAt_cdf_iff _ x).mp
      (TauCeti.Probability.continuous_cdf_betaMeasure hlam one_pos).continuousAt⟩
  have hmeas : Measurable (fun u : ℝ ↦ -lam * Real.log u) :=
    measurable_const.mul Real.measurable_log
  have _ : IsProbabilityMeasure ((betaMeasure lam 1).map (fun u ↦ -lam * Real.log u)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rw [Measure.cdf_map _ _ hmeas.aemeasurable, cdf_expMeasure_eq one_pos x, one_mul]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx]
    let c : ℝ := Real.exp (-x / lam)
    have hae : (fun u : ℝ ↦ -lam * Real.log u) ⁻¹' Set.Iic x =ᵐ[betaMeasure lam 1]
        Set.Ioi c := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure lam 1,
        (betaMeasure lam 1).ae_ne c] with u hu hne
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ioi]
      have hlog : -lam * Real.log u ≤ x ↔ Real.exp (-x / lam) ≤ u := by
        rw [← Real.le_log_iff_exp_le hu.1]
        constructor <;> intro h
        · rw [div_le_iff₀ hlam]; linarith
        · have hle : -x ≤ Real.log u * lam := (div_le_iff₀ hlam).mp h; linarith
      exact hlog.trans ⟨fun h ↦ lt_of_le_of_ne h hne.symm, le_of_lt⟩
    have hc1 : c ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) hlam.le)
    have hpow : c ^ lam = Real.exp (-x) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; field_simp [hlam.ne']
    rw [measureReal_congr hae, Measure.measureReal_Ioi_eq_one_sub_cdf,
      TauCeti.Probability.cdf_betaMeasure_one_right hlam ⟨(Real.exp_pos _).le, hc1⟩, hpow]
  · rw [ite_eq_right hx]
    have hae : (fun u : ℝ ↦ -lam * Real.log u) ⁻¹' Set.Iic x =ᵐ[betaMeasure lam 1] (∅ : Set ℝ) := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure lam 1] with u hu
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact (not_le.mp hx).trans (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hlam) (Real.log_neg hu.1
        hu.2))
    rw [measureReal_congr hae, measureReal_empty]

private lemma tsum_ofReal_betteringProb_geom' {b : ℝ} (hb_pos : 0 < b) (hb_le : b ≤ 1) :
    (∑' d : ℕ, ENNReal.ofReal (b * (1 - b) ^ d)) = 1 := by
  have h1b_nn : 0 ≤ 1 - b := sub_nonneg.mpr hb_le
  rw [show (fun d : ℕ ↦ ENNReal.ofReal (b * (1 - b) ^ d)) =
      fun d ↦ ENNReal.ofReal b * (ENNReal.ofReal (1 - b)) ^ d from funext fun d ↦ by
        rw [ENNReal.ofReal_mul hb_pos.le, ENNReal.ofReal_pow h1b_nn],
    ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  nth_rw 1 [← ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_sub _ h1b_nn, show (1 : ℝ) - (1 - b) = b by ring]
  exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hb_pos).ne' ENNReal.ofReal_ne_top

private lemma lintegral_nthLowerRecordValue_pair (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) (k : ℕ)
    {f_hist : (Fin (k + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f_hist)
    {G : ℝ → ℝ → ℝ≥0∞} (hG : Measurable (fun p : ℝ × ℝ ↦ G p.1 p.2)) :
    ∫⁻ ω, f_hist (fun i ↦ nthLowerRecordValue ω i.1) *
          G (nthLowerRecordValue ω k) (nthLowerRecordValue ω (k + 1))
        ∂hesitantChainMeasure ρ α lam =
      ∫⁻ ω, f_hist (fun i ↦ nthLowerRecordValue ω i.1) *
          ∫⁻ z, G (nthLowerRecordValue ω k) z
            ∂condPowerLawMeasure ρ lam (nthLowerRecordValue ω k)
        ∂hesitantChainMeasure ρ α lam := by
  let F : ℝ → ℕ → ℝ → ℝ≥0∞ := fun y _ z ↦ G y z
  have hF : Measurable (fun p : ℝ × ℕ × ℝ ↦ F p.1 p.2.1 p.2.2) :=
    hG.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  refine (lintegral_nthLowerRecord_step ρ hα hlam hρ k hf hF).trans (lintegral_congr_ae ?_)
  filter_upwards [ae_cdf_pos_hesitantChainMeasure ρ α lam] with ω hω
  have hcdf : 0 < cdf ρ (nthLowerRecordValue ω k) := by
    rw [nthLowerRecordValue_def]; exact hω (nthLowerRecordTime ω k)
  have htsum := tsum_ofReal_betteringProb_geom' (betteringProb_pos hα hcdf)
    (betteringProb_le_one ρ α (nthLowerRecordValue ω k))
  dsimp only [F]; rw [ENNReal.tsum_mul_right, htsum, one_mul]

private lemma condPowerLawMeasure_exp_increment (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {lam y : ℝ} (hlam : 0 < lam) (hy : 0 < cdf ρ y) (hρ : Continuous (cdf ρ))
    {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ z, B.indicator 1 (-lam * Real.log (cdf ρ z) - (-lam * Real.log (cdf ρ y)))
        ∂condPowerLawMeasure ρ lam y =
      expMeasure 1 B := by
  let h : ℝ → ℝ := fun w ↦ -lam * Real.log w - (-lam * Real.log (cdf ρ y))
  have hh_meas : Measurable h := (measurable_const.mul Real.measurable_log).sub measurable_const
  have hind_meas : Measurable (fun w : ℝ ↦ B.indicator (1 : ℝ → ℝ≥0∞) (h w)) :=
    (measurable_one.indicator hB).comp hh_meas
  have hmap1 :
      ∫⁻ z, B.indicator (1 : ℝ → ℝ≥0∞) (-lam * Real.log (cdf ρ z) - (-lam * Real.log (cdf ρ y)))
          ∂condPowerLawMeasure ρ lam y =
        ∫⁻ w, B.indicator 1 (h w) ∂((condPowerLawMeasure ρ lam y).map (cdf ρ)) :=
    (lintegral_map hind_meas (monotone_cdf ρ).measurable).symm
  have hmap2 :
      ∫⁻ w, B.indicator (1 : ℝ → ℝ≥0∞) (h w) ∂((betaMeasure lam 1).map (fun u ↦ cdf ρ y * u)) =
        ∫⁻ u, B.indicator 1 (h (cdf ρ y * u)) ∂betaMeasure lam 1 :=
    lintegral_map hind_meas (measurable_const_mul (cdf ρ y))
  have hae : (fun u : ℝ ↦ B.indicator (1 : ℝ → ℝ≥0∞) (h (cdf ρ y * u))) =ᵐ[betaMeasure lam 1]
      fun u ↦ B.indicator 1 (-lam * Real.log u) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure lam 1] with u hu
    have hlog : h (cdf ρ y * u) = -lam * Real.log u := by
      dsimp only [h]; rw [Real.log_mul hy.ne' hu.1.ne']; ring
    rw [hlog]
  have hmap3 :
      ∫⁻ u, B.indicator (1 : ℝ → ℝ≥0∞) (-lam * Real.log u) ∂betaMeasure lam 1 =
        ∫⁻ x, B.indicator 1 x ∂((betaMeasure lam 1).map (fun u ↦ -lam * Real.log u)) :=
    (lintegral_map (measurable_one.indicator hB) (measurable_const.mul Real.measurable_log)).symm
  rw [hmap1, map_cdf_condPowerLawMeasure ρ hlam hy hρ, hmap2, lintegral_congr_ae hae, hmap3,
    map_neg_mul_log_betaMeasure hlam, lintegral_indicator_one hB]

private lemma prefixLowerRecordExpIncrements_indep_next (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) (k : ℕ)
    {S : Set (Fin (k + 1) → ℝ)} (hS : MeasurableSet S) {B : Set ℝ} (hB : MeasurableSet B) :
    (hesitantChainMeasure ρ α lam)
        {ω | prefixLowerRecordExpIncrements ρ lam k ω ∈ S ∧
          lowerRecordExpIncrement ρ lam ω k ∈ B} =
      (hesitantChainMeasure ρ α lam) {ω | prefixLowerRecordExpIncrements ρ lam k ω ∈ S} *
        expMeasure 1 B := by
  classical
  let P := hesitantChainMeasure ρ α lam
  let U := prefixLowerRecordExpIncrements ρ lam k
  let V : (ℕ → ℝ) → ℝ := fun ω ↦ lowerRecordExpIncrement ρ lam ω k
  have hU_meas : Measurable U := measurable_prefixLowerRecordExpIncrements ρ lam k
  have hV_meas : Measurable V := measurable_lowerRecordExpIncrement ρ lam k
  let φ : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := fun x i ↦
    if i.1 = 0 then -lam * Real.log (cdf ρ (x i))
    else -lam * Real.log (cdf ρ (x i)) - -lam * Real.log (cdf ρ (x ⟨i.1 - 1, by omega⟩))
  have hφ_meas : Measurable φ := by
    refine measurable_pi_iff.mpr fun i ↦ ?_; dsimp only [φ]; split_ifs
    · exact measurable_const.mul
        (Real.measurable_log.comp ((monotone_cdf ρ).measurable.comp (measurable_pi_apply i)))
    · exact (measurable_const.mul (Real.measurable_log.comp
        ((monotone_cdf ρ).measurable.comp (measurable_pi_apply i)))).sub
        (measurable_const.mul (Real.measurable_log.comp
          ((monotone_cdf ρ).measurable.comp (measurable_pi_apply _))))
  have hU_eq : ∀ ω, U ω = φ (fun i : Fin (k + 1) ↦ nthLowerRecordValue ω i.1) := fun ω ↦ by
    funext i; dsimp only [U, prefixLowerRecordExpIncrements, φ]; split_ifs with h0
    · rw [lowerRecordExp_apply, h0]
    · simp [lowerRecordExpIncrement_apply, lowerRecordExp_apply, show i.1 - 1 + 1 = i.1 by omega]
  let f_hist : (Fin (k + 1) → ℝ) → ℝ≥0∞ := fun x ↦ S.indicator 1 (φ x)
  have hf_meas : Measurable f_hist := (measurable_one.indicator hS).comp hφ_meas
  let G : ℝ → ℝ → ℝ≥0∞ := fun y z ↦
    B.indicator 1 (-lam * Real.log (cdf ρ z) - (-lam * Real.log (cdf ρ y)))
  have hG_meas : Measurable (fun p : ℝ × ℝ ↦ G p.1 p.2) :=
    (measurable_one.indicator hB).comp
      ((measurable_const.mul (Real.measurable_log.comp
        ((monotone_cdf ρ).measurable.comp measurable_snd))).sub
        (measurable_const.mul (Real.measurable_log.comp
          ((monotone_cdf ρ).measurable.comp measurable_fst))))
  have hset_meas : MeasurableSet {ω | U ω ∈ S ∧ V ω ∈ B} :=
    (hS.preimage hU_meas).inter (hB.preimage hV_meas)
  have hlhs_eq :
      P {ω | U ω ∈ S ∧ V ω ∈ B} =
        ∫⁻ ω, f_hist (fun i ↦ nthLowerRecordValue ω i.1) *
          G (nthLowerRecordValue ω k) (nthLowerRecordValue ω (k + 1)) ∂P := by
    rw [← lintegral_indicator_one hset_meas]
    refine lintegral_congr fun ω ↦ ?_
    have hV_eq : V ω = -lam * Real.log (cdf ρ (nthLowerRecordValue ω (k + 1))) -
        (-lam * Real.log (cdf ρ (nthLowerRecordValue ω k))) := rfl
    simp only [f_hist, G, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, ← hU_eq ω, ← hV_eq]
    by_cases h1 : U ω ∈ S <;> by_cases h2 : V ω ∈ B <;> simp [h1, h2]
  have hrhs_ae :
      (fun ω ↦ f_hist (fun i ↦ nthLowerRecordValue ω i.1) *
          ∫⁻ z, G (nthLowerRecordValue ω k) z
            ∂condPowerLawMeasure ρ lam (nthLowerRecordValue ω k)) =ᵐ[P]
        fun ω ↦ S.indicator 1 (U ω) * expMeasure 1 B := by
    filter_upwards [ae_cdf_pos_hesitantChainMeasure ρ α lam] with ω hω
    have hcdf : 0 < cdf ρ (nthLowerRecordValue ω k) := by
      rw [nthLowerRecordValue_def]; exact hω (nthLowerRecordTime ω k)
    dsimp only [f_hist, G]; rw [condPowerLawMeasure_exp_increment ρ hlam hcdf hρ hB, hU_eq ω]
  rw [hlhs_eq, lintegral_nthLowerRecordValue_pair ρ hα hlam hρ k hf_meas hG_meas,
    lintegral_congr_ae hrhs_ae,
    show (∫⁻ a, S.indicator 1 (U a) * expMeasure 1 B ∂P) =
        (∫⁻ ω, S.indicator (1 : (Fin (k + 1) → ℝ) → ℝ≥0∞) (U ω) ∂P) * expMeasure 1 B from
      lintegral_mul_const _ ((measurable_one.indicator hS).comp hU_meas),
    ← lintegral_map (measurable_one.indicator hS) hU_meas, lintegral_indicator_one hS,
    Measure.map_apply hU_meas hS]
  rfl

/-- **Independent standard-exponential increments of HASPLID lower records**: for a probability
measure `ρ` with continuous CDF, `0 ≤ α`, `0 < lam`, and any `k : ℕ`, the initial transformed
record `lowerRecordExp ρ lam ω 0` and the first `k` increments
`lowerRecordExpIncrement ρ lam ω 0, ..., lowerRecordExpIncrement ρ lam ω (k - 1)` have joint law
`Measure.pi fun _ : Fin (k + 1) ↦ expMeasure 1` under `hesitantChainMeasure ρ α lam`. -/
theorem hasLaw_prefixLowerRecordExpIncrements (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) (k : ℕ) :
    HasLaw
      (fun ω (i : Fin (k + 1)) ↦
        if i.1 = 0 then lowerRecordExp ρ lam ω 0
        else lowerRecordExpIncrement ρ lam ω (i.1 - 1))
      (Measure.pi fun _ : Fin (k + 1) ↦ expMeasure 1) (hesitantChainMeasure ρ α lam) := by
  let P := hesitantChainMeasure ρ α lam
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_hesitantChainMeasure ρ α hlam
  change HasLaw (prefixLowerRecordExpIncrements ρ lam k)
    (Measure.pi fun _ : Fin (k + 1) ↦ expMeasure 1) P
  induction k with
  | zero =>
    refine ⟨(measurable_prefixLowerRecordExpIncrements ρ lam 0).aemeasurable, ?_⟩
    let e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
    have hcomp : prefixLowerRecordExpIncrements ρ lam 0 =
        e ∘ (fun u ↦ -lam * Real.log u) ∘ cdf ρ ∘ (fun ω ↦ nthLowerRecordValue ω 0) := by
      funext ω i; simp [prefixLowerRecordExpIncrements, e]
    have hf1 : Measurable (fun u : ℝ ↦ -lam * Real.log u) :=
      measurable_const.mul Real.measurable_log
    rw [hcomp, ← Measure.map_map e.measurable (hf1.comp ((monotone_cdf ρ).measurable.comp
        (measurable_nthLowerRecordValue 0))),
      ← Measure.map_map hf1 ((monotone_cdf ρ).measurable.comp (measurable_nthLowerRecordValue 0)),
      ← Measure.map_map (monotone_cdf ρ).measurable (measurable_nthLowerRecordValue 0),
      (hasLaw_nthLowerRecordValue_zero ρ α hlam).map_eq,
      map_cdf_powerLawMeasure ρ hlam hρ, map_neg_mul_log_betaMeasure hlam]
    exact (measurePreserving_funUnique (expMeasure 1) (Fin 1)).symm.map_eq
  | succ k ih =>
    let U := prefixLowerRecordExpIncrements ρ lam k
    let V : (ℕ → ℝ) → ℝ := fun ω ↦ lowerRecordExpIncrement ρ lam ω k
    have hU_meas : Measurable U := measurable_prefixLowerRecordExpIncrements ρ lam k
    have hV_meas : Measurable V := measurable_lowerRecordExpIncrement ρ lam k
    have hpair : P.map (fun ω ↦ (V ω, U ω)) =
        (expMeasure 1).prod (Measure.pi fun _ : Fin (k + 1) ↦ expMeasure 1) := by
      refine (Measure.prod_eq fun B S hB hS ↦ ?_).symm
      rw [Measure.map_apply (hV_meas.prodMk hU_meas) (hB.prod hS),
        show (fun ω ↦ (V ω, U ω)) ⁻¹' (B ×ˢ S) = {ω | U ω ∈ S ∧ V ω ∈ B} from
          by ext ω; simp [and_comm],
        prefixLowerRecordExpIncrements_indep_next ρ hα hlam hρ k hS hB]
      change P (U ⁻¹' S) * expMeasure 1 B = _
      rw [← Measure.map_apply hU_meas hS, ih.map_eq, mul_comm]
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))).symm
    have hcomp : prefixLowerRecordExpIncrements ρ lam (k + 1) = e ∘ (fun ω ↦ (V ω, U ω)) := by
      funext ω i; simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      refine Fin.lastCases (by simp [prefixLowerRecordExpIncrements, V]) (fun j ↦ ?_) i
      dsimp only [Fin.insertNthEquiv, Equiv.coe_fn_mk]
      rw [← Fin.succAbove_last, Fin.insertNth_apply_succAbove]
      simp [prefixLowerRecordExpIncrements, U]
    refine ⟨(measurable_prefixLowerRecordExpIncrements ρ lam (k + 1)).aemeasurable, ?_⟩
    rw [hcomp, ← Measure.map_map e.measurable (hV_meas.prodMk hU_meas), hpair,
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 2) ↦ expMeasure 1)
        (Fin.last (k + 1))).symm.map_eq]

/-- The initial exponentially transformed lower record value `lowerRecordExp ρ lam · 0` has law
`expMeasure 1` under `hesitantChainMeasure ρ α lam`. -/
theorem hasLaw_lowerRecordExp_zero (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) :
    HasLaw (fun ω ↦ lowerRecordExp ρ lam ω 0) (expMeasure 1) (hesitantChainMeasure ρ α lam) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure (hesitantChainMeasure ρ α lam) :=
    isProbabilityMeasure_hesitantChainMeasure ρ α hlam
  refine ⟨(measurable_lowerRecordExp ρ lam 0).aemeasurable, ?_⟩
  have hf1 : Measurable (fun u : ℝ ↦ -lam * Real.log u) :=
    measurable_const.mul Real.measurable_log
  have hcomp : (fun ω ↦ lowerRecordExp ρ lam ω 0) =
      (fun u ↦ -lam * Real.log u) ∘ cdf ρ ∘ (fun ω ↦ nthLowerRecordValue ω 0) := rfl
  rw [hcomp,
    ← Measure.map_map hf1 ((monotone_cdf ρ).measurable.comp (measurable_nthLowerRecordValue 0)),
    ← Measure.map_map (monotone_cdf ρ).measurable (measurable_nthLowerRecordValue 0),
    (hasLaw_nthLowerRecordValue_zero ρ α hlam).map_eq,
    map_cdf_powerLawMeasure ρ hlam hρ, map_neg_mul_log_betaMeasure hlam]

/-- Every exponentially transformed lower-record increment `lowerRecordExpIncrement ρ lam · k` has
law `expMeasure 1` under `hesitantChainMeasure ρ α lam`. -/
theorem hasLaw_lowerRecordExpIncrement (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) (k : ℕ) :
    HasLaw (fun ω ↦ lowerRecordExpIncrement ρ lam ω k) (expMeasure 1)
      (hesitantChainMeasure ρ α lam) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hpref := hasLaw_prefixLowerRecordExpIncrements ρ hα hlam hρ (k + 1)
  simpa using (measurePreserving_eval (fun _ : Fin (k + 2) ↦ expMeasure 1)
    (Fin.last (k + 1))).fun_comp_hasLaw hpref

/-- **Mutual independence of exponentially transformed HASPLID lower-record increments**: the
initial transformed record `lowerRecordExp ρ lam · 0` and all increments
`lowerRecordExpIncrement ρ lam · (i - 1)` (`i ≥ 1`) are mutually independent `expMeasure 1`
random variables under `hesitantChainMeasure ρ α lam`. -/
theorem iIndepFun_lowerRecordExpIncrements (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) :
    iIndepFun
      (fun (i : ℕ) ω ↦
        if i = 0 then lowerRecordExp ρ lam ω 0
        else lowerRecordExpIncrement ρ lam ω (i - 1))
      (hesitantChainMeasure ρ α lam) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure (hesitantChainMeasure ρ α lam) :=
    isProbabilityMeasure_hesitantChainMeasure ρ α hlam
  refine iIndepFun_iff_finset.mpr fun s ↦ ?_
  let k : ℕ := s.sup id
  have hpref := hasLaw_prefixLowerRecordExpIncrements ρ hα hlam hρ k
  have hmarg (i : Fin (k + 1)) :
      HasLaw (fun ω ↦ if i.1 = 0 then lowerRecordExp ρ lam ω 0
        else lowerRecordExpIncrement ρ lam ω (i.1 - 1)) (expMeasure 1)
        (hesitantChainMeasure ρ α lam) :=
    (measurePreserving_eval (fun _ : Fin (k + 1) ↦ expMeasure 1) i).fun_comp_hasLaw hpref
  have hindFin : iIndepFun (fun (i : Fin (k + 1)) ω ↦
      if i.1 = 0 then lowerRecordExp ρ lam ω 0
      else lowerRecordExpIncrement ρ lam ω (i.1 - 1)) (hesitantChainMeasure ρ α lam) :=
    (iIndepFun_iff_hasLaw_pi_pi hmarg).mpr hpref
  let emb : s → Fin (k + 1) := fun i ↦ ⟨i.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩
  exact hindFin.precomp (g := emb) fun a b hab ↦ Subtype.ext (congrArg Fin.val hab)

/-- **Gamma law of the `k`-th exponentially transformed HASPLID lower record**:
`lowerRecordExp ρ lam · k` has law `gammaMeasure (k + 1) 1` under
`hesitantChainMeasure ρ α lam`. -/
theorem hasLaw_lowerRecordExp (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) (k : ℕ) :
    HasLaw (fun ω ↦ lowerRecordExp ρ lam ω k) (gammaMeasure (k + 1) 1)
      (hesitantChainMeasure ρ α lam) := by
  have hpref := hasLaw_prefixLowerRecordExpIncrements ρ hα hlam hρ k
  have hsum_meas : Measurable (fun z : Fin (k + 1) → ℝ ↦ ∑ i : Fin (k + 1), z i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have hpush := (hasLaw_map hsum_meas.aemeasurable).comp hpref
  rw [map_sum_pi_expMeasure_eq_gammaMeasure (Nat.succ_pos k) one_pos, Nat.cast_succ] at hpush
  exact hpush.congr (Filter.Eventually.of_forall fun ω ↦
    (sum_prefixLowerRecordExpIncrements ρ lam ω k).symm)

end ExpTransformAndGamma

/-! ### 2. Proposition 3: Regularized Gamma Survival and CDF of Record Values -/

section Proposition3

/-- For `0 ≤ α`, `0 < lam`, and continuous `cdf ρ`, the marginal law of `nthLowerRecordValue · k`
under `hesitantChainMeasure ρ α lam` is absolutely continuous with respect to `ρ`. -/
theorem absolutelyContinuous_map_nthLowerRecordValue (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) (k : ℕ) :
    (hesitantChainMeasure ρ α lam).map (fun ω ↦ nthLowerRecordValue ω k) ≪ ρ := by
  induction k with
  | zero =>
    rw [(hasLaw_nthLowerRecordValue_zero ρ α hlam).map_eq, powerLawMeasure_eq_withDensity ρ hlam hρ]
    exact withDensity_absolutelyContinuous _ _
  | succ k _ =>
    refine Measure.AbsolutelyContinuous.mk fun s hs hsρ ↦ ?_
    rw [Measure.map_apply (measurable_nthLowerRecordValue (k + 1)) hs]
    have hstep := lintegral_nthLowerRecordValue_succ ρ hα hlam hρ k
      (f_hist := fun _ ↦ (1 : ℝ≥0∞)) measurable_const (measurable_one.indicator hs)
    simp only [one_mul, lintegral_indicator_one hs] at hstep
    rw [← lintegral_indicator_one (hs.preimage (measurable_nthLowerRecordValue (k + 1))),
      show ((fun Y ↦ nthLowerRecordValue Y (k + 1)) ⁻¹' s).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) =
        fun ω ↦ s.indicator 1 (nthLowerRecordValue ω (k + 1)) from funext fun _ ↦ rfl,
      hstep]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [ae_cdf_pos_hesitantChainMeasure ρ α lam] with ω hω
    have hcdf : 0 < cdf ρ (nthLowerRecordValue ω k) := by
      rw [nthLowerRecordValue_def]; exact hω (nthLowerRecordTime ω k)
    rw [hesitantJumpKernel_apply ρ hlam hcdf, condPowerLawMeasure_eq_withDensity ρ hlam hcdf hρ]
    exact withDensity_absolutelyContinuous _ _
      (nonpos_iff_eq_zero.mp ((Measure.restrict_le_self s).trans_eq hsρ))

private lemma ae_gt_nthLowerRecordValue_iff_cdf_lt (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) (k : ℕ) (y : ℝ) :
    ∀ᵐ ω ∂hesitantChainMeasure ρ α lam,
      y < nthLowerRecordValue ω k ↔ cdf ρ y < cdf ρ (nthLowerRecordValue ω k) := by
  let S : Set ℝ := {z : ℝ | y < z ∧ cdf ρ y = cdf ρ z}
  have hS : MeasurableSet S :=
    measurableSet_Ioi.inter (measurableSet_eq_fun measurable_const (monotone_cdf ρ).measurable)
  have hnull_map : ((hesitantChainMeasure ρ α lam).map (fun ω ↦ nthLowerRecordValue ω k)) S = 0 :=
    absolutelyContinuous_map_nthLowerRecordValue ρ hα hlam hρ k
      (Measure.measure_plateau_eq_zero (ν := ρ) (y := y))
  have hae_not : ∀ᵐ ω ∂hesitantChainMeasure ρ α lam,
      ¬ (y < nthLowerRecordValue ω k ∧ cdf ρ y = cdf ρ (nthLowerRecordValue ω k)) := by
    rw [ae_iff, show {a : ℕ → ℝ | ¬¬(y < nthLowerRecordValue a k ∧
        cdf ρ y = cdf ρ (nthLowerRecordValue a k))} =
        (fun ω ↦ nthLowerRecordValue ω k) ⁻¹' S from by ext; simp [S],
      ← Measure.map_apply (measurable_nthLowerRecordValue k) hS]
    exact hnull_map
  filter_upwards [hae_not] with ω hω
  exact ⟨fun hlt ↦ lt_of_le_of_ne (monotone_cdf ρ hlt.le) fun heq ↦ hω ⟨hlt, heq⟩,
    fun hcdf ↦ by_contra fun hle ↦ not_lt_of_ge (monotone_cdf ρ (not_lt.mp hle)) hcdf⟩

/-- **Proposition 3 (Zabinsky–Bulger–Khompatraporn 2010)**: for `0 ≤ α`, `0 < lam`, continuous
`cdf ρ`, and `0 < cdf ρ y`, the survival probability
`(hesitantChainMeasure ρ α lam).real {ω | y < nthLowerRecordValue ω k}` equals the regularized
lower incomplete Gamma probability `TauCeti.regularizedGamma (k + 1) (-lam * Real.log (cdf ρ y))`.
-/
theorem probReal_gt_nthLowerRecordValue_eq (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) (k : ℕ)
    {y : ℝ} (hy : 0 < cdf ρ y) :
    (hesitantChainMeasure ρ α lam).real {ω | y < nthLowerRecordValue ω k} =
      TauCeti.regularizedGamma (k + 1) (-lam * Real.log (cdf ρ y)) := by
  let P := hesitantChainMeasure ρ α lam
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_hesitantChainMeasure ρ α hlam
  let x : ℝ := -lam * Real.log (cdf ρ y)
  have hlaw := hasLaw_lowerRecordExp ρ hα hlam hρ k
  have hne : P {ω | lowerRecordExp ρ lam ω k = x} = 0 := by
    rw [hlaw.measure_eq (p := fun t : ℝ ↦ t = x) (measurableSet_singleton x)]
    exact measure_singleton x
  have hae_ne : ∀ᵐ ω ∂P, lowerRecordExp ρ lam ω k ≠ x := ae_iff.mpr (by simpa using hne)
  have hae_set : {ω | y < nthLowerRecordValue ω k} =ᵐ[P] {ω | lowerRecordExp ρ lam ω k ≤ x} := by
    filter_upwards [ae_gt_nthLowerRecordValue_iff_cdf_lt ρ hα hlam hρ k y,
      ae_cdf_pos_hesitantChainMeasure ρ α lam, hae_ne] with ω hiff hpos hne_ω
    have hlog : cdf ρ y < cdf ρ (nthLowerRecordValue ω k) ↔ lowerRecordExp ρ lam ω k < x := by
      have hpos_k : 0 < cdf ρ (nthLowerRecordValue ω k) := by
        rw [nthLowerRecordValue_def]; exact hpos (nthLowerRecordTime ω k)
      rw [← Real.log_lt_log_iff hy hpos_k, lowerRecordExp_apply]
      exact ⟨fun h ↦ mul_lt_mul_of_neg_left h (neg_lt_zero.mpr hlam), fun h ↦ by nlinarith⟩
    exact hiff.trans (hlog.trans ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hne_ω⟩)
  rw [measureReal_congr hae_set,
    TauCeti.Probability.measureReal_le_of_hasLaw_gammaMeasure
      (by positivity : (0 : ℝ) < (k : ℝ) + 1) one_pos hlaw x,
    one_mul]

/-- **Proposition 3 (Erlang tail form)**: for `0 ≤ α`, `0 < lam`, continuous `cdf ρ`, and
`0 < cdf ρ y`, `(hesitantChainMeasure ρ α lam).real {ω | y < nthLowerRecordValue ω k}` equals
`1 - (cdf ρ y) ^ lam * ∑ s ∈ Finset.range (k + 1), (-lam * Real.log (cdf ρ y)) ^ s / s!`. -/
theorem probReal_gt_nthLowerRecordValue_eq_sum (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) (k : ℕ)
    {y : ℝ} (hy : 0 < cdf ρ y) :
    (hesitantChainMeasure ρ α lam).real {ω | y < nthLowerRecordValue ω k} =
      1 - (cdf ρ y) ^ lam *
        ∑ s ∈ Finset.range (k + 1), (-lam * Real.log (cdf ρ y)) ^ s / (s.factorial : ℝ) := by
  have hx : 0 ≤ -lam * Real.log (cdf ρ y) :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hlam.le)
      (Real.log_nonpos hy.le (cdf_le_one ρ y))
  have hexp : Real.exp (-(-lam * Real.log (cdf ρ y))) = (cdf ρ y) ^ lam := by
    rw [show -(-lam * Real.log (cdf ρ y)) = Real.log (cdf ρ y) * lam by ring,
      ← Real.rpow_def_of_pos hy]
  rw [probReal_gt_nthLowerRecordValue_eq ρ hα hlam hρ k hy, ← Nat.cast_succ,
    TauCeti.regularizedGamma_natCast (Nat.succ_ne_zero k) hx, hexp]

/-- At the boundary `cdf ρ y = 0`, `y < nthLowerRecordValue ω k` holds with probability `1`. -/
theorem probReal_gt_nthLowerRecordValue_of_cdf_eq_zero (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) {y : ℝ} (hy : cdf ρ y = 0) :
    (hesitantChainMeasure ρ α lam).real {ω | y < nthLowerRecordValue ω k} = 1 := by
  have _ : IsProbabilityMeasure (hesitantChainMeasure ρ α lam) :=
    isProbabilityMeasure_hesitantChainMeasure ρ α hlam
  have hae : {ω | y < nthLowerRecordValue ω k} =ᵐ[hesitantChainMeasure ρ α lam] Set.univ := by
    filter_upwards [ae_cdf_pos_hesitantChainMeasure ρ α lam] with ω hω
    refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
    have hcdf : cdf ρ y < cdf ρ (nthLowerRecordValue ω k) := by
      rw [hy, nthLowerRecordValue_def]; exact hω (nthLowerRecordTime ω k)
    by_contra hle; exact not_lt_of_ge (monotone_cdf ρ (not_lt.mp hle)) hcdf
  rw [measureReal_congr hae, probReal_univ]

/-- Closed-form CDF of the `k`-th strict lower record value under `hesitantChainMeasure ρ α lam`.
-/
theorem cdf_map_nthLowerRecordValue_eq (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) (k : ℕ) (y : ℝ) :
    cdf ((hesitantChainMeasure ρ α lam).map (fun ω ↦ nthLowerRecordValue ω k)) y =
      if 0 < cdf ρ y then
        Real.regularizedUpperGamma (k + 1) (-lam * Real.log (cdf ρ y))
      else 0 := by
  have _ : IsProbabilityMeasure (hesitantChainMeasure ρ α lam) :=
    isProbabilityMeasure_hesitantChainMeasure ρ α hlam
  have _ : IsProbabilityMeasure
      ((hesitantChainMeasure ρ α lam).map (fun ω ↦ nthLowerRecordValue ω k)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_nthLowerRecordValue k).aemeasurable).mpr
      inferInstance
  have hcdf_eq :
      cdf ((hesitantChainMeasure ρ α lam).map (fun ω ↦ nthLowerRecordValue ω k)) y =
        1 - (hesitantChainMeasure ρ α lam).real {ω | y < nthLowerRecordValue ω k} := by
    have h1 := Measure.measureReal_Ioi_eq_one_sub_cdf
      ((hesitantChainMeasure ρ α lam).map (fun ω ↦ nthLowerRecordValue ω k)) y
    rw [map_measureReal_apply (measurable_nthLowerRecordValue k) measurableSet_Ioi] at h1
    change (hesitantChainMeasure ρ α lam).real {ω | y < nthLowerRecordValue ω k} =
      1 - cdf ((hesitantChainMeasure ρ α lam).map (fun ω ↦ nthLowerRecordValue ω k)) y at h1
    linarith
  rw [hcdf_eq]
  by_cases hy : 0 < cdf ρ y
  · rw [ite_eq_left hy, probReal_gt_nthLowerRecordValue_eq ρ hα hlam hρ k hy,
      Real.regularizedUpperGamma_eq_one_sub (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  · rw [ite_eq_right hy, probReal_gt_nthLowerRecordValue_of_cdf_eq_zero ρ α hlam k
      (le_antisymm (not_lt.mp hy) (cdf_nonneg ρ y)), sub_self]

/-- When `cdf ρ` is continuous, the law of `nthLowerRecordValue · k` has a continuous CDF. -/
theorem continuous_cdf_map_nthLowerRecordValue (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) (k : ℕ) :
    Continuous (cdf ((hesitantChainMeasure ρ α lam).map (fun ω ↦ nthLowerRecordValue ω k))) := by
  have _ : IsProbabilityMeasure (hesitantChainMeasure ρ α lam) :=
    isProbabilityMeasure_hesitantChainMeasure ρ α hlam
  have _ : IsProbabilityMeasure
      ((hesitantChainMeasure ρ α lam).map (fun ω ↦ nthLowerRecordValue ω k)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_nthLowerRecordValue k).aemeasurable).mpr
      inferInstance
  have _ : NullSingletonClass ρ :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff ρ x).mp hρ.continuousAt⟩
  have _ : NullSingletonClass
      ((hesitantChainMeasure ρ α lam).map (fun ω ↦ nthLowerRecordValue ω k)) :=
    ⟨fun x ↦ absolutelyContinuous_map_nthLowerRecordValue ρ hα hlam hρ k (measure_singleton x)⟩
  exact Measure.continuous_cdf_of_noAtoms _

end Proposition3

/-! ### 3. Proposition 2: Poisson Record Count Above `y` -/

section Proposition2

/-- `lowerRecordCountAbove · y` is measurable on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_lowerRecordCountAbove (y : ℝ) :
    Measurable (fun Y : ℕ → ℝ ↦ lowerRecordCountAbove Y y) := by
  classical
  refine measurable_to_countable' fun m ↦ ?_
  have hpos_meas (n : ℕ) (hn : 1 ≤ n) :
      MeasurableSet {Y : ℕ → ℝ | lowerRecordCountAbove Y y = n} := by
    have heq : {Y : ℕ → ℝ | lowerRecordCountAbove Y y = n} =
        ⋃ F ∈ {F : Finset ℕ | F.card = n},
          ⋂ k : ℕ, if k ∈ F then {Y : ℕ → ℝ | y < nthLowerRecordValue Y k}
            else {Y : ℕ → ℝ | nthLowerRecordValue Y k ≤ y} := by
      ext Y; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop]
      constructor
      · intro hcard
        rw [lowerRecordCountAbove_def] at hcard
        have hfin : {k : ℕ | y < nthLowerRecordValue Y k}.Finite :=
          Set.finite_of_ncard_ne_zero (hcard ▸ Nat.ne_of_gt hn)
        refine ⟨hfin.toFinset, ?_, fun k ↦ ?_⟩
        · rwa [← Set.ncard_coe_finset, hfin.coe_toFinset]
        · by_cases hk : k ∈ hfin.toFinset
          · simp only [hk, ↓reduceIte, Set.mem_ofPred_eq]; exact hfin.mem_toFinset.mp hk
          · simp only [hk, ↓reduceIte, Set.mem_ofPred_eq]
            exact not_lt.mp (by simpa [Set.Finite.mem_toFinset] using hk)
      · rintro ⟨F, hF, hk⟩
        have hset : {k : ℕ | y < nthLowerRecordValue Y k} = (F : Set ℕ) := by
          ext k; by_cases hmem : k ∈ F
          · exact ⟨fun _ ↦ hmem, fun _ ↦ by simpa [hmem] using hk k⟩
          · exact ⟨fun hlt ↦ False.elim (not_lt_of_ge (by simpa [hmem] using hk k) hlt),
              fun h ↦ False.elim (hmem h)⟩
        rw [lowerRecordCountAbove_def, hset, Set.ncard_coe_finset, hF]
    rw [heq]
    refine MeasurableSet.biUnion (Set.to_countable _) fun F _ ↦ MeasurableSet.iInter fun k ↦ ?_
    split_ifs
    · exact measurableSet_lt measurable_const (measurable_nthLowerRecordValue k)
    · exact measurableSet_le (measurable_nthLowerRecordValue k) measurable_const
  by_cases hm : m = 0
  · subst hm
    rw [show (fun Y : ℕ → ℝ ↦ lowerRecordCountAbove Y y) ⁻¹' {0} =
        (⋃ n : ℕ, ⋃ (_ : 1 ≤ n), {Y : ℕ → ℝ | lowerRecordCountAbove Y y = n})ᶜ from by
      ext Y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        exists_prop, not_exists, not_and]
      exact ⟨fun h0 n hn hne ↦ absurd (h0 ▸ hne.symm) (Nat.ne_of_gt hn),
        fun h ↦ by_contra fun hne ↦ h _ (Nat.pos_of_ne_zero hne) rfl⟩]
    exact MeasurableSet.compl (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun hn ↦
      hpos_meas n hn)
  · exact hpos_meas m (Nat.pos_of_ne_zero hm)

/-- For `0 < cdf ρ y`, almost every HASPLID trajectory visits `y` from above at most finitely
many times along its strict lower records. -/
theorem ae_finite_setOf_gt_nthLowerRecordValue (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hρ : Continuous (cdf ρ))
    {y : ℝ} (hy : 0 < cdf ρ y) :
    ∀ᵐ ω ∂hesitantChainMeasure ρ α lam, {k : ℕ | y < nthLowerRecordValue ω k}.Finite := by
  let P := hesitantChainMeasure ρ α lam
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_hesitantChainMeasure ρ α hlam
  let r : ℝ≥0 := ⟨-lam * Real.log (cdf ρ y),
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hlam.le)
      (Real.log_nonpos hy.le (cdf_le_one ρ y))⟩
  have htend_po : Tendsto (fun m : ℕ ↦ Po(r) {j : ℕ | m < j}) atTop (𝓝 0) := by
    have hinter : (⋂ m : ℕ, {j : ℕ | m < j}) = ∅ := by
      ext j; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_forall, not_lt]; exact ⟨j, le_rfl⟩
    simpa only [Function.comp_def, hinter, measure_empty] using tendsto_measure_iInter_atTop
      (μ := Po(r)) (s := fun m : ℕ ↦ {j : ℕ | m < j})
      (fun _ ↦ MeasurableSet.of_discrete.nullMeasurableSet)
      (fun _ _ hmn _ hj ↦ Nat.lt_of_le_of_lt hmn hj) ⟨0, measure_ne_top _ _⟩
  have htend_P : Tendsto (fun m : ℕ ↦ P.real {ω | y < nthLowerRecordValue ω m}) atTop (𝓝 0) := by
    have htend_real : Tendsto (fun m : ℕ ↦ Po(r).real {j : ℕ | m < j}) atTop (𝓝 0) := by
      simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_po
    refine htend_real.congr fun m ↦ ?_
    rw [TauCeti.Probability.poissonMeasure_tail_eq_regularizedGamma r m,
      probReal_gt_nthLowerRecordValue_eq ρ hα hlam hρ m hy]
    rfl
  let E : Set (ℕ → ℝ) := ⋂ m : ℕ, {ω | y < nthLowerRecordValue ω m}
  have hE_null : P E = 0 := (measureReal_eq_zero_iff (measure_ne_top P E)).mp (le_antisymm
    (ge_of_tendsto htend_P (Eventually.of_forall fun m ↦
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.iInter_subset _ m))))
    measureReal_nonneg)
  have hae_ex : ∀ᵐ ω ∂P, ∃ m : ℕ, nthLowerRecordValue ω m ≤ y := by
    have hnot : ∀ᵐ ω ∂P, ω ∉ E := by
      rw [ae_iff, show {a | ¬a ∉ E} = E from by ext; simp]; exact hE_null
    filter_upwards [hnot] with ω hω
    simpa only [E, Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_lt] using hω
  filter_upwards [hae_ex, ae_strictAnti_nthLowerRecordValue_hesitantChainMeasure ρ hα hlam hρ]
    with ω ⟨m, hm⟩ hanti
  refine (Set.finite_Iio m).subset fun k hk ↦ ?_
  by_contra hkge
  exact not_lt_of_ge ((hanti.antitone (not_lt.mp hkge)).trans hm) hk

/-- Duality between `lowerRecordCountAbove` and `nthLowerRecordValue`: for `0 < cdf ρ y`, almost
everywhere under `hesitantChainMeasure ρ α lam`, `k + 1 ≤ lowerRecordCountAbove ω y` holds if and
only if `y < nthLowerRecordValue ω k`. -/
theorem ae_le_lowerRecordCountAbove_iff_gt_nthLowerRecordValue (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam)
    (hρ : Continuous (cdf ρ)) {y : ℝ} (hy : 0 < cdf ρ y) :
    ∀ᵐ ω ∂hesitantChainMeasure ρ α lam,
      ∀ k : ℕ, k + 1 ≤ lowerRecordCountAbove ω y ↔ y < nthLowerRecordValue ω k := by
  filter_upwards [ae_strictAnti_nthLowerRecordValue_hesitantChainMeasure ρ hα hlam hρ,
    ae_finite_setOf_gt_nthLowerRecordValue ρ hα hlam hρ hy] with ω hanti hfin k
  rw [lowerRecordCountAbove_def]
  let S : Set ℕ := {j : ℕ | y < nthLowerRecordValue ω j}
  change k + 1 ≤ S.ncard ↔ k ∈ S
  constructor
  · intro hle; by_contra hnot
    have hsub : S ⊆ Set.Iio k := fun j hj ↦ by
      by_contra hjge; exact hnot (lt_of_lt_of_le hj (hanti.antitone (not_lt.mp hjge)))
    have hcard := Set.ncard_le_ncard hsub (Set.finite_Iio k)
    rw [show (Set.Iio k : Set ℕ) = ↑(Finset.range k) by ext m; simp,
      Set.ncard_coe_finset, Finset.card_range] at hcard
    omega
  · intro hk
    have hcard := Set.ncard_le_ncard (fun j hj ↦
      lt_of_lt_of_le hk (hanti.antitone (Set.mem_Iic.mp hj))) hfin
    rw [show (Set.Iic k : Set ℕ) = ↑(Finset.range (k + 1)) by ext m; simp,
      Set.ncard_coe_finset, Finset.card_range] at hcard
    omega

/-- **Proposition 2 (Zabinsky–Bulger–Khompatraporn 2010)**: for `0 ≤ α`, `0 < lam`, continuous
`cdf ρ`, and `0 < cdf ρ y`, the number `lowerRecordCountAbove · y` of strict lower records strictly
above `y` has the Poisson distribution with rate `-lam * Real.log (cdf ρ y)`. -/
theorem hasLaw_lowerRecordCountAbove (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hρ : Continuous (cdf ρ))
    {y : ℝ} (hy : 0 < cdf ρ y) :
    HasLaw (fun ω ↦ lowerRecordCountAbove ω y)
      (poissonMeasure ⟨-lam * Real.log (cdf ρ y),
        mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hlam.le)
          (Real.log_nonpos hy.le (cdf_le_one ρ y))⟩)
      (hesitantChainMeasure ρ α lam) := by
  let P := hesitantChainMeasure ρ α lam
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_hesitantChainMeasure ρ α hlam
  let r : ℝ≥0 := ⟨-lam * Real.log (cdf ρ y),
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hlam.le)
      (Real.log_nonpos hy.le (cdf_le_one ρ y))⟩
  let ν := P.map (fun ω ↦ lowerRecordCountAbove ω y)
  have hmeas : Measurable (fun ω ↦ lowerRecordCountAbove ω y) := measurable_lowerRecordCountAbove y
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have htail (k : ℕ) : ν.real {n : ℕ | k < n} = Po(r).real {n : ℕ | k < n} := by
    have hae : {ω | k + 1 ≤ lowerRecordCountAbove ω y} =ᵐ[P]
        {ω | y < nthLowerRecordValue ω k} :=
      (ae_le_lowerRecordCountAbove_iff_gt_nthLowerRecordValue ρ hα hlam hρ hy).mono
        fun ω hω ↦ hω k
    have hpre : (fun ω ↦ lowerRecordCountAbove ω y) ⁻¹' {n : ℕ | k < n} =
        {ω | k + 1 ≤ lowerRecordCountAbove ω y} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; omega
    rw [map_measureReal_apply hmeas .of_discrete, hpre, measureReal_congr hae,
      probReal_gt_nthLowerRecordValue_eq ρ hα hlam hρ k hy,
      TauCeti.Probability.poissonMeasure_tail_eq_regularizedGamma r k]
    rfl
  have hsing (n : ℕ) : ν {n} = Po(r) {n} := by
    have hreal : ν.real {n} = Po(r).real {n} := by
      cases n with
      | zero =>
        rw [show ({0} : Set ℕ) = {m : ℕ | 0 < m}ᶜ by ext m; simp,
          probReal_compl_eq_one_sub .of_discrete, probReal_compl_eq_one_sub .of_discrete, htail 0]
      | succ k =>
        have hsub : {m : ℕ | k + 1 < m} ⊆ {m : ℕ | k < m} := fun m hm ↦ by
          simp only [Set.mem_ofPred_eq] at hm ⊢; omega
        rw [show {k + 1} = {m : ℕ | k < m} \ {m : ℕ | k + 1 < m} by
            ext m; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]; omega,
          measureReal_sdiff hsub .of_discrete, measureReal_sdiff hsub .of_discrete,
          htail k, htail (k + 1)]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  exact ⟨hmeas.aemeasurable, Measure.ext_of_singleton hsing⟩

/-- **Proposition 2 (Poisson PMF, exponential form)**: for `0 ≤ α`, `0 < lam`, continuous `cdf ρ`,
`0 < cdf ρ y`, and `k : ℕ`, the probability that exactly `k` strict lower records lie strictly
above `y` equals `Real.exp (lam * Real.log (cdf ρ y)) * (-lam * Real.log (cdf ρ y)) ^ k / k!`. -/
theorem probReal_lowerRecordCountAbove_eq (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hρ : Continuous (cdf ρ))
    {y : ℝ} (hy : 0 < cdf ρ y) (k : ℕ) :
    (hesitantChainMeasure ρ α lam).real {ω | lowerRecordCountAbove ω y = k} =
      Real.exp (lam * Real.log (cdf ρ y)) * (-lam * Real.log (cdf ρ y)) ^ k /
        (k.factorial : ℝ) := by
  let r : ℝ≥0 := ⟨-lam * Real.log (cdf ρ y),
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hlam.le)
      (Real.log_nonpos hy.le (cdf_le_one ρ y))⟩
  have hlaw : HasLaw (fun ω ↦ lowerRecordCountAbove ω y) Po(r) (hesitantChainMeasure ρ α lam) :=
    hasLaw_lowerRecordCountAbove ρ hα hlam hρ hy
  rw [hlaw.measureReal_eq (p := fun n : ℕ ↦ n = k) .of_discrete,
    show {n : ℕ | n = k} = {k} by ext n; simp, poissonMeasure_real_singleton]
  change Real.exp (-(-lam * Real.log (cdf ρ y))) * (-lam * Real.log (cdf ρ y)) ^ k /
      (k.factorial : ℝ) = _
  rw [neg_mul, neg_neg]

/-- **Proposition 2 (Poisson PMF, power-law form)**: for `0 ≤ α`, `0 < lam`, continuous `cdf ρ`,
`0 < cdf ρ y`, and `k : ℕ`,
`(hesitantChainMeasure ρ α lam).real {ω | lowerRecordCountAbove ω y = k} =`
`(cdf ρ y) ^ lam * (-lam * Real.log (cdf ρ y)) ^ k / k!`. -/
theorem probReal_lowerRecordCountAbove_eq_rpow (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hρ : Continuous (cdf ρ))
    {y : ℝ} (hy : 0 < cdf ρ y) (k : ℕ) :
    (hesitantChainMeasure ρ α lam).real {ω | lowerRecordCountAbove ω y = k} =
      (cdf ρ y) ^ lam * (-lam * Real.log (cdf ρ y)) ^ k / (k.factorial : ℝ) := by
  rw [probReal_lowerRecordCountAbove_eq ρ hα hlam hρ hy k, Real.rpow_def_of_pos hy, mul_comm lam]

end Proposition2

/-! ### 4. Proposition 7: Multi-Run Independent Failure Product -/

section Proposition7

/-- **Proposition 7 (Zabinsky–Bulger–Khompatraporn 2010)**: across `R` independent HASPLID runs
`ω : Fin R → ℕ → ℝ` under `Measure.pi fun _ : Fin R ↦ hesitantChainMeasure ρ α lam`, with
`0 ≤ α`, `0 < lam`, continuous `cdf ρ`, `0 < cdf ρ y_eps`, and `1 ≤ k r` for every run
`r : Fin R`, the probability that every run `r` still exceeds `y_eps` at its `(k r - 1)`-th strict
lower record equals `∏ r : Fin R, TauCeti.regularizedGamma (k r) (-lam * Real.log (cdf ρ y_eps))`.
-/
theorem probReal_pi_forall_gt_nthLowerRecordValue_eq (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) (R : ℕ)
    {y_eps : ℝ} (hy : 0 < cdf ρ y_eps) {k : Fin R → ℕ} (hk : ∀ r, 1 ≤ k r) :
    (Measure.pi fun _ : Fin R ↦ hesitantChainMeasure ρ α lam).real
        {ω | ∀ r : Fin R, y_eps < nthLowerRecordValue (ω r) (k r - 1)} =
      ∏ r : Fin R, TauCeti.regularizedGamma (k r) (-lam * Real.log (cdf ρ y_eps)) := by
  let P := hesitantChainMeasure ρ α lam
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_hesitantChainMeasure ρ α hlam
  let S (r : Fin R) : Set (ℕ → ℝ) := {Y | y_eps < nthLowerRecordValue Y (k r - 1)}
  rw [show {ω : Fin R → ℕ → ℝ | ∀ r : Fin R, y_eps < nthLowerRecordValue (ω r) (k r - 1)} =
      Set.univ.pi S from by ext ω; simp [S],
    measureReal_def, Measure.pi_pi (fun _ : Fin R ↦ P) S, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [← measureReal_def, probReal_gt_nthLowerRecordValue_eq ρ hα hlam hρ (k r - 1) hy]
  have hcast : ((k r - 1 : ℕ) : ℝ) + 1 = (k r : ℝ) := by
    have hk1 := hk r; exact_mod_cast Nat.sub_add_cancel hk1
  rw [hcast]

end Proposition7

/-! ### 5. Radon–Nikodym Densities of Lower Record Values -/

section RecordDensities

private lemma Iic_ae_eq_preimage_cdf' (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (x : ℝ) :
    (Set.Iic x : Set ℝ) =ᵐ[ρ] (cdf ρ) ⁻¹' Set.Iic (cdf ρ x) := by
  have hdiff : ((cdf ρ) ⁻¹' Set.Iic (cdf ρ x)) \ Set.Iic x ⊆
      {z : ℝ | x < z ∧ cdf ρ x = cdf ρ z} := by
    rintro z ⟨hz_cdf, hz_not⟩
    have hxz : x < z := not_le.mp hz_not
    exact ⟨hxz, le_antisymm (monotone_cdf ρ hxz.le) hz_cdf⟩
  have hnull : ρ (((cdf ρ) ⁻¹' Set.Iic (cdf ρ x)) \ Set.Iic x) = 0 :=
    measure_mono_null hdiff (Measure.measure_plateau_eq_zero (ν := ρ) (y := x))
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with z hz
  exact ⟨fun hzx ↦ monotone_cdf ρ hzx, fun hzc ↦ by_contra fun hz_not ↦ hz ⟨hzc, hz_not⟩⟩

/-- **Radon–Nikodym density of `nthLowerRecordValue · k` with respect to `ρ`**: for `0 ≤ α`,
`0 < lam`, and continuous `cdf ρ`, the marginal law of `nthLowerRecordValue · k` under
`hesitantChainMeasure ρ α lam` equals `ρ.withDensity` of
`y ↦ ENNReal.ofReal (lam / k! * (cdf ρ y) ^ (lam - 1) * (-lam * Real.log (cdf ρ y)) ^ k)`. -/
theorem map_nthLowerRecordValue_eq_withDensity (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hρ : Continuous (cdf ρ)) (k : ℕ) :
    (hesitantChainMeasure ρ α lam).map (fun ω ↦ nthLowerRecordValue ω k) =
      ρ.withDensity (fun y ↦ ENNReal.ofReal
        (lam / (k.factorial : ℝ) * (cdf ρ y) ^ (lam - 1) * (-lam * Real.log (cdf ρ y)) ^ k)) := by
  let P := hesitantChainMeasure ρ α lam
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_hesitantChainMeasure ρ α hlam
  let μk := P.map (fun ω ↦ nthLowerRecordValue ω k)
  have _ : IsProbabilityMeasure μk :=
    (Measure.isProbabilityMeasure_map_iff (measurable_nthLowerRecordValue k).aemeasurable).mpr
      inferInstance
  have _ : NullSingletonClass ρ :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff ρ x).mp hρ.continuousAt⟩
  let g : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal
    (lam / (k.factorial : ℝ) * u ^ (lam - 1) * (-lam * Real.log u) ^ k)
  have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp
    ((measurable_const.mul (measurable_id.pow_const _)).mul
      ((measurable_const.mul Real.measurable_log).pow_const k))
  let νk := ρ.withDensity (g ∘ cdf ρ)
  have hνk_map : νk.map (cdf ρ) = (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity g := by
    rw [Measure.map_withDensity_comp (monotone_cdf ρ).measurable hg_meas,
      Measure.cdf_map_eq_volume_restrict ρ, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-t / lam)
  let φ' : ℝ → ℝ := fun t ↦ -(lam⁻¹ * Real.exp (-t / lam))
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ' t) (Set.Ioi 0) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -s / lam) (-lam⁻¹) t :=
      (((hasDerivAt_id' t).const_mul (-lam⁻¹)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by ring)).congr_deriv (by ring)
    convert hlin.exp.hasDerivWithinAt using 1
    dsimp only [φ']; ring
  have hinj : Set.InjOn φ (Set.Ioi (0 : ℝ)) := fun t₁ _ t₂ _ heq ↦ by
    have h1 : -t₁ / lam = -t₂ / lam := Real.exp_injective heq
    field_simp [hlam.ne'] at h1; linarith
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    refine ⟨?_, fun ⟨hu0, hu1⟩ ↦ ⟨-lam * Real.log u,
      mul_pos_of_neg_of_neg (neg_lt_zero.mpr hlam) (Real.log_neg hu0 hu1), by
      simp only [φ, neg_mul, neg_neg]; rw [mul_div_cancel_left₀ _ hlam.ne', Real.exp_log hu0]⟩⟩
    rintro ⟨t, ht, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr ht)
      hlam)⟩
  have hweight :
      (fun t : ℝ ↦ ENNReal.ofReal |φ' t| * g (φ t)) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        gammaPDF ((k : ℝ) + 1) 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : (0 : ℝ) < t := ht
    have hφ'_abs : |φ' t| = lam⁻¹ * Real.exp (-t / lam) := by
      rw [abs_of_neg (neg_lt_zero.mpr (mul_pos (inv_pos.mpr hlam) (Real.exp_pos _))), neg_neg]
    have hlog_φ : Real.log (φ t) = -t / lam := Real.log_exp (-t / lam)
    have hrpow_φ : (φ t) ^ (lam - 1) = Real.exp (-t + t / lam) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), hlog_φ]; congr 1; field_simp [hlam.ne']; ring
    have hexp_mul : Real.exp (-t / lam) * Real.exp (-t + t / lam) = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul_nn : 0 ≤ lam⁻¹ * Real.exp (-t / lam) :=
      mul_nonneg (inv_pos.mpr hlam).le (Real.exp_pos _).le
    rw [hφ'_abs, gammaPDF_of_nonneg ht_pos.le]
    dsimp only [g]; rw [← ENNReal.ofReal_mul hmul_nn]; congr 1
    rw [hlog_φ, hrpow_φ, show -lam * (-t / lam) = t by field_simp [hlam.ne'],
      ← Real.rpow_natCast t k, Real.Gamma_nat_eq_factorial]
    calc lam⁻¹ * Real.exp (-t / lam) *
          (lam / (k.factorial : ℝ) * Real.exp (-t + t / lam) * t ^ (k : ℝ))
        = (lam⁻¹ * lam) / (k.factorial : ℝ) * t ^ (k : ℝ) *
            (Real.exp (-t / lam) * Real.exp (-t + t / lam)) := by ring
      _ = (1 : ℝ) ^ ((k : ℝ) + 1) / (k.factorial : ℝ) * t ^ ((k : ℝ) + 1 - 1) *
            Real.exp (-(1 * t)) := by
          rw [Real.one_rpow, add_sub_cancel_right, one_mul, inv_mul_cancel₀ hlam.ne', hexp_mul]
  have hgamma_map : (gammaMeasure ((k : ℝ) + 1) 1).map φ = νk.map (cdf ρ) := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi,
      ← withDensity_congr_ae hweight,
      TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul measurableSet_Ioi hderiv hinj,
      himg, hνk_map]
  have hμk_map : μk.map (cdf ρ) = (gammaMeasure ((k : ℝ) + 1) 1).map φ := by
    have hae : (fun ω ↦ cdf ρ (nthLowerRecordValue ω k)) =ᵐ[P]
        fun ω ↦ φ (lowerRecordExp ρ lam ω k) := by
      filter_upwards [ae_cdf_pos_hesitantChainMeasure ρ α lam] with ω hω
      have hpos : 0 < cdf ρ (nthLowerRecordValue ω k) := by
        rw [nthLowerRecordValue_def]; exact hω (nthLowerRecordTime ω k)
      simp only [φ, lowerRecordExp_apply, neg_mul, neg_neg]
      rw [mul_div_cancel_left₀ _ hlam.ne', Real.exp_log hpos]
    have hmeas_φ : Measurable φ :=
      (Real.continuous_exp.comp (continuous_neg.div_const lam)).measurable
    change (P.map (fun ω ↦ nthLowerRecordValue ω k)).map (cdf ρ) = _
    rw [Measure.map_map (monotone_cdf ρ).measurable (measurable_nthLowerRecordValue k)]
    change P.map (fun ω ↦ cdf ρ (nthLowerRecordValue ω k)) = _
    rw [Measure.map_congr hae]
    change P.map (φ ∘ fun ω ↦ lowerRecordExp ρ lam ω k) = _
    rw [← Measure.map_map hmeas_φ (measurable_lowerRecordExp ρ lam k),
      (hasLaw_lowerRecordExp ρ hα hlam hρ k).map_eq]
  have hmap_eq : μk.map (cdf ρ) = νk.map (cdf ρ) := hμk_map.trans hgamma_map
  have _ : IsProbabilityMeasure νk := ⟨by
    have huniv : νk Set.univ = (νk.map (cdf ρ)) Set.univ := by
      rw [Measure.map_apply (monotone_cdf ρ).measurable MeasurableSet.univ, Set.preimage_univ]
    rw [huniv, ← hmap_eq, Measure.map_apply (monotone_cdf ρ).measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  change μk = νk
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  have hμ_ae := absolutelyContinuous_map_nthLowerRecordValue ρ hα hlam hρ k
    (Iic_ae_eq_preimage_cdf' ρ x)
  have hν_ae := withDensity_absolutelyContinuous ρ (g ∘ cdf ρ) (Iic_ae_eq_preimage_cdf' ρ x)
  rw [cdf_eq_real μk, cdf_eq_real νk, Measure.real, Measure.real,
    measure_congr hμ_ae, measure_congr hν_ae,
    ← Measure.map_apply (monotone_cdf ρ).measurable measurableSet_Iic,
    ← Measure.map_apply (monotone_cdf ρ).measurable measurableSet_Iic, hmap_eq]

private lemma measurable_ite_of_hasDerivAt {ρ : Measure ℝ} {U : Set ℝ} (hU : MeasurableSet U)
    [DecidablePred (· ∈ U)] {p' : ℝ → ℝ} (hderiv : ∀ y ∈ U, HasDerivAt (cdf ρ) (p' y) y) :
    Measurable (fun y : ℝ ↦ if y ∈ U then ENNReal.ofReal (p' y) else 0) := by
  have heq : (fun y : ℝ ↦ if y ∈ U then ENNReal.ofReal (p' y) else 0) =
      fun y ↦ if y ∈ U then ENNReal.ofReal (deriv (cdf ρ) y) else 0 := by
    funext y; by_cases hy : y ∈ U
    · simp [hy, (hderiv y hy).deriv]
    · simp [hy]
  rw [heq]
  exact Measurable.ite hU
    (ENNReal.measurable_ofReal.comp (measurable_deriv (cdf ρ))) measurable_const

private lemma withDensity_ite_apply {U : Set ℝ} (hU : MeasurableSet U) [DecidablePred (· ∈ U)]
    (p' : ℝ → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (volume.withDensity fun y ↦ if y ∈ U then ENNReal.ofReal (p' y) else 0) s =
      ∫⁻ y in s ∩ U, ENNReal.ofReal (p' y) := by
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, ← lintegral_indicator (hs.inter hU)]
  refine lintegral_congr fun y ↦ ?_
  by_cases hys : y ∈ s <;> by_cases hyU : y ∈ U <;>
    simp only [hys, hyU, Set.indicator_of_mem, Set.indicator_of_notMem, ↓reduceIte,
      Set.mem_inter_iff, and_self, not_false_eq_true, and_false, false_and]

private lemma setLIntegral_ofReal_hasDerivAt_Ioo {ρ : Measure ℝ} (hρ : Continuous (cdf ρ))
    {c d : ℝ} (hcd : c ≤ d) {p' : ℝ → ℝ}
    (hderiv : ∀ y ∈ Set.Ioo c d, HasDerivAt (cdf ρ) (p' y) y) :
    ∫⁻ y in Set.Ioo c d, ENNReal.ofReal (p' y) = ENNReal.ofReal (cdf ρ d - cdf ρ c) := by
  have hnn : ∀ y ∈ Set.Ioo c d, 0 ≤ p' y := fun y hy ↦
    (hderiv y hy).nonneg_of_monotone (monotone_cdf ρ)
  have hint : IntegrableOn p' (Set.Ioc c d) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hρ.continuousOn hderiv hnn
  have hftc : ∫ y in c..d, p' y = cdf ρ d - cdf ρ c :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd hρ.continuousOn hderiv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mpr hint)
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioc c d)] p' := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne d)] with y hy hne
    exact hnn y ⟨hy.1, lt_of_le_of_ne hy.2 hne⟩
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint hnn_ae,
    ← intervalIntegral.integral_of_le hcd, hftc]

private lemma eq_withDensity_of_Iic_eq_ofReal_cdf (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {w : ℝ → ℝ≥0∞} (huniv : (volume.withDensity w) Set.univ = 1)
    (hIic : ∀ x : ℝ, (volume.withDensity w) (Set.Iic x) = ENNReal.ofReal (cdf ρ x)) :
    ρ = volume.withDensity w := by
  have _ : IsProbabilityMeasure (volume.withDensity w) := ⟨huniv⟩
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def, hIic x, ofReal_cdf ρ x]

private lemma measure_eq_withDensity_Ioo_of_hasDerivAt (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hρ : Continuous (cdf ρ)) {a b : ℝ} (hab : a < b) (ha : cdf ρ a = 0) (hb : cdf ρ b = 1)
    {p' : ℝ → ℝ} (hderiv : ∀ y ∈ Set.Ioo a b, HasDerivAt (cdf ρ) (p' y) y) :
    ρ = volume.withDensity (fun y ↦ if y ∈ Set.Ioo a b then ENNReal.ofReal (p' y) else 0) := by
  refine eq_withDensity_of_Iic_eq_ofReal_cdf ρ ?_ fun x ↦ ?_
  · rw [withDensity_ite_apply measurableSet_Ioo p' MeasurableSet.univ, Set.univ_inter,
      setLIntegral_ofReal_hasDerivAt_Ioo hρ hab.le hderiv, hb, ha, sub_zero, ENNReal.ofReal_one]
  · rw [withDensity_ite_apply measurableSet_Ioo p' measurableSet_Iic]
    by_cases hxa : x ≤ a
    · have hemp : Set.Iic x ∩ Set.Ioo a b = ∅ := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false,
          iff_false, not_and]; intro hyx hya; linarith
      rw [hemp, Measure.restrict_empty, lintegral_zero_measure,
        le_antisymm ((monotone_cdf ρ hxa).trans_eq ha) (cdf_nonneg ρ x), ENNReal.ofReal_zero]
    · have hax : a < x := not_le.mp hxa
      by_cases hxb : x < b
      · have hinter : Set.Iic x ∩ Set.Ioo a b = Set.Ioc a x := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioo]
          exact ⟨fun ⟨hyx, hya, _⟩ ↦ ⟨hya, hyx⟩, fun ⟨hya, hyx⟩ ↦ ⟨hyx, hya, hyx.trans_lt hxb⟩⟩
        rw [hinter, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
          setLIntegral_ofReal_hasDerivAt_Ioo hρ hax.le
            (fun y hy ↦ hderiv y ⟨hy.1, hy.2.trans hxb⟩), ha, sub_zero]
      · have hbx : b ≤ x := not_lt.mp hxb
        have hinter : Set.Iic x ∩ Set.Ioo a b = Set.Ioo a b := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo]
          exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨hy.2.le.trans hbx, hy⟩⟩
        rw [hinter, setLIntegral_ofReal_hasDerivAt_Ioo hρ hab.le hderiv, hb, ha, sub_zero,
          le_antisymm (cdf_le_one ρ x) (hb.symm.le.trans (monotone_cdf ρ hbx))]

private lemma measure_eq_withDensity_Ioi_of_hasDerivAt (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hρ : Continuous (cdf ρ)) {a : ℝ} (ha : cdf ρ a = 0)
    {p' : ℝ → ℝ} (hderiv : ∀ y ∈ Set.Ioi a, HasDerivAt (cdf ρ) (p' y) y) :
    ρ = volume.withDensity (fun y ↦ if y ∈ Set.Ioi a then ENNReal.ofReal (p' y) else 0) := by
  let σ := volume.withDensity (fun y ↦ if y ∈ Set.Ioi a then ENNReal.ofReal (p' y) else 0)
  have hσ_Iic (x : ℝ) : σ (Set.Iic x) = ENNReal.ofReal (cdf ρ x) := by
    rw [withDensity_ite_apply measurableSet_Ioi p' measurableSet_Iic]
    by_cases hxa : x ≤ a
    · have hemp : Set.Iic x ∩ Set.Ioi a = ∅ := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false,
          iff_false, not_and]; intro hyx hya; linarith
      rw [hemp, Measure.restrict_empty, lintegral_zero_measure,
        le_antisymm ((monotone_cdf ρ hxa).trans_eq ha) (cdf_nonneg ρ x), ENNReal.ofReal_zero]
    · have hax : a < x := not_le.mp hxa
      rw [show Set.Iic x ∩ Set.Ioi a = Set.Ioc a x by ext y; simp; tauto,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
        setLIntegral_ofReal_hasDerivAt_Ioo hρ hax.le (fun y hy ↦ hderiv y hy.1), ha, sub_zero]
  refine eq_withDensity_of_Iic_eq_ofReal_cdf ρ ?_ hσ_Iic
  have hunion : (Set.univ : Set ℝ) = ⋃ n : ℕ, Set.Iic (a + (n : ℝ)) := by
    ext y; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Iic, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_ge (y - a); exact ⟨n, by linarith⟩
  have htend_σ : Tendsto (fun n : ℕ ↦ σ (Set.Iic (a + (n : ℝ)))) atTop (𝓝 (σ Set.univ)) := by
    rw [hunion]; exact tendsto_measure_iUnion_atTop fun m n hmn ↦ Set.Iic_subset_Iic.mpr (by gcongr)
  have htend_add : Tendsto (fun n : ℕ ↦ a + (n : ℝ)) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ let ⟨N, hN⟩ := exists_nat_ge (b - a)
      eventually_atTop.mpr ⟨N, fun n hn ↦ by have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith⟩
  have htend_cdf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (cdf ρ (a + (n : ℝ)))) atTop (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_cdf_atTop ρ).comp htend_add)
  exact tendsto_nhds_unique htend_σ (by simpa only [hσ_Iic] using htend_cdf)

private lemma measure_eq_withDensity_univ_of_hasDerivAt (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {p' : ℝ → ℝ} (hderiv : ∀ y : ℝ, HasDerivAt (cdf ρ) (p' y) y) :
    ρ = volume.withDensity (fun y ↦ ENNReal.ofReal (p' y)) := by
  have hρ : Continuous (cdf ρ) := Differentiable.continuous fun y ↦ (hderiv y).differentiableAt
  let σ := volume.withDensity (fun y ↦ ENNReal.ofReal (p' y))
  have hσ_Iic (x : ℝ) : σ (Set.Iic x) = ENNReal.ofReal (cdf ρ x) := by
    have hIoo_union : Set.Iio x = ⋃ n : ℕ, Set.Ioo (x - ((n : ℝ) + 1)) x := by
      ext y; simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Ioo]
      exact ⟨fun hlt ↦ let ⟨n, hn⟩ := exists_nat_gt (x - y); ⟨n, by linarith, hlt⟩,
        fun ⟨_, _, hlt⟩ ↦ hlt⟩
    have hσ_Iio : σ (Set.Iio x) = σ (Set.Iic x) := by
      have hnull : σ {x} = 0 := by
        rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
          Real.volume_singleton, zero_smul, lintegral_zero_measure]
      exact measure_congr (Iio_ae_eq_Iic' hnull)
    have htend_σ : Tendsto (fun n : ℕ ↦ σ (Set.Ioo (x - ((n : ℝ) + 1)) x)) atTop
        (𝓝 (σ (Set.Iic x))) := by
      rw [← hσ_Iio, hIoo_union]
      exact tendsto_measure_iUnion_atTop fun m n hmn ↦ Set.Ioo_subset_Ioo (by gcongr) le_rfl
    have hσ_n (n : ℕ) : σ (Set.Ioo (x - ((n : ℝ) + 1)) x) =
        ENNReal.ofReal (cdf ρ x - cdf ρ (x - ((n : ℝ) + 1))) := by
      rw [withDensity_apply _ measurableSet_Ioo]
      exact setLIntegral_ofReal_hasDerivAt_Ioo hρ (by linarith : x - ((n : ℝ) + 1) ≤ x)
        (fun y _ ↦ hderiv y)
    have hbot : Tendsto (fun n : ℕ ↦ x - ((n : ℝ) + 1)) atTop atBot :=
      tendsto_atBot.mpr fun b ↦ let ⟨N, hN⟩ := exists_nat_ge (x - b)
        eventually_atTop.mpr ⟨N, fun n hn ↦ by have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith⟩
    have htend_cdf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (cdf ρ x - cdf ρ (x - ((n : ℝ) + 1))))
        atTop (𝓝 (ENNReal.ofReal (cdf ρ x))) := by
      have hsub : Tendsto (fun n : ℕ ↦ cdf ρ x - cdf ρ (x - ((n : ℝ) + 1))) atTop
          (𝓝 (cdf ρ x - 0)) := tendsto_const_nhds.sub ((tendsto_cdf_atBot ρ).comp hbot)
      rw [sub_zero] at hsub
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
    exact tendsto_nhds_unique htend_σ (by simpa only [hσ_n] using htend_cdf)
  refine eq_withDensity_of_Iic_eq_ofReal_cdf ρ ?_ hσ_Iic
  have huniv : (Set.univ : Set ℝ) = ⋃ n : ℕ, Set.Iic (n : ℝ) := by
    ext y; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Iic, true_iff]; exact exists_nat_ge y
  have htend_σ : Tendsto (fun n : ℕ ↦ σ (Set.Iic (n : ℝ))) atTop (𝓝 (σ Set.univ)) := by
    rw [huniv]; exact tendsto_measure_iUnion_atTop fun m n hmn ↦ Set.Iic_subset_Iic.mpr (by gcongr)
  have htend_cdf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (cdf ρ (n : ℝ))) atTop (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_cdf_atTop ρ).comp tendsto_natCast_atTop_atTop)
  exact tendsto_nhds_unique htend_σ (by simpa only [hσ_Iic] using htend_cdf)

private lemma map_nthLowerRecordValue_eq_withDensity_ite (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) (hρ : Continuous (cdf ρ))
    {U : Set ℝ} (hU : MeasurableSet U) [DecidablePred (· ∈ U)] {p' : ℝ → ℝ}
    (hderiv : ∀ y ∈ U, HasDerivAt (cdf ρ) (p' y) y)
    (hρ_eq : ρ = volume.withDensity (fun y ↦ if y ∈ U then ENNReal.ofReal (p' y) else 0))
    (k : ℕ) :
    (hesitantChainMeasure ρ α lam).map (fun ω ↦ nthLowerRecordValue ω k) =
      volume.withDensity (fun y ↦
        if y ∈ U then
          ENNReal.ofReal (lam / (k.factorial : ℝ) * (cdf ρ y) ^ (lam - 1) *
            (-lam * Real.log (cdf ρ y)) ^ k * p' y)
        else 0) := by
  let w₁ : ℝ → ℝ≥0∞ := fun y ↦ if y ∈ U then ENNReal.ofReal (p' y) else 0
  let w₂ : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal
    (lam / (k.factorial : ℝ) * (cdf ρ y) ^ (lam - 1) * (-lam * Real.log (cdf ρ y)) ^ k)
  have hw₁ : Measurable w₁ := measurable_ite_of_hasDerivAt hU hderiv
  have hw₂ : Measurable w₂ := ENNReal.measurable_ofReal.comp
    ((measurable_const.mul ((monotone_cdf ρ).measurable.pow_const _)).mul
      ((measurable_const.mul (Real.measurable_log.comp (monotone_cdf ρ).measurable)).pow_const k))
  rw [map_nthLowerRecordValue_eq_withDensity ρ hα hlam hρ k]
  nth_rw 1 [hρ_eq]
  rw [← withDensity_mul volume hw₁ hw₂]
  refine congrArg volume.withDensity (funext fun y ↦ ?_)
  dsimp only [Pi.mul_apply, w₁, w₂]
  by_cases hy : y ∈ U
  · rw [ite_eq_left hy, ite_eq_left hy,
      ← ENNReal.ofReal_mul ((hderiv y hy).nonneg_of_monotone (monotone_cdf ρ)), mul_comm (p' y)]
  · rw [ite_eq_right hy, ite_eq_right hy, zero_mul]

/-- **Lebesgue density of `nthLowerRecordValue · k` on a bounded support `(a, b)`**:
when `a < b`, `cdf ρ a = 0`, `cdf ρ b = 1`, `Continuous (cdf ρ)`, and `cdf ρ` has derivative `p'`
on `Set.Ioo a b`, `(hesitantChainMeasure ρ α lam).map (fun ω ↦ nthLowerRecordValue ω k)` has
density `lam / k! * (cdf ρ y) ^ (lam - 1) * (-lam * Real.log (cdf ρ y)) ^ k * p' y` on
`Set.Ioo a b` and `0` elsewhere. -/
theorem map_nthLowerRecordValue_eq_withDensity_of_hasDerivAt (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam)
    (hρ : Continuous (cdf ρ)) {a b : ℝ} (hab : a < b) (ha : cdf ρ a = 0) (hb : cdf ρ b = 1)
    {p' : ℝ → ℝ} (hderiv : ∀ y ∈ Set.Ioo a b, HasDerivAt (cdf ρ) (p' y) y) (k : ℕ) :
    (hesitantChainMeasure ρ α lam).map (fun ω ↦ nthLowerRecordValue ω k) =
      volume.withDensity (fun y ↦
        if y ∈ Set.Ioo a b then
          ENNReal.ofReal (lam / (k.factorial : ℝ) * (cdf ρ y) ^ (lam - 1) *
            (-lam * Real.log (cdf ρ y)) ^ k * p' y)
        else 0) :=
  map_nthLowerRecordValue_eq_withDensity_ite ρ hα hlam hρ measurableSet_Ioo hderiv
    (measure_eq_withDensity_Ioo_of_hasDerivAt ρ hρ hab ha hb hderiv) k

/-- **Lebesgue density of `nthLowerRecordValue · k` on a right half-line `(a, ∞)`**:
when `cdf ρ a = 0`, `Continuous (cdf ρ)`, and `cdf ρ` has derivative `p'` on `Set.Ioi a`,
`(hesitantChainMeasure ρ α lam).map (fun ω ↦ nthLowerRecordValue ω k)` has density
`lam / k! * (cdf ρ y) ^ (lam - 1) * (-lam * Real.log (cdf ρ y)) ^ k * p' y` on `Set.Ioi a` and
`0` elsewhere. -/
theorem map_nthLowerRecordValue_eq_withDensity_Ioi_of_hasDerivAt (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam)
    (hρ : Continuous (cdf ρ)) {a : ℝ} (ha : cdf ρ a = 0)
    {p' : ℝ → ℝ} (hderiv : ∀ y ∈ Set.Ioi a, HasDerivAt (cdf ρ) (p' y) y) (k : ℕ) :
    (hesitantChainMeasure ρ α lam).map (fun ω ↦ nthLowerRecordValue ω k) =
      volume.withDensity (fun y ↦
        if y ∈ Set.Ioi a then
          ENNReal.ofReal (lam / (k.factorial : ℝ) * (cdf ρ y) ^ (lam - 1) *
            (-lam * Real.log (cdf ρ y)) ^ k * p' y)
        else 0) :=
  map_nthLowerRecordValue_eq_withDensity_ite ρ hα hlam hρ measurableSet_Ioi hderiv
    (measure_eq_withDensity_Ioi_of_hasDerivAt ρ hρ ha hderiv) k

/-- **Lebesgue density of `nthLowerRecordValue · k` on `ℝ`**:
when `cdf ρ` is everywhere differentiable with derivative `p'`,
`(hesitantChainMeasure ρ α lam).map (fun ω ↦ nthLowerRecordValue ω k)` has density
`lam / k! * (cdf ρ y) ^ (lam - 1) * (-lam * Real.log (cdf ρ y)) ^ k * p' y` with respect to
`volume`. -/
theorem map_nthLowerRecordValue_eq_withDensity_univ_of_hasDerivAt (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam)
    {p' : ℝ → ℝ} (hderiv : ∀ y : ℝ, HasDerivAt (cdf ρ) (p' y) y) (k : ℕ) :
    (hesitantChainMeasure ρ α lam).map (fun ω ↦ nthLowerRecordValue ω k) =
      volume.withDensity (fun y ↦
        ENNReal.ofReal (lam / (k.factorial : ℝ) * (cdf ρ y) ^ (lam - 1) *
          (-lam * Real.log (cdf ρ y)) ^ k * p' y)) := by
  have hρ : Continuous (cdf ρ) := Differentiable.continuous fun y ↦ (hderiv y).differentiableAt
  have hite := map_nthLowerRecordValue_eq_withDensity_ite ρ hα hlam hρ MeasurableSet.univ
    (fun y _ ↦ hderiv y) (measure_eq_withDensity_univ_of_hasDerivAt ρ hderiv) k
  simpa only [Set.mem_univ, ↓reduceIte] using hite

end RecordDensities

/-! ### 6. Concrete Witnesses on `uniformMeasure 0 1` and `expMeasure 1` -/

section Witnesses

private lemma nullSingletonClass_uniformMeasure_zero_one :
    NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) := ⟨fun x ↦ by
  rw [TauCeti.Probability.uniformMeasure_apply]
  simp [measure_mono_null Set.inter_subset_left (measure_singleton x)]⟩

private lemma cdf_uniformMeasure_zero_one_of_mem_Ioc {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    cdf (TauCeti.Probability.uniformMeasure 0 1) y = y := by
  rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one, ite_eq_right hy0.not_ge]
  by_cases h : 1 ≤ y
  · rw [ite_eq_left h]; exact (le_antisymm hy1 h).symm
  · rw [ite_eq_right h]; ring

/-- Proposition 3 witness on `TauCeti.Probability.uniformMeasure 0 1`: for `0 ≤ α`, `0 < lam`,
`k : ℕ`, and `y ∈ Set.Ioc 0 1`, the survival probability equals
`TauCeti.regularizedGamma (k + 1) (-lam * Real.log y)`. -/
theorem probReal_gt_nthLowerRecordValue_uniformMeasure_zero_one {α lam : ℝ} (hα : 0 ≤ α)
    (hlam : 0 < lam) (k : ℕ) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (hesitantChainMeasure (TauCeti.Probability.uniformMeasure 0 1) α lam).real
        {ω | y < nthLowerRecordValue ω k} =
      TauCeti.regularizedGamma (k + 1) (-lam * Real.log y) := by
  have _ : NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) :=
    nullSingletonClass_uniformMeasure_zero_one
  have hcont : Continuous (cdf (TauCeti.Probability.uniformMeasure 0 1)) :=
    Measure.continuous_cdf_of_noAtoms _
  have hy_cdf := cdf_uniformMeasure_zero_one_of_mem_Ioc hy0 hy1
  rw [probReal_gt_nthLowerRecordValue_eq _ hα hlam hcont k (by rwa [hy_cdf]), hy_cdf]

/-- Proposition 2 witness on `TauCeti.Probability.uniformMeasure 0 1`: for `0 ≤ α`, `0 < lam`,
`y ∈ Set.Ioc 0 1`, and `k : ℕ`, the probability that exactly `k` strict lower records lie above `y`
is `y ^ lam * (-lam * Real.log y) ^ k / k!`. -/
theorem probReal_lowerRecordCountAbove_uniformMeasure_zero_one {α lam : ℝ} (hα : 0 ≤ α)
    (hlam : 0 < lam) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) (k : ℕ) :
    (hesitantChainMeasure (TauCeti.Probability.uniformMeasure 0 1) α lam).real
        {ω | lowerRecordCountAbove ω y = k} =
      y ^ lam * (-lam * Real.log y) ^ k / (k.factorial : ℝ) := by
  have _ : NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) :=
    nullSingletonClass_uniformMeasure_zero_one
  have hcont : Continuous (cdf (TauCeti.Probability.uniformMeasure 0 1)) :=
    Measure.continuous_cdf_of_noAtoms _
  have hy_cdf := cdf_uniformMeasure_zero_one_of_mem_Ioc hy0 hy1
  rw [probReal_lowerRecordCountAbove_eq_rpow _ hα hlam hcont (by rwa [hy_cdf]) k, hy_cdf]

/-- Lebesgue density witness on `TauCeti.Probability.uniformMeasure 0 1`:
`(hesitantChainMeasure (uniformMeasure 0 1) α lam).map (nthLowerRecordValue · k)` has density
`lam / k! * y ^ (lam - 1) * (-lam * Real.log y) ^ k` on `Set.Ioo 0 1` and `0` elsewhere. -/
theorem map_nthLowerRecordValue_uniformMeasure_zero_one {α lam : ℝ} (hα : 0 ≤ α)
    (hlam : 0 < lam) (k : ℕ) :
    (hesitantChainMeasure (TauCeti.Probability.uniformMeasure 0 1) α lam).map
        (fun ω ↦ nthLowerRecordValue ω k) =
      volume.withDensity (fun y ↦
        if y ∈ Set.Ioo (0 : ℝ) 1 then
          ENNReal.ofReal (lam / (k.factorial : ℝ) * y ^ (lam - 1) * (-lam * Real.log y) ^ k)
        else 0) := by
  have _ : NullSingletonClass (TauCeti.Probability.uniformMeasure 0 1) :=
    nullSingletonClass_uniformMeasure_zero_one
  have hcont : Continuous (cdf (TauCeti.Probability.uniformMeasure 0 1)) :=
    Measure.continuous_cdf_of_noAtoms _
  have ha : cdf (TauCeti.Probability.uniformMeasure 0 1) 0 = 0 := by
    rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one, ite_eq_left le_rfl]
  have hb : cdf (TauCeti.Probability.uniformMeasure 0 1) 1 = 1 := by
    rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one, ite_eq_right (not_le.mpr zero_lt_one),
      ite_eq_left le_rfl]
  have hderiv : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (cdf (TauCeti.Probability.uniformMeasure 0 1)) 1 y := fun y hy ↦
    (hasDerivAt_id y).congr_of_eventuallyEq <| by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
      exact cdf_uniformMeasure_zero_one_of_mem_Ioc hz.1 hz.2.le
  rw [map_nthLowerRecordValue_eq_withDensity_of_hasDerivAt _ hα hlam hcont zero_lt_one ha hb hderiv]
  refine congrArg volume.withDensity (funext fun y ↦ ?_)
  by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
  · simp [hy, cdf_uniformMeasure_zero_one_of_mem_Ioc hy.1 hy.2.le]
  · simp [hy]

/-- Lebesgue density witness on `expMeasure 1`:
`(hesitantChainMeasure (expMeasure 1) α lam).map (nthLowerRecordValue · k)` has explicit density
`lam / k! * (1 - exp (-y)) ^ (lam - 1) * (-lam * log (1 - exp (-y))) ^ k * exp (-y)` on
`Set.Ioi 0` and `0` elsewhere. -/
theorem map_nthLowerRecordValue_expMeasure_one {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam)
    (k : ℕ) :
    (hesitantChainMeasure (expMeasure 1) α lam).map (fun ω ↦ nthLowerRecordValue ω k) =
      volume.withDensity (fun y ↦
        if y ∈ Set.Ioi (0 : ℝ) then
          ENNReal.ofReal (lam / (k.factorial : ℝ) * (1 - Real.exp (-y)) ^ (lam - 1) *
            (-lam * Real.log (1 - Real.exp (-y))) ^ k * Real.exp (-y))
        else 0) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : NullSingletonClass (expMeasure 1) :=
    TauCeti.Probability.nullSingletonClass_expMeasure 1
  have hcont : Continuous (cdf (expMeasure 1)) := Measure.continuous_cdf_of_noAtoms _
  have ha : cdf (expMeasure 1) 0 = 0 := by
    rw [cdf_expMeasure_eq one_pos, ite_eq_left le_rfl]; simp
  have hderiv : ∀ y ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (cdf (expMeasure 1)) (Real.exp (-y)) y := fun y hy ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ 1 - Real.exp (-z)) (Real.exp (-y)) y := by
      simpa using ((hasDerivAt_neg y).exp).const_sub 1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
    rw [cdf_expMeasure_eq one_pos, ite_eq_left hz.le, one_mul]
  rw [map_nthLowerRecordValue_eq_withDensity_Ioi_of_hasDerivAt _ hα hlam hcont ha hderiv]
  refine congrArg volume.withDensity (funext fun y ↦ ?_)
  by_cases hy : y ∈ Set.Ioi (0 : ℝ)
  · simp [hy, cdf_expMeasure_eq one_pos, hy.le]
  · simp [hy]

end Witnesses

end PaperLib.ProbabilityTheory

end

