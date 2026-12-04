/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.CentralLimitTheorem.RandomIndexMartingale

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.Probability.Independence.InfinitePi

/-!
# Conditional Characteristic-Function Martingale CLT and Sharpness Results

This module proves the Douc–Moulines `ℱ n 0`-conditional characteristic-function martingale array
central limit theorem (together with the conditional McLeish–Brown compensated exponential `L¹`
bound) and provides separation and sharpness theorems for locally square-integrable martingale
differences and random-index martingale convergence:

1. **Conditional McLeish–Brown compensated exponential `L¹` bound**: bounds the `L¹(P n)` distance
   of `(P n)[mcleishCompExp ξ v n (k n) t | ℱ n 0]` from `1` for bounded martingale difference
   arrays with bounded row predictable quadratic variation.
2. **Douc–Moulines conditional characteristic-function martingale array CLT**: establishes `L¹(P n)`
   and `(P n)`-probability convergence (and fixed-space `TendstoInMeasure` convergence) of the
   `ℱ n 0`-conditional characteristic function of row sums to `Complex.exp (-(u ^ 2 / 2) * σ_sq)`
   under `ProbabilityTheory.IsCondLindebergArray` and in-measure convergence of
   `ProbabilityTheory.rowPredictableQuadVar`.
3. **Separation and index-convergence sharpness theorems**: separation between
   `ProbabilityTheory.IsLocallySqIntegrableMartingaleDiff` and adapted `L²` sequences on `ℝ`, and
   sharpness showing that convergence in expectation `𝔼[τ_n / n] → 1` cannot replace
   in-probability convergence `τ_n / n → 1` in random-index martingale weak convergence.

## Main results

* `PaperLib.ProbabilityTheory.`
    `IsMartingaleDiffArray.integral_norm_condExp_mcleishCompExp_sub_one_le`:
  conditional McLeish–Brown compensated exponential `L¹(P n)` bound.
* `PaperLib.ProbabilityTheory.`
    `IsMartingaleDiffArray.tendsto_integral_norm_condExp_exp_I_mul_sum_sub`,
  `PaperLib.ProbabilityTheory.`
    `IsMartingaleDiffArray.tendsto_measureReal_norm_condExp_exp_I_mul_sum_sub_ge`,
  `PaperLib.ProbabilityTheory.tendsto_integral_norm_condExp_exp_I_mul_sum_of_tendstoInMeasure`,
  `PaperLib.ProbabilityTheory.tendstoInMeasure_condExp_exp_I_mul_sum_of_condLindeberg`:
  Douc–Moulines conditional characteristic-function martingale array CLT in `L¹(P n)` and in
  probability / `TendstoInMeasure`.
* `PaperLib.ProbabilityTheory.exists_isLocallySqIntegrableMartingaleDiff_and_not`:
  separation between `ProbabilityTheory.IsLocallySqIntegrableMartingaleDiff` and adapted `L²`
  sequences on `(ℝ, rademacherMeasure)`.
* `PaperLib.ProbabilityTheory.exists_martingale_expectation_randomIndex_not_tendstoInDistribution`:
  sharpness counterexample showing `𝔼[τ_n / n] → 1` is insufficient for random-index martingale
  weak convergence.

## References

* [P. Billingsley, *Convergence of Probability Measures*][billingsley1999] (1999), 2nd ed.,
  John Wiley & Sons, Inc., New York, Chapters 1 and 3, doi:10.1002/9780470316962,
  ISBN 0-471-19745-9, MR1700749.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed.,
  Probability Theory and Stochastic Modelling 99, Springer Nature Switzerland, Chapters 5 and
  9–10, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.
* D. L. McLeish, *Dependent central limit theorems and invariance principles*, *Annals of
  Probability* **2** (1974), no. 4, 620–628, Section 2.

## Tags

martingale central limit theorem, conditional characteristic function, McLeish product,
conditional Lindeberg condition, random-index martingale, Rademacher walk
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### Douc–Moulines Conditional Characteristic-Function Martingale Array CLT -/

section DoucMoulinesCondCharFun

private lemma integral_abs_comp_le_sign_sets {Ω₀ : Type*} {m m₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} (hm : m ≤ m₀) {W : Ω₀ → ℂ} (hW_sm : StronglyMeasurable[m] W)
    (hW_int : Integrable W μ) (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) :
    ∫ ω, |L (W ω)| ∂μ ≤
      ‖∫ ω in {ω | 0 ≤ L (W ω)}, W ω ∂μ‖ + ‖∫ ω in {ω | L (W ω) < 0}, W ω ∂μ‖ := by
  let g : Ω₀ → ℝ := fun ω ↦ L (W ω)
  have hg_sm : StronglyMeasurable[m] g := L.continuous.comp_stronglyMeasurable hW_sm
  have hg_int : Integrable g μ := L.integrable_comp hW_int
  let Ap : Set Ω₀ := {ω | 0 ≤ g ω}
  let An : Set Ω₀ := {ω | g ω < 0}
  have hAp : MeasurableSet Ap := hm _ (hg_sm.measurable measurableSet_Ici)
  have hAn : MeasurableSet An := hm _ (hg_sm.measurable measurableSet_Iio)
  have hpt : (fun ω ↦ |g ω|) = fun ω ↦ Ap.indicator g ω - An.indicator g ω := by
    ext ω; dsimp only [Ap, An]
    by_cases h : 0 ≤ g ω
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (not_lt.mpr h), sub_zero,
        abs_of_nonneg h]
    · have hn : g ω < 0 := lt_of_not_ge h
      rw [Set.indicator_of_notMem h, Set.indicator_of_mem hn, zero_sub, abs_of_neg hn]
  rw [hpt, integral_sub (hg_int.indicator hAp) (hg_int.indicator hAn),
    integral_indicator hAp, integral_indicator hAn]
  have hbS (S : Set Ω₀) : |∫ ω in S, g ω ∂μ| ≤ ‖∫ ω in S, W ω ∂μ‖ := by
    dsimp only [g]; rw [L.integral_comp_comm hW_int.integrableOn]; exact hL _
  linarith [le_abs_self (∫ ω in Ap, g ω ∂μ), neg_le_abs (∫ ω in An, g ω ∂μ), hbS Ap, hbS An]

private lemma integral_norm_le_add_four_sign_sets {Ω₀ : Type*} {m m₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} (hm : m ≤ m₀) {W : Ω₀ → ℂ} (hW_sm : StronglyMeasurable[m] W)
    (hW_int : Integrable W μ) :
    ∫ ω, ‖W ω‖ ∂μ ≤
      ‖∫ ω in {ω | 0 ≤ (W ω).re}, W ω ∂μ‖ + ‖∫ ω in {ω | (W ω).re < 0}, W ω ∂μ‖ +
      ‖∫ ω in {ω | 0 ≤ (W ω).im}, W ω ∂μ‖ + ‖∫ ω in {ω | (W ω).im < 0}, W ω ∂μ‖ := by
  have hre := integral_abs_comp_le_sign_sets hm hW_sm hW_int Complex.reCLM Complex.abs_re_le_norm
  have him := integral_abs_comp_le_sign_sets hm hW_sm hW_int Complex.imCLM Complex.abs_im_le_norm
  change ∫ ω, |Complex.reCLM (W ω)| ∂μ ≤
    ‖∫ ω in {ω | 0 ≤ (W ω).re}, W ω ∂μ‖ + ‖∫ ω in {ω | (W ω).re < 0}, W ω ∂μ‖ at hre
  change ∫ ω, |Complex.imCLM (W ω)| ∂μ ≤
    ‖∫ ω in {ω | 0 ≤ (W ω).im}, W ω ∂μ‖ + ‖∫ ω in {ω | (W ω).im < 0}, W ω ∂μ‖ at him
  have hle_sum : ∫ ω, ‖W ω‖ ∂μ ≤
      (∫ ω, |Complex.reCLM (W ω)| ∂μ) + ∫ ω, |Complex.imCLM (W ω)| ∂μ := by
    rw [← integral_add (Complex.reCLM.integrable_comp hW_int).abs
      (Complex.imCLM.integrable_comp hW_int).abs]
    exact integral_mono hW_int.norm
      ((Complex.reCLM.integrable_comp hW_int).abs.add (Complex.imCLM.integrable_comp hW_int).abs)
      fun ω ↦ Complex.norm_le_abs_re_add_abs_im (W ω)
  linarith

private lemma integral_norm_le_four_mul_of_norm_setIntegral_le {Ω₀ : Type*}
    {m m₀ : MeasurableSpace Ω₀} {μ : Measure Ω₀} (hm : m ≤ m₀) {W : Ω₀ → ℂ} {B : ℝ}
    (hW_sm : StronglyMeasurable[m] W) (hW_int : Integrable W μ)
    (hB : ∀ A : Set Ω₀, MeasurableSet[m] A → ‖∫ ω in A, W ω ∂μ‖ ≤ B) :
    ∫ ω, ‖W ω‖ ∂μ ≤ 4 * B := by
  have hre_sm := Complex.continuous_re.comp_stronglyMeasurable hW_sm
  have him_sm := Complex.continuous_im.comp_stronglyMeasurable hW_sm
  linarith [integral_norm_le_add_four_sign_sets hm hW_sm hW_int,
    hB {ω | 0 ≤ (W ω).re} (hre_sm.measurable measurableSet_Ici),
    hB {ω | (W ω).re < 0} (hre_sm.measurable measurableSet_Iio),
    hB {ω | 0 ≤ (W ω).im} (him_sm.measurable measurableSet_Ici),
    hB {ω | (W ω).im < 0} (him_sm.measurable measurableSet_Iio)]

private lemma stronglyMeasurable_exp_I_mul_add {Ω₀ : Type*} {m : MeasurableSpace Ω₀}
    {f g : Ω₀ → ℝ} (hf : StronglyMeasurable[m] f) (hg : StronglyMeasurable[m] g) (t : ℝ) :
    StronglyMeasurable[m]
      (fun ω ↦ Complex.exp (Complex.I * t * (f ω : ℂ) + (t : ℂ) ^ 2 / 2 * (g ω : ℂ))) :=
  Complex.continuous_exp.comp_stronglyMeasurable
    (((Complex.continuous_ofReal.comp_stronglyMeasurable hf).const_mul (Complex.I * t)).add
      ((Complex.continuous_ofReal.comp_stronglyMeasurable hg).const_mul ((t : ℂ) ^ 2 / 2)))

private lemma integrable_exp_I_mul {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] {f : Ω₀ → ℝ} (hf : StronglyMeasurable f) (t : ℝ) :
    Integrable (fun ω ↦ Complex.exp (Complex.I * t * (f ω : ℂ))) μ :=
  Integrable.mono' (integrable_const (1 : ℝ))
    (Complex.continuous_exp.comp_stronglyMeasurable
      ((Complex.continuous_ofReal.comp_stronglyMeasurable hf).const_mul
        (Complex.I * t))).aestronglyMeasurable
    (.of_forall fun ω ↦ by
      rw [show Complex.I * t * (f ω : ℂ) = (t * f ω : ℝ) * Complex.I by push_cast; ring]
      exact (Complex.norm_exp_ofReal_mul_I _).le)

private lemma integral_norm_condExp_mcleishCompExp_sub_one_le_of_ae_eq
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {ξ v : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hξ : IsMartingaleDiffArray ξ ℱ k P) {n : ℕ}
    (hv_sm : ∀ j < k n, StronglyMeasurable[ℱ n j] (v n j))
    (hv_ae : ∀ j < k n, v n j =ᵐ[P n] (P n)[fun ω' ↦ ξ n j ω' ^ 2 | ℱ n j])
    {M K t : ℝ} (hM : 0 ≤ M) (htM : |t| * M ≤ 1)
    (hbdd : ∀ j < k n, ∀ᵐ ω ∂P n, |ξ n j ω| ≤ M)
    (hsum_le : ∀ᵐ ω ∂P n, ∑ j ∈ Finset.range (k n), v n j ω ≤ K) :
    ∫ ω, ‖(P n)[mcleishCompExp ξ v n (k n) t | ℱ n 0] ω - 1‖ ∂P n ≤
      8 * Real.exp (t ^ 2 * K / 2) * K * |t| ^ 3 * M := by
  -- Step 1: Establish nonnegativity `0 ≤ K` and `L¹(P n)` integrability of `Z`.
  have hall_nn : ∀ᵐ ω ∂P n, ∀ j < k n, 0 ≤ v n j ω := by
    have hfin : ∀ j : Fin (k n), ∀ᵐ ω ∂P n, 0 ≤ v n j.1 ω := fun j ↦ by
      filter_upwards [hv_ae j.1 j.2, condExp_nonneg (μ := P n) (m := ℱ n j.1)
        (.of_forall fun ω ↦ sq_nonneg (ξ n j.1 ω))] with ω h1 h2
      exact h1.symm ▸ h2
    filter_upwards [eventually_all.mpr hfin] with ω hω j hj; exact hω ⟨j, hj⟩
  have hK_nn : 0 ≤ K := by
    have hae : ∀ᵐ _ ∂P n, (0 : ℝ) ≤ K := by
      filter_upwards [hall_nn, hsum_le] with ω hnn htot
      exact (Finset.sum_nonneg fun j hj ↦ hnn j (Finset.mem_range.mp hj)).trans htot
    exact hae.exists.choose_spec
  let Z : Ω n → ℂ := mcleishCompExp ξ v n (k n) t
  have hZ_sm : StronglyMeasurable Z := by
    have heq : Z = fun ω ↦ Complex.exp
        (Complex.I * t * ((∑ j ∈ Finset.range (k n), ξ n j ω : ℝ) : ℂ) +
          (t : ℂ) ^ 2 / 2 * ((∑ j ∈ Finset.range (k n), v n j ω : ℝ) : ℂ)) := by
      ext ω; simp [Z, mcleishCompExp_def]
    rw [heq]
    exact (stronglyMeasurable_exp_I_mul_add
      (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
        (hξ.stronglyMeasurable n (Finset.mem_range.mp hj)).mono
          ((ℱ n).mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj))))
      (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
        (hv_sm j (Finset.mem_range.mp hj)).mono
          ((ℱ n).mono (Finset.mem_range.mp hj).le)) t).mono ((ℱ n).le (k n))
  have hZ_int : Integrable Z (P n) := by
    refine Integrable.mono' (integrable_const (Real.exp (t ^ 2 * K / 2)))
      hZ_sm.aestronglyMeasurable ?_
    filter_upwards [hsum_le] with ω hω
    have heq : Z ω = Complex.exp (Complex.I * ((t * ∑ j ∈ Finset.range (k n), ξ n j ω : ℝ) : ℂ) +
        ((t ^ 2 / 2 * ∑ j ∈ Finset.range (k n), v n j ω : ℝ) : ℂ)) := by
      dsimp only [Z]; rw [mcleishCompExp_def]; congr 1; push_cast; ring
    rw [heq, Complex.norm_exp]
    simp only [Complex.add_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, zero_add,
      Complex.ofReal_re, Real.exp_le_exp]
    nlinarith [sq_nonneg t, hω]
  -- Step 2: Reduce the `L¹` norm of `W = (P n)[Z - 1 | ℱ n 0]` to uniform `ℱ n 0`-set integrals.
  let W : Ω n → ℂ := (P n)[fun ω ↦ Z ω - 1 | ℱ n 0]
  have hW_ae : (fun ω ↦ (P n)[Z | ℱ n 0] ω - 1) =ᵐ[P n] W := by
    filter_upwards [condExp_sub hZ_int (integrable_const (1 : ℂ)) (ℱ n 0)] with ω hs
    rw [condExp_const ((ℱ n).le 0) (1 : ℂ)] at hs; exact hs.symm
  rw [integral_congr_ae (hW_ae.mono fun _ hω ↦ congrArg norm hω)]
  refine (integral_norm_le_four_mul_of_norm_setIntegral_le ((ℱ n).le 0)
    stronglyMeasurable_condExp integrable_condExp
    (B := 2 * Real.exp (t ^ 2 * K / 2) * K * |t| ^ 3 * M) fun A hA ↦ ?_).trans_eq (by ring)
  -- Step 3: Multiply `ξ` and `v` by `1_A` and apply the unconditional McLeish–Brown bound.
  rw [show (∫ ω in A, W ω ∂P n) = ∫ ω in A, (Z ω - 1) ∂P n from
      setIntegral_condExp ((ℱ n).le 0) (hZ_int.sub (integrable_const (1 : ℂ))) hA,
    ← integral_indicator ((ℱ n).le 0 _ hA)]
  let H : ℕ → ℕ → Ω n → ℝ := fun _ _ ↦ A.indicator 1
  let ξ_A : ℕ → ℕ → Ω n → ℝ := fun _ j ω ↦ H 0 j ω * ξ n j ω
  let v_A : ℕ → ℕ → Ω n → ℝ := fun _ j ω ↦ H 0 j ω * v n j ω
  have hξ₀ : IsMartingaleDiffArray (fun _ ↦ ξ n) (fun _ ↦ ℱ n) (fun _ ↦ k n) (fun _ ↦ P n) :=
    isMartingaleDiffArray_iff.mpr fun _ j hj ↦ isMartingaleDiffArray_iff.mp hξ n j hj
  have hH_sm (j : ℕ) : StronglyMeasurable[ℱ n j] (H 0 j) :=
    (@stronglyMeasurable_const _ _ (ℱ n j) _ (1 : ℝ)).indicator
      (((ℱ n).mono (Nat.zero_le j)) _ hA)
  have hH_abs (j : ℕ) (ω : Ω n) : |H 0 j ω| ≤ 1 := by by_cases hω : ω ∈ A <;> simp [H, hω]
  have hH_sq (j : ℕ) (ω : Ω n) : H 0 j ω ^ 2 = H 0 j ω := by by_cases hω : ω ∈ A <;> simp [H, hω]
  have hξA_mda : IsMartingaleDiffArray ξ_A (fun _ ↦ ℱ n) (fun _ ↦ k n) (fun _ ↦ P n) :=
    hξ₀.bdd_mul (fun _ j _ ↦ hH_sm j) (fun _ j _ ↦ ⟨1, hH_abs j⟩)
  have hvA_ae (j : ℕ) (hj : j < k n) :
      v_A 0 j =ᵐ[P n] (P n)[fun ω' ↦ ξ_A 0 j ω' ^ 2 | ℱ n j] := by
    have h1 := hξ₀.condExp_bdd_mul_sq_ae_eq (H := H) (n := 0) (j := j) hj (hH_sm j) (hH_abs j)
    refine EventuallyEq.trans ?_ h1.symm
    filter_upwards [hv_ae j hj] with ω h2w
    dsimp only [v_A]
    rw [hH_sq j ω, h2w]
  have hξA_bdd (j : ℕ) (hj : j < k n) : ∀ᵐ ω ∂P n, |ξ_A 0 j ω| ≤ M := by
    filter_upwards [hbdd j hj] with ω hω
    dsimp only [ξ_A]; rw [abs_mul]
    exact (mul_le_mul (hH_abs j ω) hω (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hvA_sum : ∀ᵐ ω ∂P n, ∑ j ∈ Finset.range (k n), v_A 0 j ω ≤ K := by
    filter_upwards [hsum_le] with ω hω
    by_cases hmem : ω ∈ A <;> [simpa [v_A, H, hmem] using hω; simpa [v_A, H, hmem] using hK_nn]
  have hpt_ind : A.indicator (fun ω ↦ Z ω - 1) =
      fun ω ↦ mcleishCompExp ξ_A v_A 0 (k n) t ω - 1 := by
    ext ω; by_cases hmem : ω ∈ A <;> simp [Z, mcleishCompExp_def, ξ_A, v_A, H, hmem]
  rw [hpt_ind, integral_sub (by
      have hsub_int : Integrable (A.indicator fun ω ↦ Z ω - 1) (P n) :=
        (hZ_int.sub (integrable_const (1 : ℂ))).indicator ((ℱ n).le 0 _ hA)
      rw [hpt_ind] at hsub_int
      exact (hsub_int.add (integrable_const (1 : ℂ))).congr (.of_forall fun ω ↦ by simp))
    (integrable_const (1 : ℂ)), integral_const]
  simp only [probReal_univ, one_smul]
  exact hξA_mda.norm_integral_mcleishCompExp_sub_one_le_of_ae_eq (n := 0)
    (fun j hj ↦ (hH_sm j).mul (hv_sm j hj)) hvA_ae hM htM hξA_bdd hvA_sum

/-- **Conditional McLeish–Brown compensated exponential `L¹` bound**: if `0 ≤ M`, `|t| * M ≤ 1`,
`|ξ n j| ≤ M` `P n`-a.e. for all `j < k n`, and `rowPredictableQuadVar ξ ℱ k P n ≤ K` `P n`-a.e.,
then `∫ ω, ‖(P n)[mcleishCompExp ξ ... n (k n) t | ℱ n 0] ω - 1‖ ∂P n ≤
8 * exp (t^2 * K / 2) * K * |t|^3 * M`. -/
theorem IsMartingaleDiffArray.integral_norm_condExp_mcleishCompExp_sub_one_le
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hξ : IsMartingaleDiffArray ξ ℱ k P) {n : ℕ} {M K t : ℝ} (hM : 0 ≤ M)
    (htM : |t| * M ≤ 1) (hbdd : ∀ j < k n, ∀ᵐ ω ∂P n, |ξ n j ω| ≤ M)
    (hsum_le : ∀ᵐ ω ∂P n, rowPredictableQuadVar ξ ℱ k P n ω ≤ K) :
    ∫ ω, ‖(P n)[mcleishCompExp ξ (fun n' j ↦ (P n')[fun ω' ↦ ξ n' j ω' ^ 2 | ℱ n' j])
          n (k n) t | ℱ n 0] ω - 1‖ ∂P n ≤
      8 * Real.exp (t ^ 2 * K / 2) * K * |t| ^ 3 * M :=
  integral_norm_condExp_mcleishCompExp_sub_one_le_of_ae_eq hξ
    (fun _ _ ↦ stronglyMeasurable_condExp) (fun _ _ ↦ EventuallyEq.rfl) hM htM hbdd
    (hsum_le.mono fun ω hω ↦ by rwa [rowPredictableQuadVar_def] at hω)

private lemma condExp_cond_ae_eq {Ω₀ : Type*} {m m' m₀ : MeasurableSpace Ω₀}
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] (hm_le : m ≤ m') (hm' : m' ≤ m₀)
    {A : Set Ω₀} (hA : MeasurableSet[m] A) (hp : P₀ A ≠ 0) {f : Ω₀ → ℝ}
    (hf : Integrable f P₀) :
    P₀[|A][f | m'] =ᵐ[P₀[|A]] P₀[f | m'] := by
  have hQ_prob : IsProbabilityMeasure P₀[|A] := cond_isProbabilityMeasure hp
  have htrim_fin : IsFiniteMeasure (P₀[|A].trim hm') := isFiniteMeasure_trim (μ := P₀[|A]) hm'
  have : SigmaFinite (P₀[|A].trim hm') := htrim_fin.toSigmaFinite
  refine (ae_eq_condExp_of_forall_setIntegral_eq (μ := P₀[|A]) hm'
    (hf.restrict.smul_measure (ENNReal.inv_ne_top.mpr hp))
    (fun _ _ _ ↦ ((integrable_condExp : Integrable (P₀[f | m']) P₀).restrict.smul_measure
      (ENNReal.inv_ne_top.mpr hp)).integrableOn)
    (fun E hE _ ↦ ?_) stronglyMeasurable_condExp.aestronglyMeasurable).symm
  rw [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict (hm' _ hE),
    integral_smul_measure, integral_smul_measure,
    setIntegral_condExp hm' hf (hE.inter (hm_le _ hA))]

private lemma tendsto_norm_setIntegral_exp_I_mul_sum_sub
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {σ_sq : ℝ}
    (hξ : IsMartingaleDiffArray ξ ℱ k P) (hL : IsCondLindebergArray ξ ℱ k P)
    (hσ_nn : 0 ≤ σ_sq)
    (hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |rowPredictableQuadVar ξ ℱ k P n ω - σ_sq|})
        atTop (𝓝 0))
    (u : ℝ) (A : ∀ n, Set (Ω n)) (hA : ∀ n, MeasurableSet[ℱ n 0] (A n)) :
    Tendsto (fun n ↦ ‖∫ ω in A n,
        (Complex.exp (Complex.I * u * ∑ j ∈ Finset.range (k n), ξ n j ω) -
          Complex.exp (-(u ^ 2 / 2) * σ_sq)) ∂(P n)‖) atTop (𝓝 0) := by
  let g : ℂ := Complex.exp (-(u ^ 2 / 2) * σ_sq)
  have hg_norm_le : ‖g‖ ≤ 1 := by
    have hg_real : g = ((Real.exp (-(u ^ 2 / 2) * σ_sq) : ℝ) : ℂ) := by
      dsimp only [g]; rw [Complex.ofReal_exp]; push_cast; ring_nf
    rw [hg_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
  let S : (n : ℕ) → Ω n → ℝ := fun n ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω
  let F : ℕ → ℝ := fun n ↦
    ‖∫ ω in A n, (Complex.exp (Complex.I * u * (S n ω : ℂ)) - g) ∂(P n)‖
  change Tendsto F atTop (𝓝 0)
  -- Step 1: Assume for contradiction that `F(φ m) ≥ η > 0` along a subsequence `φ`.
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨η, hη_pos, hex⟩ := hnot
  have hex' : ∀ N : ℕ, ∃ n ≥ N, η ≤ F n := fun N ↦ by
    obtain ⟨n, hn, hdist⟩ := hex N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    exact ⟨n, hn, hdist⟩
  choose nxt hnxt_ge hnxt_η using hex'
  let φ : ℕ → ℕ := fun m ↦ Nat.rec (nxt 0) (fun _ prev ↦ nxt (prev + 1)) m
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hnxt_ge _)
  have hφ_η (m : ℕ) : η ≤ F (φ m) := by
    cases m with | zero => exact hnxt_η 0 | succ m => exact hnxt_η _
  -- Step 2: Lower-bound `(P (φ m)).real (A (φ m)) ≥ η / 2` and condition `Q m = P (φ m)[|A (φ m)]`.
  have hp_ge (m : ℕ) : η / 2 ≤ (P (φ m)).real (A (φ m)) := by
    have hS_sm : StronglyMeasurable (S (φ m)) :=
      Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
        hξ.stronglyMeasurable_ambient (φ m) (Finset.mem_range.mp hj)
    have hint : Integrable (fun ω ↦ Complex.exp (Complex.I * u * (S (φ m) ω : ℂ)) - g)
        (P (φ m)) := (integrable_exp_I_mul hS_sm u).sub (integrable_const g)
    have hle2 : F (φ m) ≤ 2 * (P (φ m)).real (A (φ m)) := by
      calc F (φ m)
          ≤ ∫ ω in A (φ m), ‖Complex.exp (Complex.I * u * (S (φ m) ω : ℂ)) - g‖ ∂(P (φ m)) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in A (φ m), (2 : ℝ) ∂(P (φ m)) :=
            setIntegral_mono hint.norm.integrableOn integrableOn_const fun ω ↦ by
              refine (norm_sub_le _ _).trans ?_
              have hn1 : ‖Complex.exp (Complex.I * u * (S (φ m) ω : ℂ))‖ = 1 := by
                rw [show Complex.I * u * (S (φ m) ω : ℂ) =
                  (u * S (φ m) ω : ℝ) * Complex.I by push_cast; ring]
                exact Complex.norm_exp_ofReal_mul_I _
              linarith
        _ = 2 * (P (φ m)).real (A (φ m)) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    linarith [hφ_η m]
  have hp_pos (m : ℕ) : 0 < (P (φ m)).real (A (φ m)) := lt_of_lt_of_le (half_pos hη_pos) (hp_ge m)
  have hp_ne0 (m : ℕ) : P (φ m) (A (φ m)) ≠ 0 :=
    fun h0 ↦ (hp_pos m).ne' (by simp [Measure.real, h0])
  let Q : (m : ℕ) → Measure (Ω (φ m)) := fun m ↦ (P (φ m))[|A (φ m)]
  have hQ_prob : ∀ m, IsProbabilityMeasure (Q m) := fun m ↦ cond_isProbabilityMeasure (hp_ne0 m)
  have hQ_ae {m : ℕ} {q : Ω (φ m) → Prop} (hq : ∀ᵐ ω ∂(P (φ m)), q ω) : ∀ᵐ ω ∂(Q m), q ω :=
    cond_absolutelyContinuous hq
  have hQ_real_le (m : ℕ) (E : Set (Ω (φ m))) : (Q m).real E ≤ (2 / η) * (P (φ m)).real E := by
    have hle1 : (Q m) E ≤ (P (φ m) (A (φ m)))⁻¹ * (P (φ m)) E := by
      dsimp only [Q, ProbabilityTheory.cond]; rw [smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (Measure.restrict_le_self E) bot_le
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (hp_ne0 m)) (measure_ne_top _ _)) hle1
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv] at htr
    change (Q m).real E ≤ ((P (φ m)).real (A (φ m)))⁻¹ * (P (φ m)).real E at htr
    have hinv : ((P (φ m)).real (A (φ m)))⁻¹ ≤ 2 / η := by
      rw [← one_div]
      exact (one_div_le_one_div_of_le (half_pos hη_pos) (hp_ge m)).trans_eq (by field_simp)
    exact htr.trans (mul_le_mul_of_nonneg_right hinv measureReal_nonneg)
  -- Step 3: Verify `IsMartingaleDiffArray`, quadratic variation, and Lindeberg under `Q`.
  let ξ_sub : (m : ℕ) → ℕ → Ω (φ m) → ℝ := fun m ↦ ξ (φ m)
  let ℱ_sub : (m : ℕ) → Filtration ℕ (mΩ (φ m)) := fun m ↦ ℱ (φ m)
  let k_sub : ℕ → ℕ := fun m ↦ k (φ m)
  have hξ_Q : IsMartingaleDiffArray ξ_sub ℱ_sub k_sub Q :=
    isMartingaleDiffArray_iff.mpr fun m j hj ↦ by
      have hsm := hξ.stronglyMeasurable (φ m) hj
      have hinv_top := ENNReal.inv_ne_top.mpr (hp_ne0 m)
      have hintQ : Integrable (ξ (φ m) j) (Q m) :=
        (hξ.integrable (φ m) hj).restrict.smul_measure hinv_top
      have hmemQ : MemLp (ξ (φ m) j) 2 (Q m) :=
        (memLp_two_iff_integrable_sq
          ((hsm.mono ((ℱ (φ m)).le (j + 1))).aestronglyMeasurable)).mpr
          ((hξ.integrable_sq (φ m) hj).restrict.smul_measure hinv_top)
      have hcondQ : (Q m)[ξ (φ m) j | ℱ (φ m) j] =ᵐ[Q m] 0 :=
        (condExp_cond_ae_eq ((ℱ (φ m)).mono (Nat.zero_le j)) ((ℱ (φ m)).le j)
          (hA (φ m)) (hp_ne0 m) (hξ.integrable (φ m) hj)).trans
          (hQ_ae (hξ.condExp_ae_eq_zero (φ m) hj))
      exact ⟨hsm, hmemQ, hintQ, hcondQ⟩
  let v₀ : ℝ≥0 := ⟨σ_sq, hσ_nn⟩
  have hVQ_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (Q m).real {ω | ε ≤
        |rowPredictableQuadVar ξ_sub ℱ_sub k_sub Q m ω - (v₀ : ℝ)|}) atTop (𝓝 0) :=
    fun ε hε ↦ by
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_)
        (by simpa using ((hV_prob ε hε).comp hφ_strict.tendsto_atTop).const_mul (2 / η))
      have hall : ∀ j : Fin (k (φ m)), ∀ᵐ ω ∂(Q m),
          ((Q m)[fun ω' ↦ ξ (φ m) j.1 ω' ^ 2 | ℱ (φ m) j.1]) ω =
            ((P (φ m))[fun ω' ↦ ξ (φ m) j.1 ω' ^ 2 | ℱ (φ m) j.1]) ω := fun j ↦
        condExp_cond_ae_eq ((ℱ (φ m)).mono (Nat.zero_le j.1)) ((ℱ (φ m)).le j.1)
          (hA (φ m)) (hp_ne0 m) (hξ.integrable_sq (φ m) j.2)
      have hae : rowPredictableQuadVar ξ_sub ℱ_sub k_sub Q m =ᵐ[Q m]
          rowPredictableQuadVar ξ ℱ k P (φ m) := by
        filter_upwards [eventually_all.mpr hall] with ω hω
        rw [rowPredictableQuadVar_def, rowPredictableQuadVar_def]
        exact Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
      have hv₀_coe : (v₀ : ℝ) = σ_sq := rfl
      have hset : {ω | ε ≤ |rowPredictableQuadVar ξ_sub ℱ_sub k_sub Q m ω - (v₀ : ℝ)|} =ᵐ[Q m]
          {ω | ε ≤ |rowPredictableQuadVar ξ ℱ k P (φ m) ω - σ_sq|} :=
        hae.mono fun _ hω ↦ by simp only [Set.mem_ofPred_eq, hω, hv₀_coe]
      rw [measureReal_congr hset]
      exact hQ_real_le m _
  have hLQ : IsCondLindebergArray ξ_sub ℱ_sub k_sub Q :=
    isCondLindebergArray_iff.mpr fun ε hε δ hδ ↦ by
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_)
        (by simpa using ((isCondLindebergArray_iff.mp hL ε hε δ hδ).comp
          hφ_strict.tendsto_atTop).const_mul (2 / η))
      have hall : ∀ j : Fin (k (φ m)), ∀ᵐ ω ∂(Q m),
          ((Q m)[fun ω' ↦ (ξ (φ m) j.1 ω') ^ 2 *
            Set.indicator {ω'' | ε < |ξ (φ m) j.1 ω''|} 1 ω' | ℱ (φ m) j.1]) ω =
          ((P (φ m))[fun ω' ↦ (ξ (φ m) j.1 ω') ^ 2 *
            Set.indicator {ω'' | ε < |ξ (φ m) j.1 ω''|} 1 ω' | ℱ (φ m) j.1]) ω := fun j ↦ by
        have hg_int : Integrable (fun ω' ↦ (ξ (φ m) j.1 ω') ^ 2 *
            Set.indicator {ω'' | ε < |ξ (φ m) j.1 ω''|} 1 ω') (P (φ m)) := by
          have hs : MeasurableSet {ω'' : Ω (φ m) | ε < |ξ (φ m) j.1 ω''|} :=
            (continuous_abs.comp_stronglyMeasurable
              (hξ.stronglyMeasurable_ambient (φ m) j.2)).measurable measurableSet_Ioi
          refine ((hξ.integrable_sq (φ m) j.2).indicator hs).congr (.of_forall fun ω' ↦ ?_)
          by_cases h : ε < |ξ (φ m) j.1 ω'| <;> simp [h]
        exact condExp_cond_ae_eq ((ℱ (φ m)).mono (Nat.zero_le j.1))
          ((ℱ (φ m)).le j.1) (hA (φ m)) (hp_ne0 m) hg_int
      have hae : {ω : Ω (φ m) | δ ≤ ∑ j ∈ Finset.range (k_sub m),
          ((Q m)[fun ω' ↦ (ξ_sub m j ω') ^ 2 *
            Set.indicator {ω'' | ε < |ξ_sub m j ω''|} 1 ω' | ℱ_sub m j]) ω} =ᵐ[Q m]
          {ω : Ω (φ m) | δ ≤ ∑ j ∈ Finset.range (k (φ m)),
          ((P (φ m))[fun ω' ↦ (ξ (φ m) j ω') ^ 2 *
            Set.indicator {ω'' | ε < |ξ (φ m) j ω''|} 1 ω' | ℱ (φ m) j]) ω} := by
        filter_upwards [eventually_all.mpr hall] with ω hω
        change (δ ≤ ∑ j ∈ Finset.range (k (φ m)),
            ((Q m)[fun ω' ↦ (ξ (φ m) j ω') ^ 2 *
              Set.indicator {ω'' | ε < |ξ (φ m) j ω''|} 1 ω' | ℱ (φ m) j]) ω) ↔
          (δ ≤ ∑ j ∈ Finset.range (k (φ m)),
            ((P (φ m))[fun ω' ↦ (ξ (φ m) j ω') ^ 2 *
              Set.indicator {ω'' | ε < |ξ (φ m) j ω''|} 1 ω' | ℱ (φ m) j]) ω)
        exact (congrArg (δ ≤ ·) <|
          Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩).to_iff
      rw [measureReal_congr hae]
      exact hQ_real_le m _
  -- Step 4: Apply the unconditional Hall–Heyde CLT under `Q` and contradict `η ≤ F (φ m)`.
  have : ∀ m, IsProbabilityMeasure (Q m) := hQ_prob
  have hclt := hξ_Q.tendstoInDistribution_sum_of_condLindeberg hVQ_prob hLQ
    (HasLaw.id (μ := gaussianReal 0 v₀))
  have hcf := hclt.tendsto_charFun u
  rw [Measure.map_id, charFun_gaussianReal] at hcf
  have hcf_lim : Tendsto (fun m ↦ ‖charFun ((Q m).map (S (φ m))) u - g‖) atTop (𝓝 0) := by
    have hg_eq : Complex.exp ((u : ℂ) * (0 : ℝ) * Complex.I - (v₀ : ℂ) * (u : ℂ) ^ 2 / 2) = g := by
      have hv₀_coe : ((v₀ : ℝ) : ℂ) = (σ_sq : ℂ) := rfl
      dsimp only [g]; rw [hv₀_coe]; congr 1; push_cast; ring_nf
    rw [hg_eq] at hcf
    exact tendsto_iff_norm_sub_tendsto_zero.mp hcf
  have hge_η (m : ℕ) : η ≤ ‖charFun ((Q m).map (S (φ m))) u - g‖ := by
    have hS_sm : StronglyMeasurable (S (φ m)) :=
      Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
        hξ.stronglyMeasurable_ambient (φ m) (Finset.mem_range.mp hj)
    have hint : Integrable (fun ω ↦ Complex.exp (Complex.I * u * (S (φ m) ω : ℂ))) (Q m) :=
      integrable_exp_I_mul hS_sm u
    have hid_Q : charFun ((Q m).map (S (φ m))) u - g =
        (((P (φ m)).real (A (φ m)))⁻¹ : ℝ) •
          ∫ ω in A (φ m), (Complex.exp (Complex.I * u * (S (φ m) ω : ℂ)) - g) ∂(P (φ m)) := by
      have hg_intQ : ∫ _ : Ω (φ m), g ∂(Q m) = g := by simp
      calc charFun ((Q m).map (S (φ m))) u - g
          = ∫ ω, Complex.exp (Complex.I * u * (S (φ m) ω : ℂ)) ∂(Q m) -
              ∫ _ : Ω (φ m), g ∂(Q m) := by
            rw [charFun_apply_real, integral_map hS_sm.aemeasurable (by fun_prop), hg_intQ]
            rw [show (fun ω ↦ Complex.exp ((u : ℂ) * (S (φ m) ω : ℂ) * Complex.I)) =
              fun ω ↦ Complex.exp (Complex.I * u * (S (φ m) ω : ℂ)) by ext; ring_nf]
        _ = ∫ ω, (Complex.exp (Complex.I * u * (S (φ m) ω : ℂ)) - g) ∂(Q m) :=
            (integral_sub hint (integrable_const g)).symm
        _ = (((P (φ m)).real (A (φ m)))⁻¹ : ℝ) •
              ∫ ω in A (φ m), (Complex.exp (Complex.I * u * (S (φ m) ω : ℂ)) - g) ∂(P (φ m)) := by
            dsimp only [Q, ProbabilityTheory.cond]
            rw [integral_smul_measure, ENNReal.toReal_inv]; rfl
    rw [hid_Q, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
    have h1_le_inv : 1 ≤ ((P (φ m)).real (A (φ m)))⁻¹ :=
      (one_le_inv₀ (hp_pos m)).mpr measureReal_le_one
    calc η = 1 * η := (one_mul η).symm
      _ ≤ ((P (φ m)).real (A (φ m)))⁻¹ * F (φ m) :=
          mul_le_mul h1_le_inv (hφ_η m) hη_pos.le (inv_nonneg.mpr measureReal_nonneg)
  obtain ⟨m, hm⟩ := (hcf_lim.eventually (gt_mem_nhds hη_pos)).exists
  exact not_lt_of_ge (hge_η m) hm

/-- **Douc–Moulines conditional characteristic-function martingale array CLT (`L¹(P n)` form)**:
for a square-integrable martingale difference array `ξ` on probability spaces `(P n)` satisfying
`ProbabilityTheory.IsCondLindebergArray ξ ℱ k P` and
`ProbabilityTheory.rowPredictableQuadVar ξ ℱ k P n → σ_sq` in `(P n)`-probability with
`0 ≤ σ_sq`, for every `u : ℝ` the conditional characteristic function given `ℱ n 0` converges in
`L¹(P n)` to `Complex.exp (-(u ^ 2 / 2) * σ_sq)`. -/
theorem IsMartingaleDiffArray.tendsto_integral_norm_condExp_exp_I_mul_sum_sub
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {σ_sq : ℝ}
    (hξ : IsMartingaleDiffArray ξ ℱ k P) (hL : IsCondLindebergArray ξ ℱ k P)
    (hσ_nn : 0 ≤ σ_sq)
    (hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |rowPredictableQuadVar ξ ℱ k P n ω - σ_sq|})
        atTop (𝓝 0))
    (u : ℝ) :
    Tendsto (fun n ↦ ∫ ω, ‖(P n)[fun ω' ↦
        Complex.exp (Complex.I * u * ∑ j ∈ Finset.range (k n), ξ n j ω') | ℱ n 0] ω -
      Complex.exp (-(u ^ 2 / 2) * σ_sq)‖ ∂(P n)) atTop (𝓝 0) := by
  let g : ℂ := Complex.exp (-(u ^ 2 / 2) * σ_sq)
  let φ_row : (n : ℕ) → Ω n → ℂ := fun n ω' ↦
    Complex.exp (Complex.I * u * ((∑ j ∈ Finset.range (k n), ξ n j ω' : ℝ) : ℂ))
  let W : (n : ℕ) → Ω n → ℂ := fun n ↦ (P n)[fun ω' ↦ φ_row n ω' - g | ℱ n 0]
  have hW_sm (n : ℕ) : StronglyMeasurable[ℱ n 0] (W n) := stronglyMeasurable_condExp
  let A₁ : ∀ n, Set (Ω n) := fun n ↦ {ω | 0 ≤ (W n ω).re}
  let A₂ : ∀ n, Set (Ω n) := fun n ↦ {ω | (W n ω).re < 0}
  let A₃ : ∀ n, Set (Ω n) := fun n ↦ {ω | 0 ≤ (W n ω).im}
  let A₄ : ∀ n, Set (Ω n) := fun n ↦ {ω | (W n ω).im < 0}
  have hA₁ (n : ℕ) : MeasurableSet[ℱ n 0] (A₁ n) :=
    (Complex.continuous_re.comp_stronglyMeasurable (hW_sm n)).measurable measurableSet_Ici
  have hA₂ (n : ℕ) : MeasurableSet[ℱ n 0] (A₂ n) :=
    (Complex.continuous_re.comp_stronglyMeasurable (hW_sm n)).measurable measurableSet_Iio
  have hA₃ (n : ℕ) : MeasurableSet[ℱ n 0] (A₃ n) :=
    (Complex.continuous_im.comp_stronglyMeasurable (hW_sm n)).measurable measurableSet_Ici
  have hA₄ (n : ℕ) : MeasurableSet[ℱ n 0] (A₄ n) :=
    (Complex.continuous_im.comp_stronglyMeasurable (hW_sm n)).measurable measurableSet_Iio
  have hlim1 := tendsto_norm_setIntegral_exp_I_mul_sum_sub hξ hL hσ_nn hV_prob u A₁ hA₁
  have hlim2 := tendsto_norm_setIntegral_exp_I_mul_sum_sub hξ hL hσ_nn hV_prob u A₂ hA₂
  have hlim3 := tendsto_norm_setIntegral_exp_I_mul_sum_sub hξ hL hσ_nn hV_prob u A₃ hA₃
  have hlim4 := tendsto_norm_setIntegral_exp_I_mul_sum_sub hξ hL hσ_nn hV_prob u A₄ hA₄
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [add_zero] using ((hlim1.add hlim2).add hlim3).add hlim4)
  have hS_sm : StronglyMeasurable (fun ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω) :=
    Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      hξ.stronglyMeasurable_ambient n (Finset.mem_range.mp hj)
  have hφ_int : Integrable (φ_row n) (P n) := integrable_exp_I_mul hS_sm u
  have hW_ae : (fun ω ↦ (P n)[φ_row n | ℱ n 0] ω - g) =ᵐ[P n] W n := by
    filter_upwards [condExp_sub hφ_int (integrable_const g) (ℱ n 0)] with ω hs
    rw [condExp_const ((ℱ n).le 0) g] at hs; exact hs.symm
  have hW_congr : (fun ω ↦ ‖(P n)[fun ω' ↦ Complex.exp (Complex.I * u *
      ∑ j ∈ Finset.range (k n), ξ n j ω') | ℱ n 0] ω - Complex.exp (-(u ^ 2 / 2) * σ_sq)‖) =ᵐ[P n]
      fun ω ↦ ‖W n ω‖ := by
    filter_upwards [hW_ae] with ω hω
    simpa only [φ_row, g, Complex.ofReal_sum] using congrArg norm hω
  rw [integral_congr_ae hW_congr]
  have hid_set (A : Set (Ω n)) (hAm : MeasurableSet[ℱ n 0] A) :
      ‖∫ ω in A, W n ω ∂(P n)‖ =
        ‖∫ ω in A, (Complex.exp (Complex.I * u * ∑ j ∈ Finset.range (k n), ξ n j ω) -
          Complex.exp (-(u ^ 2 / 2) * σ_sq)) ∂(P n)‖ := by
    rw [show ∫ ω in A, W n ω ∂(P n) = ∫ ω in A, (φ_row n ω - g) ∂(P n) from
      setIntegral_condExp ((ℱ n).le 0) (hφ_int.sub (integrable_const g)) hAm]
  have hfour := integral_norm_le_add_four_sign_sets ((ℱ n).le 0) (hW_sm n) integrable_condExp
  rw [← hid_set (A₁ n) (hA₁ n), ← hid_set (A₂ n) (hA₂ n), ← hid_set (A₃ n) (hA₃ n),
    ← hid_set (A₄ n) (hA₄ n)]
  simpa only [Complex.ofReal_sum, neg_mul] using hfour

/-- **Douc–Moulines conditional characteristic-function martingale array CLT (`(P n)`-probability
form)**: under the hypotheses of
`PaperLib.ProbabilityTheory.IsMartingaleDiffArray.tendsto_integral_norm_condExp_exp_I_mul_sum_sub`,
for every `u : ℝ` and `ε > 0`, the tail probability
`(P n).real {ω | ε ≤ ‖(P n)[exp (I * u * ∑_{j < k n} ξ n j) | ℱ n 0] ω - ...‖}` tends to `0`.
-/
theorem IsMartingaleDiffArray.tendsto_measureReal_norm_condExp_exp_I_mul_sum_sub_ge
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {σ_sq : ℝ}
    (hξ : IsMartingaleDiffArray ξ ℱ k P) (hL : IsCondLindebergArray ξ ℱ k P)
    (hσ_nn : 0 ≤ σ_sq)
    (hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |rowPredictableQuadVar ξ ℱ k P n ω - σ_sq|})
        atTop (𝓝 0))
    (u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖(P n)[fun ω' ↦
        Complex.exp (Complex.I * u * ∑ j ∈ Finset.range (k n), ξ n j ω') | ℱ n 0] ω -
      Complex.exp (-(u ^ 2 / 2) * σ_sq)‖}) atTop (𝓝 0) := by
  have hl1 := IsMartingaleDiffArray.tendsto_integral_norm_condExp_exp_I_mul_sum_sub
    hξ hL hσ_nn hV_prob u
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa only [mul_zero] using hl1.const_mul ε⁻¹)
  exact (le_inv_mul_iff₀ hε).mpr <| mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun _ ↦ norm_nonneg _) (integrable_condExp.sub (integrable_const _)).norm ε

/-- **Douc–Moulines conditional characteristic-function CLT on a fixed probability space (`L¹(P)`
form)**: specialization of
`PaperLib.ProbabilityTheory.IsMartingaleDiffArray.tendsto_integral_norm_condExp_exp_I_mul_sum_sub`
phrased with `MeasureTheory.TendstoInMeasure P`. -/
theorem tendsto_integral_norm_condExp_exp_I_mul_sum_of_tendstoInMeasure
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → ℕ → Ω → ℝ} {ℱ : ℕ → Filtration ℕ mΩ} {k : ℕ → ℕ} {σ_sq : ℝ}
    (hξ : IsMartingaleDiffArray ξ ℱ k (fun _ ↦ P))
    (hL : IsCondLindebergArray ξ ℱ k (fun _ ↦ P)) (hσ_nn : 0 ≤ σ_sq)
    (hV : TendstoInMeasure P (rowPredictableQuadVar ξ ℱ k (fun _ ↦ P)) atTop (fun _ ↦ σ_sq))
    (u : ℝ) :
    Tendsto (fun n ↦ ∫ ω, ‖P[fun ω' ↦
        Complex.exp (Complex.I * u * ∑ j ∈ Finset.range (k n), ξ n j ω') | ℱ n 0] ω -
      Complex.exp (-(u ^ 2 / 2) * σ_sq)‖ ∂P) atTop (𝓝 0) :=
  IsMartingaleDiffArray.tendsto_integral_norm_condExp_exp_I_mul_sum_sub hξ hL hσ_nn
    (fun ε hε ↦ by
      simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero, Real.dist_eq] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
          ((tendstoInMeasure_iff_dist.mp hV) ε hε)) u

/-- **Douc–Moulines conditional characteristic-function CLT on a fixed probability space
(`TendstoInMeasure` form)**: under the hypotheses of
`PaperLib.ProbabilityTheory.tendsto_integral_norm_condExp_exp_I_mul_sum_of_tendstoInMeasure`, the
`ℱ n 0`-conditional characteristic function converges to `Complex.exp (-(u ^ 2 / 2) * σ_sq)` in
`P`-measure. -/
theorem tendstoInMeasure_condExp_exp_I_mul_sum_of_condLindeberg
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → ℕ → Ω → ℝ} {ℱ : ℕ → Filtration ℕ mΩ} {k : ℕ → ℕ} {σ_sq : ℝ}
    (hξ : IsMartingaleDiffArray ξ ℱ k (fun _ ↦ P))
    (hL : IsCondLindebergArray ξ ℱ k (fun _ ↦ P)) (hσ_nn : 0 ≤ σ_sq)
    (hV : TendstoInMeasure P (rowPredictableQuadVar ξ ℱ k (fun _ ↦ P)) atTop (fun _ ↦ σ_sq))
    (u : ℝ) :
    TendstoInMeasure P
      (fun n ω ↦ P[fun ω' ↦
        Complex.exp (Complex.I * u * ∑ j ∈ Finset.range (k n), ξ n j ω') | ℱ n 0] ω)
      atTop (fun _ ↦ Complex.exp (-(u ^ 2 / 2) * σ_sq)) := by
  rw [tendstoInMeasure_iff_dist]; intro ε hε
  have hl1 := tendsto_integral_norm_condExp_exp_I_mul_sum_of_tendstoInMeasure hξ hL hσ_nn hV u
  have hreal : Tendsto (fun n ↦ P.real {ω | ε ≤ ‖P[fun ω' ↦
      Complex.exp (Complex.I * u * ∑ j ∈ Finset.range (k n), ξ n j ω') | ℱ n 0] ω -
      Complex.exp (-(u ^ 2 / 2) * σ_sq)‖}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (by simpa only [mul_zero] using hl1.const_mul ε⁻¹)
    exact (le_inv_mul_iff₀ hε).mpr <| mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _) (integrable_condExp.sub (integrable_const _)).norm ε
  refine (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal :
      Tendsto (fun n ↦ ENNReal.ofReal (P.real {ω | ε ≤ ‖P[fun ω' ↦
          Complex.exp (Complex.I * u * ∑ j ∈ Finset.range (k n), ξ n j ω') | ℱ n 0] ω -
        Complex.exp (-(u ^ 2 / 2) * σ_sq)‖})) atTop (𝓝 0)).congr fun n ↦ ?_
  rw [MeasureTheory.ofReal_measureReal]; congr 1; ext ω; simp [dist_eq_norm]

end DoucMoulinesCondCharFun

/-! ### Separation and Index-Convergence Sharpness Theorems -/

section Witnesses

/-- Separation between locally square-integrable martingale difference sequences and adapted `L²`
sequences on `(ℝ, rademacherMeasure)` under `rademacherStepFiltration`: there exist a non-constant
locally square-integrable martingale difference sequence and an adapted `L²` sequence failing
`ProbabilityTheory.IsLocallySqIntegrableMartingaleDiff`. -/
theorem exists_isLocallySqIntegrableMartingaleDiff_and_not :
    Nontrivial ℝ ∧
      ∃ (P : Measure ℝ) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℝ))
        (d v d' v' : ℕ → ℝ → ℝ),
        IsProbabilityMeasure P ∧
        IsLocallySqIntegrableMartingaleDiff d v ℱ P ∧
        (∃ x y : ℝ, d 0 x ≠ d 0 y) ∧
        (∀ j, StronglyMeasurable[ℱ (j + 1)] (d' j) ∧ StronglyMeasurable[ℱ j] (v' j) ∧
          (∀ x, 0 ≤ v' j x) ∧ MemLp (d' j) 2 P) ∧
        ¬ IsLocallySqIntegrableMartingaleDiff d' v' ℱ P := by
  let μ := TauCeti.Probability.rademacherMeasure
  let M : ℕ → ℝ → ℝ := fun j x ↦ if j = 0 then 0 else x
  have hM_mg : Martingale M rademacherStepFiltration μ := by
    refine martingale_of_condExp_sub_eq_zero_nat
      (fun j ↦ by cases j with
        | zero => rw [rademacherStepFiltration_zero]; exact stronglyMeasurable_const
        | succ _ => rw [rademacherStepFiltration_succ]; exact stronglyMeasurable_id)
      (fun _ ↦ TauCeti.Probability.integrable_rademacherMeasure _) fun j ↦ ?_
    cases j with
    | zero =>
      have hsub : M 1 - M 0 = id := by ext x; simp [M]
      rw [hsub, rademacherStepFiltration_zero, condExp_bot]
      have h0 : ∫ x, x ∂μ = 0 := TauCeti.Probability.integral_id_rademacherMeasure
      exact .of_forall fun _ ↦ h0
    | succ j =>
      rw [show M (j + 2) - M (j + 1) = 0 by ext x; simp [M], condExp_zero]
  have hM_lp (j : ℕ) : MemLp (M j) 2 μ :=
    (memLp_two_iff_integrable_sq
      ((hM_mg.stronglyMeasurable j).mono (rademacherStepFiltration.le j)).aestronglyMeasurable).mpr
      (TauCeti.Probability.integrable_rademacherMeasure _)
  let d : ℕ → ℝ → ℝ := fun j x ↦ M (j + 1) x - M j x
  let v : ℕ → ℝ → ℝ := fun j x ↦ max 0 (μ[fun x' ↦ (M (j + 1) x' - M j x') ^ 2 |
    rademacherStepFiltration j] x)
  let d' : ℕ → ℝ → ℝ := fun _ _ ↦ 1
  have hnot : ¬ IsLocallySqIntegrableMartingaleDiff d' d' rademacherStepFiltration μ := by
    intro h
    have hcond := h.condExp_indicator_ae_eq_zero (j := 0) (G := Set.univ) (B := 1)
      MeasurableSet.univ (fun _ _ ↦ le_rfl)
    rw [show Set.univ.indicator (d' 0) = fun _ : ℝ ↦ (1 : ℝ) by ext; simp [d'],
      rademacherStepFiltration_zero, condExp_const bot_le] at hcond
    have hint : ∫ _ : ℝ, (1 : ℝ) ∂μ = ∫ _ : ℝ, (0 : ℝ) ∂μ := integral_congr_ae hcond
    simp at hint
  exact ⟨inferInstance, μ, rademacherStepFiltration, d, v, d', d', inferInstance,
    isLocallySqIntegrableMartingaleDiff_of_martingale hM_mg hM_lp,
    ⟨1, -1, by norm_num [d, M]⟩,
    fun _ ↦ ⟨stronglyMeasurable_const, stronglyMeasurable_const, fun _ ↦ zero_le_one,
      memLp_const 1⟩, hnot⟩

private noncomputable def radProdMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure

private instance instIsProbabilityMeasureRadProdMeasure : IsProbabilityMeasure radProdMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦
    TauCeti.Probability.rademacherMeasure))

private noncomputable def radNatFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  Filtration.natural (fun j (ω : ℕ → ℝ) ↦ ω j) fun j ↦ (measurable_pi_apply j).stronglyMeasurable

private noncomputable def radShiftedFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq j := match j with | 0 => ⊥ | j + 1 => radNatFiltration j
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ _ => cases j with | zero => omega | succ _ =>
      exact radNatFiltration.mono (Nat.le_of_succ_le_succ hij)
  le' j := by cases j with | zero => exact bot_le | succ j => exact radNatFiltration.le j

private lemma radProd_walk_props :
    let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
    let M : ℕ → (ℕ → ℝ) → ℝ := fun m ω ↦ ∑ j ∈ Finset.range m, X j ω
    iIndepFun X radProdMeasure ∧
      (∀ j, MeasurePreserving (X j) radProdMeasure TauCeti.Probability.rademacherMeasure) ∧
      (∀ j, ∀ᵐ ω ∂radProdMeasure, X j ω ^ 2 = 1) ∧
      (∀ j, MemLp (X j) 2 radProdMeasure) ∧
      (∀ j, ∫ ω, X j ω ∂radProdMeasure = 0) ∧
      (∀ j, StronglyMeasurable[radShiftedFiltration (j + 1)] (X j)) ∧
      (∀ j, radProdMeasure[X j | radShiftedFiltration j] =ᵐ[radProdMeasure] 0) ∧
      Martingale M radShiftedFiltration radProdMeasure ∧
      (∀ m, MemLp (M m) 2 radProdMeasure) ∧
      Tendsto (fun m : ℕ ↦ (∫ ω, (M m ω) ^ 2 ∂radProdMeasure) / (m : ℝ)) atTop (𝓝 1) ∧
      TendstoInDistribution (fun (m : ℕ) ω ↦ (√(m : ℝ))⁻¹ * M m ω) atTop (id : ℝ → ℝ)
        (fun _ ↦ radProdMeasure) (gaussianReal 0 1) := by
  intro X M
  -- Step 1: Coordinate independence, identical Rademacher marginals, moments, and filtration laws.
  have hX_sm (j : ℕ) : StronglyMeasurable (X j) := (measurable_pi_apply j).stronglyMeasurable
  have hind : iIndepFun X radProdMeasure :=
    TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  have hmp (j : ℕ) : MeasurePreserving (X j) radProdMeasure TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval_infinitePi _ j
  have hident (j : ℕ) : IdentDistrib (X j) (X 0) radProdMeasure radProdMeasure :=
    Measure.identDistrib_eval_infinitePi TauCeti.Probability.rademacherMeasure j 0
  have hX_sq_ae (j : ℕ) : ∀ᵐ ω ∂radProdMeasure, X j ω ^ 2 = 1 :=
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmp j).map_eq).mono
      fun _ hω ↦ by rcases hω with h | h <;> simp [h]
  have hX_mem (j : ℕ) : MemLp (X j) 2 radProdMeasure :=
    (memLp_two_iff_integrable_sq (hX_sm j).aestronglyMeasurable).mpr
      ((integrable_const (1 : ℝ)).congr ((hX_sq_ae j).mono fun _ h ↦ h.symm))
  have hX_mean (j : ℕ) : ∫ ω, X j ω ∂radProdMeasure = 0 := by
    have hm := integral_map (μ := radProdMeasure) (φ := X j) (measurable_pi_apply j).aemeasurable
      (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable
    rw [(hmp j).map_eq] at hm; exact hm.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  -- Step 2: Construct the shifted-filtration martingale `M`, linear `L²` growth, and CLT limit.
  have hX_sm_ℱ (j : ℕ) : StronglyMeasurable[radShiftedFiltration (j + 1)] (X j) :=
    ((comap_measurable (X j)).mono (le_iSup₂ (f := fun i (_ : i ≤ j) ↦
      MeasurableSpace.comap (X i) inferInstance) j le_rfl) le_rfl).stronglyMeasurable
  have hcondX (j : ℕ) : radProdMeasure[X j | radShiftedFiltration j] =ᵐ[radProdMeasure] 0 := by
    cases j with
    | zero =>
      change radProdMeasure[X 0 | ⊥] =ᵐ[radProdMeasure] 0
      rw [condExp_bot, hX_mean 0]; rfl
    | succ j =>
      change radProdMeasure[X (j + 1) | radNatFiltration j] =ᵐ[radProdMeasure] 0
      exact (hind.condExp_natural_ae_eq_of_lt hX_sm (Nat.lt_succ_self j)).trans
        (.of_forall fun _ ↦ hX_mean (j + 1))
  have hM_lp (m : ℕ) : MemLp (M m) 2 radProdMeasure := memLp_finsetSum _ fun j _ ↦ hX_mem j
  have hM_sub (j : ℕ) : M (j + 1) - M j = X j := by ext ω; simp [M, Finset.sum_range_succ]
  have hM_mg : Martingale M radShiftedFiltration radProdMeasure :=
    martingale_of_condExp_sub_eq_zero_nat
      (fun m ↦ Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
        (hX_sm_ℱ j).mono (radShiftedFiltration.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj))))
      (fun m ↦ (hM_lp m).integrable one_le_two) fun j ↦ hM_sub j ▸ hcondX j
  have hM_int_sq (m : ℕ) : ∫ ω, (M m ω) ^ 2 ∂radProdMeasure = (m : ℝ) := by
    induction m with
    | zero => simp [M]
    | succ m ih =>
      have horth := integral_sub_sq_eq_of_martingale hM_mg (Nat.le_succ m)
        (hM_lp m) (hM_lp (m + 1))
      have h1 : ∫ ω, (M (m + 1) ω - M m ω) ^ 2 ∂radProdMeasure = 1 := by
        rw [show (fun ω ↦ (M (m + 1) ω - M m ω) ^ 2) = fun ω ↦ X m ω ^ 2 by
          ext ω; rw [← Pi.sub_apply, hM_sub]]
        exact (integral_congr_ae (hX_sq_ae m)).trans (by simp)
      rw [Nat.cast_succ]; linarith
  have hsq : Tendsto (fun m : ℕ ↦ (∫ ω, (M m ω) ^ 2 ∂radProdMeasure) / (m : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' <| (eventually_ge_atTop 1).mono fun m hm ↦ by
      dsimp only; rw [hM_int_sq m, div_self (Nat.cast_ne_zero.mpr (by omega))]
  have hX_var : Var[X 0; radProdMeasure] = 1 := by
    rw [variance_eq_integral (hX_mem 0).aemeasurable, hX_mean 0]
    simp only [sub_zero]; exact (integral_congr_ae (hX_sq_ae 0)).trans (by simp)
  have hMZ_inv : TendstoInDistribution (fun (m : ℕ) ω ↦ (√(m : ℝ))⁻¹ * M m ω) atTop
      (id : ℝ → ℝ) (fun _ ↦ radProdMeasure) (gaussianReal 0 1) := by
    have hZ_law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 Var[X 0; radProdMeasure].toNNReal)
        (gaussianReal 0 1) := by rw [hX_var, Real.toNNReal_one]; exact HasLaw.id
    simpa [M, hX_mean 0] using tendstoInDistribution_inv_sqrt_mul_sum_sub hZ_law (hX_mem 0) hind
      hident
  exact ⟨hind, hmp, hX_sq_ae, hX_mem, hX_mean, hX_sm_ℱ, hcondX, hM_mg, hM_lp, hsq, hMZ_inv⟩

private lemma radProd_measureReal_pos_eq_half :
    radProdMeasure.real {ω | 0 < ω 0} = 1 / 2 ∧ radProdMeasure.real {ω | ω 0 ≤ 0} = 1 / 2 := by
  have hmp0 := radProd_walk_props.2.1 0
  have h1 : radProdMeasure.real {ω | 0 < ω 0} = 1 / 2 := by
    rw [Measure.real, show {ω : ℕ → ℝ | 0 < ω 0} = (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' Set.Ioi 0 from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi, hmp0.map_eq,
      TauCeti.Probability.rademacherMeasure_eq]
    norm_num [Set.mem_Ioi]
  have h2 : radProdMeasure.real {ω | ω 0 ≤ 0} = 1 / 2 := by
    rw [Measure.real, show {ω : ℕ → ℝ | ω 0 ≤ 0} = (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' Set.Iic 0 from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Iic, hmp0.map_eq,
      TauCeti.Probability.rademacherMeasure_eq]
    norm_num [Set.mem_Iic]
  exact ⟨h1, h2⟩

-- Rademacher product example illustrating random-index square-integrable and locally
-- square-integrable martingale weak convergence together with Douc–Moulines `L¹` conditional
-- characteristic-function convergence given a non-trivial initial σ-algebra.
example :
    Nontrivial (ℕ → ℝ) ∧ Nontrivial ℝ ∧
      ∃ (P : ProbabilityMeasure (ℕ → ℝ)) (ℱ ℱ' : Filtration ℕ inferInstance)
        (M : ℕ → (ℕ → ℝ) → ℝ) (d v : ℕ → (ℕ → ℝ) → ℝ) (τ : ℕ → (ℕ → ℝ) → ℕ)
        (ξ : ℕ → ℕ → (ℕ → ℝ) → ℝ),
        ℱ' 0 ≠ ⊥ ∧
        Martingale M ℱ (P : Measure (ℕ → ℝ)) ∧ (∀ m, MemLp (M m) 2 (P : Measure (ℕ → ℝ))) ∧
        IsLocallySqIntegrableMartingaleDiff d v ℱ (P : Measure (ℕ → ℝ)) ∧
        (∀ n, ∃ ω₁ ω₂, τ n ω₁ ≠ τ n ω₂) ∧
        TendstoInMeasure (P : Measure (ℕ → ℝ)) (fun (n : ℕ) ω ↦ (τ n ω : ℝ) / (n : ℝ))
          atTop (fun _ ↦ 2) ∧
        TendstoInDistribution (fun (n : ℕ) ω ↦ (√((n : ℝ) * 2))⁻¹ * M (τ n ω) ω) atTop
          (id : ℝ → ℝ) (fun _ ↦ (P : Measure (ℕ → ℝ))) (gaussianReal 0 1) ∧
        TendstoInDistribution (fun (n : ℕ) ω ↦ (√(τ n ω : ℝ))⁻¹ * ∑ j ∈ Finset.range (τ n ω),
          d j ω) atTop (id : ℝ → ℝ) (fun _ ↦ (P : Measure (ℕ → ℝ))) (gaussianReal 0 1) ∧
        (∀ u : ℝ, Tendsto (fun n ↦ ∫ ω, ‖(P : Measure (ℕ → ℝ))[fun ω' ↦
            Complex.exp (Complex.I * u * ∑ j ∈ Finset.range (n + 1), ξ n j ω') | ℱ' 0] ω -
          Complex.exp (-(u ^ 2 / 2) * 1)‖ ∂(P : Measure (ℕ → ℝ))) atTop (𝓝 0)) := by
  classical
  -- Step 1: Extract Rademacher walk properties and verify local square-integrability with `v ≡ 1`.
  obtain ⟨hind, hmp, hX_sq_ae, hX_mem, hX_mean, hX_sm_ℱ, hcondX, hM_mg, hM_lp, hsq, hMZ_inv⟩ :=
    radProd_walk_props
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  let v : ℕ → (ℕ → ℝ) → ℝ := fun _ _ ↦ 1
  have hdv : IsLocallySqIntegrableMartingaleDiff X v radShiftedFiltration radProdMeasure := by
    refine ⟨hX_sm_ℱ, fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ zero_le_one,
      fun j G _ hG _ ↦ ?_⟩
    have hG_amb : MeasurableSet G := radShiftedFiltration.le j _ hG
    refine ⟨(hX_mem j).mono ((hX_mem j).aestronglyMeasurable.indicator hG_amb)
        (.of_forall fun _ ↦ norm_indicator_le_norm_self _ _),
      (condExp_indicator ((hX_mem j).integrable one_le_two) hG).trans
        ((hcondX j).indicator.trans (.of_forall fun _ ↦ by simp)), ?_⟩
    have hsq_eq : (fun ω ↦ (G.indicator (X j) ω) ^ 2) =ᵐ[radProdMeasure] G.indicator (v j) :=
      (hX_sq_ae j).mono fun ω hω ↦ by
        by_cases hmem : ω ∈ G
        · simp only [Set.indicator_of_mem hmem, v]; exact hω
        · simp [Set.indicator_of_notMem hmem]
    exact (condExp_congr_ae hsq_eq).trans (EventuallyEq.of_eq (condExp_of_stronglyMeasurable
      (radShiftedFiltration.le j) ((@stronglyMeasurable_const _ _ (radShiftedFiltration j) _
        (1 : ℝ)).indicator hG) ((integrable_const (1 : ℝ)).indicator hG_amb)))
  have hv_prob : TendstoInMeasure radProdMeasure
      (fun (m : ℕ) ω ↦ (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, v j ω) atTop (fun _ ↦ 1) := by
    rw [tendstoInMeasure_iff_dist]; intro ε hε
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only
    rw [show {ω : ℕ → ℝ | ε ≤ dist ((m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, v j ω) 1} = ∅ by
      ext ω; simp [v, hm0, not_le_of_gt hε], measure_empty]
  -- Step 2: Define genuinely random indices `τ n ω = 2n + 1_{ω 0 > 0}` with `τ n / n → 2`.
  let τ : ℕ → (ℕ → ℝ) → ℕ := fun n ω ↦ 2 * n + if 0 < ω 0 then 1 else 0
  have hτ_meas (n : ℕ) : AEMeasurable (τ n) radProdMeasure :=
    ((Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply 0))
      measurable_const measurable_const).const_add (2 * n)).aemeasurable
  have hτ_prob : TendstoInMeasure radProdMeasure (fun (n : ℕ) ω ↦ (τ n ω : ℝ) / (n : ℝ))
      atTop (fun _ ↦ 2) := by
    rw [tendstoInMeasure_iff_dist]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop (N + 1)).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h1n : 1 / (n : ℝ) < ε :=
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)).trans_lt hN
    have hemp : {ω : ℕ → ℝ | ε ≤ dist ((τ n ω : ℝ) / (n : ℝ)) 2} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, Real.dist_eq]
      have hle : |(τ n ω : ℝ) / (n : ℝ) - 2| ≤ 1 / (n : ℝ) := by
        dsimp only [τ]; split_ifs
        · push_cast
          have hid : (2 * (n : ℝ) + 1) / (n : ℝ) - 2 = 1 / (n : ℝ) := by
            field_simp [hn_pos.ne']; ring
          rw [hid, abs_of_pos (by positivity)]
        · push_cast
          have hid : 2 * (n : ℝ) / (n : ℝ) - 2 = 0 := by field_simp [hn_pos.ne']; ring
          rw [add_zero, hid, abs_zero]; positivity
      exact hle.trans_lt h1n
    dsimp only; rw [hemp, measure_empty]
  -- Step 3: Verify `radNatFiltration 0 ≠ ⊥` and the conditional Lindeberg CLT array hypotheses.
  have hℱ'0_ne_bot : radNatFiltration 0 ≠ ⊥ := by
    intro hbot
    have hSm : MeasurableSet[radNatFiltration 0] {ω : ℕ → ℝ | 0 < ω 0} :=
      ((comap_measurable (X 0)).mono (le_iSup₂ (f := fun i (_ : i ≤ 0) ↦
        MeasurableSpace.comap (X i) inferInstance) 0 le_rfl) le_rfl) measurableSet_Ioi
    rw [hbot, MeasurableSpace.measurableSet_bot_iff] at hSm
    have hhalf := radProd_measureReal_pos_eq_half.1
    rcases hSm with hemp | huniv
    · rw [hemp, measureReal_empty] at hhalf; norm_num at hhalf
    · rw [huniv, probReal_univ] at hhalf; norm_num at hhalf
  let ξ : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun n j ω ↦ (√((n : ℝ) + 1))⁻¹ * X (j + 1) ω
  have hX_sm (j : ℕ) : StronglyMeasurable (X j) := (measurable_pi_apply j).stronglyMeasurable
  have hmda : IsMartingaleDiffArray ξ (fun _ ↦ radNatFiltration) (fun n ↦ n + 1)
      (fun _ ↦ radProdMeasure) :=
    isMartingaleDiffArray_iff.mpr fun n j _ ↦ by
      have hsm1 : StronglyMeasurable[radNatFiltration (j + 1)] (X (j + 1)) :=
        ((comap_measurable (X (j + 1))).mono (le_iSup₂ (f := fun i (_ : i ≤ j + 1) ↦
          MeasurableSpace.comap (X i) inferInstance) (j + 1) le_rfl) le_rfl).stronglyMeasurable
      have hcond_j : radProdMeasure[X (j + 1) | radNatFiltration j] =ᵐ[radProdMeasure] 0 :=
        (hind.condExp_natural_ae_eq_of_lt hX_sm (Nat.lt_succ_self j)).trans
          (.of_forall fun _ ↦ hX_mean (j + 1))
      refine ⟨hsm1.const_mul _, (hX_mem (j + 1)).const_mul _,
        ((hX_mem (j + 1)).integrable one_le_two).const_mul _, ?_⟩
      filter_upwards [condExp_smul (μ := radProdMeasure) (√((n : ℝ) + 1))⁻¹ (X (j + 1))
        (radNatFiltration j), hcond_j] with ω h1 h2
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2
      change radProdMeasure[(√((n : ℝ) + 1))⁻¹ • X (j + 1) | radNatFiltration j] ω = 0
      rw [h1, h2, mul_zero]
  have hL : IsCondLindebergArray ξ (fun _ ↦ radNatFiltration) (fun n ↦ n + 1)
      (fun _ ↦ radProdMeasure) := by
    refine IsUncondLindebergArray.isCondLindebergArray
      (isUncondLindebergArray_iff.mpr fun ε hε ↦ ?_)
    have hsqrt : Tendsto (fun n : ℕ ↦ (√((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine tendsto_const_nhds.congr' ((hsqrt.eventually (gt_mem_nhds hε)).mono fun n hn ↦ ?_)
    symm
    refine Finset.sum_eq_zero fun j _ ↦ setIntegral_measure_zero _ ?_
    rw [show {ω | ε < |ξ n j ω|} = {ω | ¬ |ξ n j ω| ≤ ε} by ext; simp [not_le]]
    refine ae_iff.mp ?_
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (hmp (j + 1)).map_eq] with ω hω
    simp only [ξ, abs_mul, abs_of_pos (by positivity : 0 < (√((n : ℝ) + 1))⁻¹)]
    rcases hω with h | h <;> simpa [X, h] using hn.le
  have hV_tm : TendstoInMeasure radProdMeasure
      (rowPredictableQuadVar ξ (fun _ ↦ radNatFiltration) (fun n ↦ n + 1)
        (fun _ ↦ radProdMeasure)) atTop (fun _ ↦ 1) := by
    rw [tendstoInMeasure_iff_dist]; intro ε hε
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hall : ∀ j : Fin (n + 1), ∀ᵐ ω ∂radProdMeasure,
        (radProdMeasure[fun ω' ↦ ξ n j.1 ω' ^ 2 | radNatFiltration j.1]) ω =
          ((n : ℝ) + 1)⁻¹ := fun j ↦ by
      have hsq' : (fun ω' ↦ ξ n j.1 ω' ^ 2) =ᵐ[radProdMeasure] fun _ ↦ ((n : ℝ) + 1)⁻¹ :=
        (hX_sq_ae (j.1 + 1)).mono fun ω hω ↦ by
          dsimp only [ξ]; rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), hω, mul_one]
      filter_upwards [condExp_congr_ae (m := radNatFiltration j.1) hsq'] with ω hω
      rwa [condExp_const (radNatFiltration.le j.1)] at hω
    have hV_ae : rowPredictableQuadVar ξ (fun _ ↦ radNatFiltration) (fun n ↦ n + 1)
        (fun _ ↦ radProdMeasure) n =ᵐ[radProdMeasure] fun _ ↦ 1 := by
      filter_upwards [eventually_all.mpr hall] with ω hω
      rw [rowPredictableQuadVar_def]
      calc ∑ j ∈ Finset.range (n + 1), (radProdMeasure[fun ω' ↦ ξ n j ω' ^ 2 |
            radNatFiltration j]) ω
          = ∑ _ ∈ Finset.range (n + 1), ((n : ℝ) + 1)⁻¹ :=
            Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add_one,
              mul_inv_cancel₀ (by positivity)]
    have hae : radProdMeasure {ω | ε ≤ dist (rowPredictableQuadVar ξ (fun _ ↦ radNatFiltration)
        (fun n ↦ n + 1) (fun _ ↦ radProdMeasure) n ω) 1} = radProdMeasure (∅ : Set (ℕ → ℝ)) :=
      measure_congr ((hV_ae).mono fun _ hω ↦ by simp [hω, not_le_of_gt hε])
    rw [hae, measure_empty]
  let Pprob : ProbabilityMeasure (ℕ → ℝ) := ⟨radProdMeasure, inferInstance⟩
  exact ⟨inferInstance, inferInstance, Pprob, radShiftedFiltration, radNatFiltration, _, X, v, τ,
    ξ, hℱ'0_ne_bot, hM_mg, hM_lp, hdv,
    fun n ↦ ⟨fun _ ↦ 1, fun _ ↦ -1, by dsimp only [τ]; norm_num⟩, hτ_prob,
    tendstoInDistribution_inv_sqrt_mul_martingale_comp_randomIndex hM_mg hM_lp
      (by simpa only [inv_mul_eq_div] using hMZ_inv) hsq zero_lt_two hτ_meas hτ_prob,
    tendstoInDistribution_inv_sqrt_randomIndex_mul_stopped_martingaleDiff hdv hMZ_inv hv_prob
      zero_lt_two hτ_meas hτ_prob,
    fun u ↦ tendsto_integral_norm_condExp_exp_I_mul_sum_of_tendstoInMeasure hmda hL zero_le_one
      hV_tm u⟩

/-- **Sharpness of in-measure index convergence**: on `(ℕ → ℝ)` equipped with the Rademacher
product probability measure, there exist a square-integrable martingale `M` with
`M n / √n → gaussianReal 0 1` in distribution and `(∫ (M n)² ∂P) / n → 1`, together with
measurable random indices `τ n` satisfying `∫ (τ n ω : ℝ) / n ∂P → 1 > 0` (`𝔼[τ_n / n] = 1` for
every `n ≥ 1`) but failing `τ n / n → 1` in `P`-measure, for which
`(√((n : ℝ) * 1))⁻¹ * M (τ n ω) ω` does **not** converge in distribution to `gaussianReal 0 1`. -/
theorem exists_martingale_expectation_randomIndex_not_tendstoInDistribution :
    Nontrivial (ℕ → ℝ) ∧ Nontrivial ℝ ∧
      ∃ (P : ProbabilityMeasure (ℕ → ℝ)) (ℱ : Filtration ℕ inferInstance)
        (M : ℕ → (ℕ → ℝ) → ℝ) (τ : ℕ → (ℕ → ℝ) → ℕ),
        Martingale M ℱ (P : Measure (ℕ → ℝ)) ∧ (∀ n, MemLp (M n) 2 (P : Measure (ℕ → ℝ))) ∧
        TendstoInDistribution (fun (n : ℕ) ω ↦ M n ω / √(n : ℝ)) atTop
          (id : ℝ → ℝ) (fun _ ↦ (P : Measure (ℕ → ℝ))) (gaussianReal 0 1) ∧
        Tendsto (fun n : ℕ ↦ (∫ ω, (M n ω) ^ 2 ∂(P : Measure (ℕ → ℝ))) / (n : ℝ)) atTop (𝓝 1) ∧
        (∀ n, AEMeasurable (τ n) (P : Measure (ℕ → ℝ))) ∧
        Tendsto (fun n : ℕ ↦ ∫ ω, ((τ n ω : ℝ) / (n : ℝ)) ∂(P : Measure (ℕ → ℝ))) atTop (𝓝 1) ∧
        ¬ TendstoInMeasure (P : Measure (ℕ → ℝ)) (fun (n : ℕ) ω ↦ (τ n ω : ℝ) / (n : ℝ))
          atTop (fun _ ↦ 1) ∧
        ¬ TendstoInDistribution (fun (n : ℕ) ω ↦ (√((n : ℝ) * 1))⁻¹ * M (τ n ω) ω) atTop
          (id : ℝ → ℝ) (fun _ ↦ (P : Measure (ℕ → ℝ))) (gaussianReal 0 1) := by
  classical
  -- Step 1: Extract Rademacher walk properties and define `τ n ω = 2n * 1_{ω 0 > 0}`.
  obtain ⟨_, _, _, _, _, _, _, hM_mg, hM_lp, hsq, hMZ_inv⟩ := radProd_walk_props
  obtain ⟨hP_pos, hP_nonpos⟩ := radProd_measureReal_pos_eq_half
  let A_pos : Set (ℕ → ℝ) := {ω | 0 < ω 0}
  let A_nonpos : Set (ℕ → ℝ) := {ω | ω 0 ≤ 0}
  have hAp_meas : MeasurableSet A_pos := measurableSet_lt measurable_const (measurable_pi_apply 0)
  let τ : ℕ → (ℕ → ℝ) → ℕ := fun n ω ↦ if 0 < ω 0 then 2 * n else 0
  have hτ_aem (n : ℕ) : AEMeasurable (τ n) radProdMeasure :=
    (Measurable.ite hAp_meas measurable_const measurable_const).aemeasurable
  have hτ_exp : Tendsto (fun n : ℕ ↦ ∫ ω, ((τ n ω : ℝ) / (n : ℝ)) ∂radProdMeasure) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfn : (fun ω : ℕ → ℝ ↦ (τ n ω : ℝ) / (n : ℝ)) = A_pos.indicator (fun _ ↦ 2) := by
      ext ω; dsimp only [τ, A_pos]
      by_cases hω : 0 < ω 0
      · rw [ite_eq_left hω, Set.indicator_of_mem hω]; push_cast; field_simp [hn0]
      · rw [ite_eq_right hω, Set.indicator_of_notMem hω]; simp
    dsimp only
    rw [hfn, integral_indicator hAp_meas, setIntegral_const, smul_eq_mul, hP_pos]; norm_num
  -- Step 2: Show `τ n / n` fails in-measure convergence to `1` on `A_nonpos`.
  have hnot_prob : ¬ TendstoInMeasure radProdMeasure
      (fun (n : ℕ) ω ↦ (τ n ω : ℝ) / (n : ℝ)) atTop (fun _ ↦ 1) := by
    intro htm
    have hreal : Tendsto (fun n : ℕ ↦ radProdMeasure.real {ω | (1 / 2 : ℝ) ≤
        dist ((τ n ω : ℝ) / (n : ℝ)) 1}) atTop (𝓝 0) := by
      simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
          ((tendstoInMeasure_iff_dist.mp htm) (1 / 2) (by norm_num))
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hreal.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
    have hsub : A_nonpos ⊆ {ω | (1 / 2 : ℝ) ≤ dist ((τ (N + 1) ω : ℝ) / ((N + 1 : ℕ) : ℝ)) 1} :=
      fun ω (hω : ω 0 ≤ 0) ↦ by
        simp only [Set.mem_ofPred_eq, τ, ite_eq_right (not_lt.mpr hω), Real.dist_eq]; norm_num
    linarith [measureReal_mono (μ := radProdMeasure) hsub, hN (N + 1) (Nat.le_add_right N 1),
      hP_nonpos]
  -- Step 3: Show `(n * 1)⁻¹/² * M (τ n)` places mass `≥ 1 / 2` at `0`, ruling out Gaussian limit.
  let M : ℕ → (ℕ → ℝ) → ℝ := fun m ω ↦ ∑ j ∈ Finset.range m, ω j
  have hnot_clt : ¬ TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√((n : ℝ) * 1))⁻¹ * M (τ n ω) ω) atTop
      (id : ℝ → ℝ) (fun _ ↦ radProdMeasure) (gaussianReal 0 1) := by
    intro htd
    have hnull : NullSingletonClass (((gaussianReal 0 1).map (id : ℝ → ℝ) : Measure ℝ)) := by
      rw [Measure.map_id]; exact nullSingletonClass_gaussianReal one_ne_zero
    let μG : ProbabilityMeasure ℝ := ⟨(gaussianReal 0 1).map (id : ℝ → ℝ), inferInstance⟩
    have hnull' : NullSingletonClass (μG : Measure ℝ) := hnull
    let μs : ℕ → ProbabilityMeasure ℝ :=
      fun n ↦ ⟨radProdMeasure.map (fun ω ↦ (√((n : ℝ) * 1))⁻¹ * M (τ n ω) ω), inferInstance⟩
    obtain ⟨η, hη_pos, hev⟩ :=
      ProbabilityMeasure.eventually_forall_measureReal_Icc_lt_of_tendsto (l := atTop)
        (μ := μG) (μs := μs) htd.tendsto (ε := 1 / 4) (by norm_num)
    obtain ⟨n, hn⟩ := hev.exists
    have h0 := hn 0; simp only [μs, ProbabilityMeasure.coe_mk, zero_sub, zero_add] at h0
    have hmap_eq : (radProdMeasure.map (fun ω ↦ (√((n : ℝ) * 1))⁻¹ * M (τ n ω) ω)).real
        (Set.Icc (-η) η) = radProdMeasure.real
        ((fun ω ↦ (√((n : ℝ) * 1))⁻¹ * M (τ n ω) ω) ⁻¹' Set.Icc (-η) η) :=
      map_measureReal_apply_of_aemeasurable (htd.forall_aemeasurable n) measurableSet_Icc
    have hsub : A_nonpos ⊆ (fun ω ↦ (√((n : ℝ) * 1))⁻¹ * M (τ n ω) ω) ⁻¹' Set.Icc (-η) η := by
      intro ω (hω : ω 0 ≤ 0)
      simp only [Set.mem_preimage, Set.mem_Icc, τ, ite_eq_right (not_lt.mpr hω), M,
        Finset.range_zero, Finset.sum_empty, mul_zero]
      exact ⟨by linarith, hη_pos.le⟩
    linarith [measureReal_mono (μ := radProdMeasure) hsub, hmap_eq, hP_nonpos]
  let Pprob : ProbabilityMeasure (ℕ → ℝ) := ⟨radProdMeasure, inferInstance⟩
  have hMZ_div : TendstoInDistribution (fun (n : ℕ) ω ↦ M n ω / √(n : ℝ)) atTop
      (id : ℝ → ℝ) (fun _ ↦ radProdMeasure) (gaussianReal 0 1) := by
    simpa only [inv_mul_eq_div] using hMZ_inv
  exact ⟨inferInstance, inferInstance, Pprob, radShiftedFiltration, M, τ, hM_mg, hM_lp,
    hMZ_div, hsq, hτ_aem, hτ_exp, hnot_prob, hnot_clt⟩

end Witnesses

end PaperLib.ProbabilityTheory

end
