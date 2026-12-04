/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.DiscretizedReverseOU

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Early-Stopping Regularity and Relative-Stepsize Grids for Discretized Reverse-OU

This module proves $L^1$-translation modulus propagation for Gaussian reverse-OU transitions,
derives the unconditional $O(\sqrt{t_0})$ early-stopping total-variation estimate for compactly
supported $L^1$-regular distributions, defines relative step-size admissible grids
(`PaperLib.ProbabilityTheory.IsAdmissibleOUGrid`), and constructs explicit two-phase
exponential-then-linear grids (`PaperLib.ProbabilityTheory.exists_admissible_ouTimeGrid`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.ProbabilityTheory.HasL1TranslationModulus`,
  `PaperLib.ProbabilityTheory.HasL1TranslationModulus.isFiniteMeasure`,
  `PaperLib.ProbabilityTheory.hasL1TranslationModulus_bind_ouReverseStepKernel`,
  `PaperLib.ProbabilityTheory.probTvDist_ouMarginal_le_of_hasL1TranslationModulus`:
  $L^1$-translation modulus, Gaussian-mixture smoothing bound, and unconditional early-stopping
  total-variation estimate.
* `PaperLib.ProbabilityTheory.IsAdmissibleOUGrid`,
  `PaperLib.ProbabilityTheory.IsAdmissibleOUGrid.succ_le_one_add_mul`,
  `PaperLib.ProbabilityTheory.IsAdmissibleOUGrid.succ_le_two_mul`,
  `PaperLib.ProbabilityTheory.exists_admissible_ouTimeGrid`:
  relative step-size admissible time grids and two-phase exponential-then-linear schedule
  construction.

## References

* B. D. O. Anderson, *Reverse-time diffusion equation models*, Stochastic Processes and their
  Applications 12 (1982), 313–326, DOI:10.1016/0304-4149(82)90051-5.
* U. G. Haussmann and E. Pardoux, *Time Reversal of Diffusions*, The Annals of Probability 14
  (1986), 1188–1205, DOI:10.1214/aop/1176992362.
* B. Efron, *Tweedie's Formula and Selection Bias*, Journal of the American Statistical Association
  106 (2011), 1602–1614, DOI:10.1198/jasa.2011.tm11181.
-/

public section

open MeasureTheory Set Filter InformationTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

section EarlyStoppingAndGrid

private lemma map_dirac_prod_eq_es {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (x : α) (ν : Measure β) [SFinite ν] {f : α × β → γ} (hf : Measurable f) :
    ((Measure.dirac x).prod ν).map f = ν.map (fun z ↦ f (x, z)) := by
  rw [Measure.dirac_prod, Measure.map_map hf (measurable_prodMk_left)]; rfl

private lemma det_smul_one_es (ι : Type*) [Fintype ι] [DecidableEq ι] (v : ℝ) :
    (v • (1 : Matrix ι ι ℝ)).det = v ^ Fintype.card ι := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one]

private lemma inv_smul_one_of_pos_es (ι : Type*) [Fintype ι] [DecidableEq ι] {v : ℝ}
    (hv : 0 < v) : (v • (1 : Matrix ι ι ℝ))⁻¹ = v⁻¹ • (1 : Matrix ι ι ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hv.ne', one_mul, one_smul]

private lemma toEuclideanLin_smul_one_es {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ)
    (u : EuclideanSpace ℝ ι) : (c • (1 : Matrix ι ι ℝ)).toEuclideanLin u = c • u := by
  ext i; simp

private lemma multivariateGaussianPDFReal_smul_one_es {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ℝ} (hv : 0 < v) (m x : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal m (v • (1 : Matrix ι ι ℝ)) x =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (v ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(v⁻¹ * ‖x - m‖ ^ 2) / 2) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [det_smul_one_es, inv_smul_one_of_pos_es ι hv, toEuclideanLin_smul_one_es, inner_smul_right,
    real_inner_self_eq_norm_sq]

private lemma multivariateGaussianPDFReal_smul_one_le_es {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ℝ} (hv : 0 < v) (m x : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal m (v • (1 : Matrix ι ι ℝ)) x ≤
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (v ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) := by
  rw [multivariateGaussianPDFReal_smul_one_es hv]
  have hexp : Real.exp (-(v⁻¹ * ‖x - m‖ ^ 2) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
  have hpos : 0 ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      (v ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) := by positivity
  nlinarith

private lemma continuous_pdf_smul_one_es {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ℝ}
    (hv : 0 < v) :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      TauCeti.Probability.multivariateGaussianPDFReal p.1 (v • (1 : Matrix ι ι ℝ)) p.2) := by
  have heq : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      TauCeti.Probability.multivariateGaussianPDFReal p.1 (v • (1 : Matrix ι ι ℝ)) p.2) =
      fun p ↦ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        (v ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) * Real.exp (-(v⁻¹ * ‖p.2 - p.1‖ ^ 2) / 2) := by
    funext p; exact multivariateGaussianPDFReal_smul_one_es hv p.1 p.2
  rw [heq]; fun_prop

/-- $L^1$-translation regularity of a Borel measure $q_0$ on `EuclideanSpace ℝ ι`: $q_0$ admits a
nonnegative measurable integrable Lebesgue density $p_0 \in L^1(\mathrm{vol})$ satisfying
$\int |p_0(x - h) - p_0(x)|\,\mathrm{d}x \le L \|h\|$ for all shifts $h \in \mathbb{R}^\iota$. -/
def HasL1TranslationModulus {ι : Type*} [Fintype ι] (L : ℝ)
    (q₀ : Measure (EuclideanSpace ℝ ι)) : Prop :=
  0 ≤ L ∧ ∃ p₀ : EuclideanSpace ℝ ι → ℝ,
    Measurable p₀ ∧ (∀ x, 0 ≤ p₀ x) ∧ Integrable p₀ volume ∧
    q₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (p₀ x)) ∧
    ∀ h : EuclideanSpace ℝ ι, ∫ x, |p₀ (x - h) - p₀ x| ≤ L * ‖h‖

/-- Characterization of `PaperLib.ProbabilityTheory.HasL1TranslationModulus`. -/
theorem hasL1TranslationModulus_iff {ι : Type*} [Fintype ι] (L : ℝ)
    (q₀ : Measure (EuclideanSpace ℝ ι)) :
    HasL1TranslationModulus L q₀ ↔ 0 ≤ L ∧ ∃ p₀ : EuclideanSpace ℝ ι → ℝ,
      Measurable p₀ ∧ (∀ x, 0 ≤ p₀ x) ∧ Integrable p₀ volume ∧
      q₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (p₀ x)) ∧
      ∀ h : EuclideanSpace ℝ ι, ∫ x, |p₀ (x - h) - p₀ x| ≤ L * ‖h‖ := by rfl

/-- Any measure satisfying `HasL1TranslationModulus` is a finite measure. -/
theorem HasL1TranslationModulus.isFiniteMeasure {ι : Type*} [Fintype ι] {L : ℝ}
    {q₀ : Measure (EuclideanSpace ℝ ι)} (h : HasL1TranslationModulus L q₀) :
    IsFiniteMeasure q₀ := by
  obtain ⟨_, p₀, _, hp₀_nn, hp₀_int, hq₀, _⟩ := h
  refine ⟨?_⟩
  rw [hq₀, withDensity_apply _ MeasurableSet.univ]
  calc ∫⁻ x in Set.univ, ENNReal.ofReal (p₀ x)
      = ∫⁻ x, ENNReal.ofReal (p₀ x) := setLIntegral_univ _
    _ = ∫⁻ x, ‖p₀ x‖ₑ := lintegral_congr fun x ↦ (Real.eNorm_eq_ofReal (hp₀_nn x)).symm
    _ < ∞ := hp₀_int.hasFiniteIntegral

private lemma integrable_of_withDensity_prob {E : Type*} [MeasurableSpace E] {μ₀ : Measure E}
    {f : E → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hprob : IsProbabilityMeasure (μ₀.withDensity (fun x ↦ ENNReal.ofReal (f x)))) :
    Integrable f μ₀ := by
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  have hlt : ∫⁻ x, ENNReal.ofReal (f x) ∂μ₀ < ∞ := by
    simpa [withDensity_apply _ MeasurableSet.univ] using
      measure_lt_top (μ₀.withDensity (fun x ↦ ENNReal.ofReal (f x))) Set.univ
  exact (lintegral_congr_ae (ae_of_all _ fun x ↦ Real.eNorm_eq_ofReal (hf_nn x))).trans_lt hlt

private lemma integral_abs_sub_le_two_mul_probTvDist_withDensity {E : Type*} [MeasurableSpace E]
    (μ₀ : Measure E) {f g : E → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hPf : IsProbabilityMeasure (μ₀.withDensity (fun x ↦ ENNReal.ofReal (f x))))
    (hPg : IsProbabilityMeasure (μ₀.withDensity (fun x ↦ ENNReal.ofReal (g x)))) :
    ∫ x, |f x - g x| ∂μ₀ ≤
      2 * probTvDist (μ₀.withDensity (fun x ↦ ENNReal.ofReal (f x)))
        (μ₀.withDensity (fun x ↦ ENNReal.ofReal (g x))) := by
  let P₁ := μ₀.withDensity (fun x ↦ ENNReal.ofReal (f x))
  let P₂ := μ₀.withDensity (fun x ↦ ENNReal.ofReal (g x))
  let s : E → ℝ := fun x ↦ if g x ≤ f x then 1 else -1
  have hs_meas : Measurable s :=
    Measurable.ite (measurableSet_le hg_meas hf_meas) measurable_const measurable_const
  have hs_abs : ∀ x, |s x| ≤ 1 := fun x ↦ by dsimp [s]; split_ifs <;> norm_num
  have hf_int : Integrable f μ₀ := integrable_of_withDensity_prob hf_meas hf_nn hPf
  have hg_int : Integrable g μ₀ := integrable_of_withDensity_prob hg_meas hg_nn hPg
  have hfs_int : Integrable (fun x ↦ f x * s x) μ₀ := by
    simpa only [mul_comm] using hf_int.bdd_mul hs_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hs_abs x)
  have hgs_int : Integrable (fun x ↦ g x * s x) μ₀ := by
    simpa only [mul_comm] using hg_int.bdd_mul hs_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hs_abs x)
  have hI₁ : ∫ x, s x ∂P₁ = ∫ x, f x * s x ∂μ₀ := by
    rw [integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      simp [ENNReal.toReal_ofReal (hf_nn x), smul_eq_mul])
  have hI₂ : ∫ x, s x ∂P₂ = ∫ x, g x * s x ∂μ₀ := by
    rw [integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      simp [ENNReal.toReal_ofReal (hg_nn x), smul_eq_mul])
  have hpt : ∀ x, f x * s x - g x * s x = |f x - g x| := fun x ↦ by
    dsimp [s]; split_ifs with hgf
    · rw [mul_one, mul_one, abs_of_nonneg (sub_nonneg.mpr hgf)]
    · push Not at hgf
      rw [mul_neg_one, mul_neg_one, abs_of_neg (sub_neg.mpr hgf)]; ring
  have heq : ∫ x, |f x - g x| ∂μ₀ = ∫ x, s x ∂P₁ - ∫ x, s x ∂P₂ := by
    rw [hI₁, hI₂, ← integral_sub hfs_int hgs_int]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (hpt x).symm)
  have htv := abs_integral_sub_integral_le_two_mul_probTvDist P₁ P₂ hs_meas zero_le_one
    (ae_of_all _ hs_abs) (ae_of_all _ hs_abs)
  linarith [le_abs_self (∫ x, s x ∂P₁ - ∫ x, s x ∂P₂)]

private lemma abs_measureReal_sub_withDensity_le_half_integral {E : Type*} [MeasurableSpace E]
    (μ₀ : Measure E) {f g : E → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hPf : IsProbabilityMeasure (μ₀.withDensity (fun x ↦ ENNReal.ofReal (f x))))
    (hPg : IsProbabilityMeasure (μ₀.withDensity (fun x ↦ ENNReal.ofReal (g x))))
    {A : Set E} (hA : MeasurableSet A) :
    |(μ₀.withDensity (fun x ↦ ENNReal.ofReal (f x))).real A -
      (μ₀.withDensity (fun x ↦ ENNReal.ofReal (g x))).real A| ≤
      (1 / 2 : ℝ) * ∫ x, |f x - g x| ∂μ₀ := by
  let P₁ := μ₀.withDensity (fun x ↦ ENNReal.ofReal (f x))
  let P₂ := μ₀.withDensity (fun x ↦ ENNReal.ofReal (g x))
  change |P₁.real A - P₂.real A| ≤ (1 / 2 : ℝ) * ∫ x, |f x - g x| ∂μ₀
  have hf_int : Integrable f μ₀ := integrable_of_withDensity_prob hf_meas hf_nn hPf
  have hg_int : Integrable g μ₀ := integrable_of_withDensity_prob hg_meas hg_nn hPg
  have hset : ∀ {B : Set E}, MeasurableSet B →
      P₁.real B - P₂.real B = ∫ x in B, (f x - g x) ∂μ₀ := fun {B} hB ↦ by
    have h1 : P₁.real B = ∫ x in B, f x ∂μ₀ := by
      rw [measureReal_def, withDensity_apply _ hB,
        ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_of_all _ hf_nn),
        ENNReal.toReal_ofReal (setIntegral_nonneg hB fun x _ ↦ hf_nn x)]
    have h2 : P₂.real B = ∫ x in B, g x ∂μ₀ := by
      rw [measureReal_def, withDensity_apply _ hB,
        ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ hg_nn),
        ENNReal.toReal_ofReal (setIntegral_nonneg hB fun x _ ↦ hg_nn x)]
    rw [h1, h2, ← integral_sub hf_int.integrableOn hg_int.integrableOn]
  have hsum : P₁.real A + P₁.real Aᶜ = P₂.real A + P₂.real Aᶜ := by
    have hP1 : P₁.real A + P₁.real Aᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hA.compl, Set.union_compl_self, probReal_univ]
    have hP2 : P₂.real A + P₂.real Aᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hA.compl, Set.union_compl_self, probReal_univ]
    linarith
  have h1 : |P₁.real A - P₂.real A| ≤ ∫ x in A, |f x - g x| ∂μ₀ := by
    rw [hset hA]; exact (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
  have h2 : |P₁.real A - P₂.real A| ≤ ∫ x in Aᶜ, |f x - g x| ∂μ₀ := by
    have hneg : P₁.real A - P₂.real A = -(P₁.real Aᶜ - P₂.real Aᶜ) := by linarith
    rw [hneg, abs_neg, hset hA.compl]
    exact (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
  have hadd : (∫ x in A, |f x - g x| ∂μ₀) + ∫ x in Aᶜ, |f x - g x| ∂μ₀ =
      ∫ x, |f x - g x| ∂μ₀ :=
    integral_add_compl hA (hf_int.sub hg_int).norm
  linarith

private lemma probTvDist_multivariateGaussian_smul_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) {v : ℝ} (hv : 0 < v) :
    probTvDist (multivariateGaussian m₁ (v • (1 : Matrix ι ι ℝ)))
      (multivariateGaussian m₂ (v • (1 : Matrix ι ι ℝ))) ≤ ‖m₂ - m₁‖ / (2 * √v) := by
  have hS : (v • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hv
  have hkl := toReal_klDiv_multivariateGaussian_same_cov m₁ m₂ hS
  rw [inv_smul_one_of_pos_es ι hv, toEuclideanLin_smul_one_es, inner_smul_right,
    real_inner_self_eq_norm_sq] at hkl
  refine (probTvDist_le_sqrt_half_klDiv (klDiv_multivariateGaussian_ne_top hS hS)).trans ?_
  have hquot : 2⁻¹ * (v⁻¹ * ‖m₂ - m₁‖ ^ 2) / 2 = (‖m₂ - m₁‖ / (2 * √v)) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hv.le]; field_simp
  rw [hkl, hquot, Real.sqrt_sq (by positivity)]

private lemma measurable_ouReverseStepMean_es {ι : Type*} [Finite ι] (Δ : ℝ)
    {sHat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hs : Measurable sHat) :
    Measurable (ouReverseStepMean Δ sHat) := by
  have _ := Fintype.ofFinite ι
  rw [ouReverseStepMean_def]
  exact (measurable_id.const_smul (Real.exp Δ)).add (hs.const_smul (2 * (Real.exp Δ - 1)))

/-- Any probability mixture pushed through `ouReverseStepKernel` with step size $\Delta > 0$
and measurable score $\hat{s}$ has $L^1$-translation modulus $L = 1 / \sqrt{e^{2\Delta} - 1}$. -/
theorem hasL1TranslationModulus_bind_ouReverseStepKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] {Δ : ℝ} (hΔ : 0 < Δ)
    {sHat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hs : Measurable sHat) :
    HasL1TranslationModulus (1 / √(ouReverseStepVar Δ))
      (μ.bind (ouReverseStepKernel ι Δ sHat)) := by
  set v := ouReverseStepVar Δ
  have hv : 0 < v := ouReverseStepVar_pos hΔ
  let S : Matrix ι ι ℝ := v • (1 : Matrix ι ι ℝ)
  have hS : S.PosDef := Matrix.PosDef.one.smul hv
  let φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ := fun y x ↦
    TauCeti.Probability.multivariateGaussianPDFReal (ouReverseStepMean Δ sHat y) S x
  let p₀ : EuclideanSpace ℝ ι → ℝ := fun x ↦ ∫ y, φ y x ∂μ
  have hφ_meas : Measurable (Function.uncurry φ) :=
    (continuous_pdf_smul_one_es hv).measurable.comp
      (((measurable_ouReverseStepMean_es Δ hs).comp measurable_fst).prodMk measurable_snd)
  have hp₀_meas : Measurable p₀ :=
    ((hφ_meas.comp measurable_swap).stronglyMeasurable.integral_prod_right').measurable
  have hp₀_nn : ∀ x, 0 ≤ p₀ x := fun _ ↦
    integral_nonneg fun _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _
  have hφ_int_μ : ∀ x, Integrable (fun y ↦ φ y x) μ := fun x ↦ by
    refine Integrable.of_bound
      (hφ_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (v ^ Fintype.card ι) ^ (-(1 : ℝ) / 2))
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
    exact multivariateGaussianPDFReal_smul_one_le_es hv _ _
  have hbind_eq : μ.bind (ouReverseStepKernel ι Δ sHat) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (p₀ x)) := by
    ext A hA
    rw [Measure.bind_apply hA (Kernel.aemeasurable _), withDensity_apply _ hA]
    have hstep : ∀ y, ouReverseStepKernel ι Δ sHat y A =
        ∫⁻ x in A, ENNReal.ofReal (φ y x) := fun y ↦ by
      rw [ouReverseStepKernel_apply_of_measurable Δ hs y,
        TauCeti.Probability.multivariateGaussian_eq_withDensity hS, withDensity_apply _ hA]
      exact setLIntegral_congr_fun hA fun x _ ↦ by
        rw [TauCeti.Probability.multivariateGaussianPDF_def]
    simp_rw [hstep]
    rw [lintegral_lintegral_swap hφ_meas.ennreal_ofReal.aemeasurable]
    exact setLIntegral_congr_fun hA fun x _ ↦ (ofReal_integral_eq_lintegral_ofReal (hφ_int_μ x)
      (ae_of_all _ fun _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)).symm
  have hp₀_prob : IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (p₀ x))) := by
    rw [← hbind_eq]; infer_instance
  have hp₀_int : Integrable p₀ volume := integrable_of_withDensity_prob hp₀_meas hp₀_nn hp₀_prob
  refine ⟨by positivity, p₀, hp₀_meas, hp₀_nn, hp₀_int, hbind_eq, ?_⟩
  intro h
  have hshift : ∀ y x, φ y (x - h) =
      TauCeti.Probability.multivariateGaussianPDFReal (ouReverseStepMean Δ sHat y + h) S x := by
    intro y x
    simp only [φ, TauCeti.Probability.multivariateGaussianPDFReal_def]
    have hsub : x - h - ouReverseStepMean Δ sHat y = x - (ouReverseStepMean Δ sHat y + h) := by
      abel
    rw [hsub]
  have hprob_mvn : ∀ m, IsProbabilityMeasure (volume.withDensity (fun x ↦
      ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S x))) := fun m ↦ by
    have heq := TauCeti.Probability.multivariateGaussian_eq_withDensity hS m
    rw [TauCeti.Probability.multivariateGaussianPDF_def] at heq
    rw [← heq]; infer_instance
  have hdiff_int_vol : ∀ y, Integrable (fun x ↦ |φ y (x - h) - φ y x|) volume := fun y ↦ by
    have hi1 := integrable_of_withDensity_prob (μ₀ := volume)
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal
        (ouReverseStepMean Δ sHat y + h) S)
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _) (hprob_mvn _)
    have hi2 := integrable_of_withDensity_prob (μ₀ := volume)
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal
        (ouReverseStepMean Δ sHat y) S)
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _) (hprob_mvn _)
    refine (hi1.sub hi2).norm.congr (ae_of_all _ fun x ↦ ?_)
    dsimp; rw [← hshift y x]
  have hslice_le : ∀ y, ∫ x, |φ y (x - h) - φ y x| ≤ (1 / √v) * ‖h‖ := fun y ↦ by
    let m := ouReverseStepMean Δ sHat y
    have heq1 := TauCeti.Probability.multivariateGaussian_eq_withDensity hS (m + h)
    have heq2 := TauCeti.Probability.multivariateGaussian_eq_withDensity hS m
    rw [TauCeti.Probability.multivariateGaussianPDF_def] at heq1 heq2
    have h1 := integral_abs_sub_le_two_mul_probTvDist_withDensity volume
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal (m + h) S)
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S)
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg (m + h) S)
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S)
      (hprob_mvn (m + h)) (hprob_mvn m)
    rw [← heq1, ← heq2] at h1
    have h2 := probTvDist_multivariateGaussian_smul_one_le (m + h) m hv
    have hnorm : ‖m - (m + h)‖ = ‖h‖ := by simp
    rw [hnorm] at h2
    rw [integral_congr_ae (ae_of_all _ fun x ↦ by rw [hshift y x])]
    calc ∫ x, |TauCeti.Probability.multivariateGaussianPDFReal (m + h) S x -
            TauCeti.Probability.multivariateGaussianPDFReal m S x|
        ≤ 2 * (‖h‖ / (2 * √v)) := h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
      _ = (1 / √v) * ‖h‖ := by field_simp [hv.ne']
  have hprod_meas : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      |φ p.1 (p.2 - h) - φ p.1 p.2|) :=
    continuous_abs.measurable.comp
      ((hφ_meas.comp (measurable_fst.prodMk (measurable_snd.sub measurable_const))).sub hφ_meas)
  have hprod_int : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      |φ p.1 (p.2 - h) - φ p.1 p.2|) (μ.prod volume) := by
    refine ⟨hprod_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ abs_nonneg _),
      lintegral_prod _ hprod_meas.ennreal_ofReal.aemeasurable]
    have hle : ∀ y, ∫⁻ x, ENNReal.ofReal |φ y (x - h) - φ y x| ≤
        ENNReal.ofReal ((1 / √v) * ‖h‖) := fun y ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hdiff_int_vol y)
        (ae_of_all _ fun _ ↦ abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hslice_le y)
    refine (lintegral_mono hle).trans_lt ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have hpt_le : ∀ x, |p₀ (x - h) - p₀ x| ≤ ∫ y, |φ y (x - h) - φ y x| ∂μ := fun x ↦ by
    rw [(integral_sub (hφ_int_μ (x - h)) (hφ_int_μ x)).symm]
    exact (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
  calc ∫ x, |p₀ (x - h) - p₀ x|
      ≤ ∫ x, (∫ y, |φ y (x - h) - φ y x| ∂μ) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          hprod_int.integral_prod_right (ae_of_all _ hpt_le)
    _ = ∫ y, (∫ x, |φ y (x - h) - φ y x|) ∂μ := (integral_integral_swap hprod_int).symm
    _ ≤ ∫ _, ((1 / √v) * ‖h‖) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
          (integrable_const _) (ae_of_all _ hslice_le)
    _ = (1 / √v) * ‖h‖ := by simp

private lemma integral_norm_stdGaussian_le_sqrt_card (ι : Type*) [Fintype ι] :
    ∫ z : EuclideanSpace ℝ ι, ‖z‖ ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      √(Fintype.card ι : ℝ) := by
  classical
  let E := EuclideanSpace ℝ ι
  let μ := stdGaussian E
  have hmem : MemLp (id : E → E) 2 μ := IsGaussian.memLp_two_id
  have hint_norm : Integrable (fun z : E ↦ ‖z‖) μ := (hmem.integrable one_le_two).norm
  have hint_sq : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ := hmem.integrable_norm_pow two_ne_zero
  have hsq_eq : ∫ z : E, ‖z‖ ^ 2 ∂μ = (Fintype.card ι : ℝ) := by
    have hμ : μ = multivariateGaussian 0 (1 : Matrix ι ι ℝ) :=
      multivariateGaussian_zero_one.symm
    rw [hμ]
    have hpt : (fun z : E ↦ ‖z‖ ^ 2) =
        fun z ↦ ⟪z - 0, (1 : Matrix ι ι ℝ).toEuclideanLin (z - 0)⟫ := by
      funext z
      have hone := toEuclideanLin_smul_one_es (1 : ℝ) z
      rw [one_smul, one_smul] at hone
      rw [sub_zero, hone, real_inner_self_eq_norm_sq]
    rw [hpt, integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id
      Matrix.isHermitian_one 0,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one]
    simp
  set M := ∫ z : E, ‖z‖ ∂μ
  have hvar : 0 ≤ (Fintype.card ι : ℝ) - M ^ 2 := by
    have hnn : 0 ≤ ∫ z : E, (‖z‖ - M) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hlin_int : Integrable (fun z : E ↦ 2 * M * ‖z‖) μ := hint_norm.const_mul (2 * M)
    have hsub_int : Integrable (fun z : E ↦ ‖z‖ ^ 2 - 2 * M * ‖z‖) μ := hint_sq.sub hlin_int
    have hsplit : ∫ z : E, (‖z‖ - M) ^ 2 ∂μ =
        ∫ z : E, (‖z‖ ^ 2 - 2 * M * ‖z‖) ∂μ + ∫ _ : E, M ^ 2 ∂μ := by
      rw [← integral_add (f := fun z : E ↦ ‖z‖ ^ 2 - 2 * M * ‖z‖) (g := fun _ : E ↦ M ^ 2)
        hsub_int (integrable_const _)]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp; ring)
    rw [hsplit, integral_sub (f := fun z : E ↦ ‖z‖ ^ 2) (g := fun z : E ↦ 2 * M * ‖z‖)
      hint_sq hlin_int, integral_const_mul, integral_const, probReal_univ, one_smul,
      hsq_eq] at hnn
    linarith
  exact Real.le_sqrt_of_sq_le (by linarith)

private lemma map_add_right_withDensity_volume {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ≥0∞} (hf : Measurable f) (h : E) :
    (volume.withDensity f).map (fun x ↦ x + h) = volume.withDensity (fun x ↦ f (x - h)) := by
  ext A hA
  rw [Measure.map_apply (measurable_add_const h) hA,
    withDensity_apply _ (hA.preimage (measurable_add_const h)), withDensity_apply _ hA]
  have hinv : (volume : Measure E).map (fun x ↦ x + h) = volume := map_add_right_eq_self volume h
  calc ∫⁻ x₀ in (fun x ↦ x + h) ⁻¹' A, f x₀
      = ∫⁻ x₀, A.indicator (fun x ↦ f (x - h)) (x₀ + h) := by
        rw [← lintegral_indicator (hA.preimage (measurable_add_const h))]
        refine lintegral_congr fun x₀ ↦ ?_
        by_cases hx : x₀ + h ∈ A
        · have hx' : x₀ ∈ (fun x ↦ x + h) ⁻¹' A := hx
          rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx, add_sub_cancel_right]
        · have hx' : x₀ ∉ (fun x ↦ x + h) ⁻¹' A := hx
          rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
    _ = ∫⁻ x, A.indicator (fun x ↦ f (x - h)) x ∂(volume.map (fun x ↦ x + h)) :=
        (lintegral_map ((hf.comp (measurable_sub_const h)).indicator hA)
          (measurable_add_const h)).symm
    _ = ∫⁻ x in A, f (x - h) := by rw [hinv, lintegral_indicator hA]

private lemma probTvDist_le_of_forall_measurableSet {E : Type*} [MeasurableSpace E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ A : Set E, MeasurableSet A → |μ.real A - ν.real A| ≤ C) :
    probTvDist μ ν ≤ C := by
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun A ↦ ?_
  by_cases hA : MeasurableSet A
  · rw [ciSup_pos hA]; exact h A hA
  · simp [hA, hC]

/-- **Unconditional early-stopping total-variation bound**: for any probability measure $q_0$ on
`EuclideanSpace ℝ ι` supported on $\overline{B}(0, R)$ ($R \ge 0$) with $L^1$-translation modulus
$L$ and any early-stopping time $0 < t_0 \le 1 / 2$,
$d_{\mathrm{TV}}(q_0, q_{t_0}) \le \frac{R + L \sqrt{2 |\iota|}}{2} \sqrt{t_0}$. -/
theorem probTvDist_ouMarginal_le_of_hasL1TranslationModulus {ι : Type*} [Fintype ι]
    [DecidableEq ι] {q₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure q₀]
    {R L t₀ : ℝ} (hR : 0 ≤ R) (hsupp : q₀ (Metric.closedBall 0 R)ᶜ = 0)
    (hmod : HasL1TranslationModulus L q₀) (ht₀ : 0 < t₀) (ht₀_half : t₀ ≤ 1 / 2) :
    probTvDist q₀ (ouMarginal q₀ t₀) ≤
      ((R + L * √(2 * (Fintype.card ι : ℝ))) / 2) * √t₀ := by
  let E := EuclideanSpace ℝ ι
  set v := ouForwardVar t₀
  have hv_eq : v = 1 - Real.exp (-2 * t₀) := ouForwardVar_eq_of_nonneg ht₀.le
  have hv : 0 < v := ouForwardVar_pos ht₀
  set σ := √v
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv
  have hv_ge : t₀ ≤ v := by
    rw [hv_eq]
    have hmul : (2 * t₀ + 1) * Real.exp (-2 * t₀) ≤ 1 := by
      calc (2 * t₀ + 1) * Real.exp (-2 * t₀)
          ≤ Real.exp (2 * t₀) * Real.exp (-2 * t₀) :=
            mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * t₀)) (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have hv_le : v ≤ 2 * t₀ := by rw [hv_eq]; linarith [Real.add_one_le_exp (-2 * t₀)]
  have h1mexp : 1 - Real.exp (-t₀) ≤ t₀ := by linarith [Real.add_one_le_exp (-t₀)]
  let addMap : E × E → E := fun p ↦ p.1 + σ • p.2
  have hadd_meas : Measurable addMap := by dsimp [addMap]; fun_prop
  let κT : Kernel E E :=
    (Kernel.id ×ₖ
      Kernel.const E (multivariateGaussian 0 (1 : Matrix ι ι ℝ))).map addMap
  have _ : IsMarkovKernel κT := Kernel.IsMarkovKernel.map _ hadd_meas
  have hκT_apply : ∀ x₀, κT x₀ = multivariateGaussian x₀ (ouForwardCov ι t₀) := fun x₀ ↦ by
    rw [Kernel.map_apply _ hadd_meas, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      map_dirac_prod_eq_es _ _ hadd_meas]
    change (multivariateGaussian 0 (1 : Matrix ι ι ℝ)).map
        (fun z ↦ x₀ + σ • z) = _
    rw [TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one]
    simp [ouForwardCov_def, σ, v, Real.sq_sqrt hv.le]
  let qTilde : Measure E := (q₀.prod (stdGaussian E)).map addMap
  have _ : IsProbabilityMeasure qTilde :=
    ⟨by rw [Measure.map_apply hadd_meas MeasurableSet.univ]; simp⟩
  refine (probTvDist_triangle q₀ qTilde (ouMarginal q₀ t₀)).trans ?_
  have hpart1 : probTvDist q₀ qTilde ≤ (L * √(2 * (Fintype.card ι : ℝ)) / 2) * √t₀ := by
    obtain ⟨hL_nn, p₀, hp₀_meas, hp₀_nn, _, hq₀_eq, hp₀_mod⟩ := hmod
    refine probTvDist_le_of_forall_measurableSet (by positivity) fun A hA ↦ ?_
    have hslice_meas : Measurable (fun z : E ↦ (q₀.map (fun x ↦ x + σ • z)) A) := by
      have hm : Measurable (fun p : E × E ↦ p.2 + σ • p.1) := by fun_prop
      have h1 : Measurable (fun z : E ↦ ∫⁻ y : E, A.indicator 1 (y + σ • z) ∂q₀) :=
        Measurable.lintegral_prod_right' (ν := q₀) ((measurable_one.indicator hA).comp hm)
      have heq : (fun z : E ↦ ∫⁻ y : E, A.indicator 1 (y + σ • z) ∂q₀) =
          fun z ↦ (q₀.map (fun x ↦ x + σ • z)) A := by
        funext z
        rw [← lintegral_indicator_one hA,
          lintegral_map (measurable_one.indicator hA) (measurable_add_const (σ • z))]
      rwa [heq] at h1
    have hqT_real : qTilde.real A =
        ∫ z : E, (q₀.map (fun x ↦ x + σ • z)).real A ∂stdGaussian E := by
      have hqT_apply : qTilde A = ∫⁻ z : E, (q₀.map (fun x ↦ x + σ • z)) A ∂stdGaussian E := by
        rw [Measure.map_apply hadd_meas hA, Measure.prod_apply_symm (hA.preimage hadd_meas)]
        exact lintegral_congr fun z ↦ (Measure.map_apply (measurable_add_const (σ • z)) hA).symm
      rw [measureReal_def, hqT_apply, ← integral_toReal hslice_meas.aemeasurable
        (ae_of_all _ fun z ↦ measure_lt_top _ A)]
      rfl
    have hmap_int : Integrable (fun z : E ↦ (q₀.map (fun x ↦ x + σ • z)).real A)
        (stdGaussian E) := by
      refine Integrable.of_bound hslice_meas.ennreal_toReal.aestronglyMeasurable 1
        (ae_of_all _ fun z ↦ ?_)
      have _ : IsProbabilityMeasure (q₀.map (fun x ↦ x + σ • z)) :=
        ⟨by rw [Measure.map_apply (measurable_add_const _) MeasurableSet.univ]; simp⟩
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ A) (measure_ne_top _ _)).trans_eq probReal_univ
    have hpt_z : ∀ z : E, |q₀.real A - (q₀.map (fun x ↦ x + σ • z)).real A| ≤
        (L * σ / 2) * ‖z‖ := fun z ↦ by
      have hshift_eq : q₀.map (fun x ↦ x + σ • z) =
          volume.withDensity (fun x ↦ ENNReal.ofReal (p₀ (x - σ • z))) := by
        rw [hq₀_eq, map_add_right_withDensity_volume hp₀_meas.ennreal_ofReal (σ • z)]
      have hP1 : IsProbabilityMeasure
          (volume.withDensity (fun x ↦ ENNReal.ofReal (p₀ (x - σ • z)))) := by
        rw [← hshift_eq]
        exact ⟨by rw [Measure.map_apply (measurable_add_const _) MeasurableSet.univ]; simp⟩
      have hP2 : IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (p₀ x))) := by
        rw [← hq₀_eq]; infer_instance
      have habs := abs_measureReal_sub_withDensity_le_half_integral (f := fun x ↦ p₀ (x - σ • z))
        volume (hp₀_meas.comp (measurable_sub_const (σ • z))) hp₀_meas
        (fun _ ↦ hp₀_nn _) hp₀_nn hP1 hP2 hA
      rw [← hshift_eq, ← hq₀_eq, abs_sub_comm] at habs
      calc |q₀.real A - (q₀.map (fun x ↦ x + σ • z)).real A|
          ≤ (1 / 2 : ℝ) * (L * ‖σ • z‖) :=
            habs.trans (mul_le_mul_of_nonneg_left (hp₀_mod (σ • z)) (by norm_num))
        _ = (L * σ / 2) * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hσ_pos.le]; ring
    have hnorm_int : Integrable (fun z : E ↦ ‖z‖) (stdGaussian E) :=
      (IsGaussian.memLp_two_id.integrable one_le_two).norm
    have hdiff_le : |q₀.real A - qTilde.real A| ≤
        (L * σ / 2) * ∫ z : E, ‖z‖ ∂stdGaussian E := by
      have hsub : q₀.real A - qTilde.real A =
          ∫ z : E, (q₀.real A - (q₀.map (fun x ↦ x + σ • z)).real A) ∂stdGaussian E := by
        rw [hqT_real, integral_sub (integrable_const _) hmap_int, integral_const, probReal_univ,
          one_smul]
      rw [hsub]
      refine ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans ?_
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (hnorm_int.const_mul (L * σ / 2)) (ae_of_all _ fun z ↦ ?_)).trans_eq
        (integral_const_mul _ _)
      simpa [Real.norm_eq_abs] using hpt_z z
    calc |q₀.real A - qTilde.real A|
        ≤ (L * √(2 * t₀) / 2) * √(Fintype.card ι : ℝ) := by
          refine hdiff_le.trans (mul_le_mul ?_ (integral_norm_stdGaussian_le_sqrt_card ι)
            (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity))
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv_le) hL_nn) (by norm_num)
      _ = (L * √(2 * (Fintype.card ι : ℝ)) / 2) * √t₀ := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          ring
  have hpart2 : probTvDist qTilde (ouMarginal q₀ t₀) ≤ (R / 2) * √t₀ := by
    refine probTvDist_le_of_forall_measurableSet (by positivity) fun A hA ↦ ?_
    have hqT_x₀ : qTilde.real A = ∫ x₀ : E, (κT x₀).real A ∂q₀ := by
      have hqT_apply : qTilde A = ∫⁻ x₀ : E, κT x₀ A ∂q₀ := by
        rw [Measure.map_apply hadd_meas hA, Measure.prod_apply (hA.preimage hadd_meas)]
        refine lintegral_congr fun x₀ ↦ ?_
        rw [hκT_apply x₀]
        have hmap : (stdGaussian E).map (fun z ↦ x₀ + σ • z) =
            multivariateGaussian x₀ (ouForwardCov ι t₀) := by
          rw [← multivariateGaussian_zero_one,
            TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one]
          simp [ouForwardCov_def, σ, v, Real.sq_sqrt hv.le]
        rw [← hmap, Measure.map_apply (by fun_prop) hA]; rfl
      rw [measureReal_def, hqT_apply, ← integral_toReal (Kernel.measurable_coe κT hA).aemeasurable
        (ae_of_all _ fun x₀ ↦ measure_lt_top _ A)]
      rfl
    have hou_x₀ :
        (ouMarginal q₀ t₀).real A = ∫ x₀ : E, (ouForwardKernel ι t₀ x₀).real A ∂q₀ := by
      rw [ouMarginal_def, measureReal_def,
        Measure.bind_apply hA (Kernel.aemeasurable _),
        ← integral_toReal (Kernel.measurable_coe (ouForwardKernel ι t₀) hA).aemeasurable
          (ae_of_all _ fun x₀ ↦ measure_lt_top _ A)]
      rfl
    have hker_int : ∀ (κ : Kernel E E) [IsMarkovKernel κ],
        Integrable (fun x₀ : E ↦ (κ x₀).real A) q₀ := fun κ _ ↦ by
      refine Integrable.of_bound
        (Kernel.measurable_coe κ hA).ennreal_toReal.aestronglyMeasurable 1
        (ae_of_all _ fun x₀ ↦ ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ A) (measure_ne_top _ _)).trans_eq probReal_univ
    have hae_ball : ∀ᵐ x₀ ∂q₀, x₀ ∈ Metric.closedBall (0 : E) R := by rw [ae_iff]; exact hsupp
    have hae_pt : ∀ᵐ x₀ ∂q₀,
        ‖(κT x₀).real A - (ouForwardKernel ι t₀ x₀).real A‖ ≤ (R / 2) * √t₀ := by
      filter_upwards [hae_ball] with x₀ hx₀
      have hx₀_norm : ‖x₀‖ ≤ R := by simpa [dist_zero_right] using Metric.mem_closedBall.mp hx₀
      rw [Real.norm_eq_abs, hκT_apply, ouForwardKernel_apply]
      have htv : |(multivariateGaussian x₀ (ouForwardCov ι t₀)).real A -
          (multivariateGaussian (ouForwardMean t₀ x₀) (ouForwardCov ι t₀)).real A| ≤
          ‖ouForwardMean t₀ x₀ - x₀‖ / (2 * σ) := by
        refine (abs_measureReal_sub_le_probTvDist _ _ hA).trans ?_
        rw [ouForwardCov_def]
        exact probTvDist_multivariateGaussian_smul_one_le x₀ (ouForwardMean t₀ x₀) hv
      have hdiff_norm : ‖ouForwardMean t₀ x₀ - x₀‖ ≤ t₀ * R := by
        have hrew : ouForwardMean t₀ x₀ - x₀ = -(1 - Real.exp (-t₀)) • x₀ := by
          rw [ouForwardMean_apply, neg_smul, sub_smul, one_smul]; abel
        have h1m_nn : 0 ≤ 1 - Real.exp (-t₀) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
        rw [hrew, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg h1m_nn]
        exact mul_le_mul h1mexp hx₀_norm (norm_nonneg _) ht₀.le
      calc |(multivariateGaussian x₀ (ouForwardCov ι t₀)).real A -
            (multivariateGaussian (ouForwardMean t₀ x₀) (ouForwardCov ι t₀)).real A|
          ≤ (t₀ * R) / (2 * √t₀) :=
            htv.trans (div_le_div₀ (by positivity) hdiff_norm (by positivity)
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv_ge) (by norm_num)))
        _ = (R / 2) * √t₀ := by
            rw [div_eq_iff (by positivity : (2 : ℝ) * √t₀ ≠ 0)]
            calc t₀ * R = √t₀ * √t₀ * R := by rw [Real.mul_self_sqrt ht₀.le]
              _ = R / 2 * √t₀ * (2 * √t₀) := by ring
    rw [hqT_x₀, hou_x₀, ← integral_sub (hker_int κT) (hker_int (ouForwardKernel ι t₀)),
      ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le (integrable_const _) hae_pt).trans_eq (by simp)
  have hgoal : (L * √(2 * (Fintype.card ι : ℝ)) / 2) * √t₀ + (R / 2) * √t₀ =
      ((R + L * √(2 * (Fintype.card ι : ℝ))) / 2) * √t₀ := by ring
  linarith

/-- Admissible relative-stepsize time grid $0 < t_0 < t_1 < \dots < t_K$ for discretized
reverse-OU sampling with step-size ratio $\kappa > 0$ and threshold $c > 0$:
$t_{k+1} - t_k \le \kappa \min(c, t_k)$ at every discretization step $k$. -/
def IsAdmissibleOUGrid (K : ℕ) (κ c : ℝ) (t : Fin (K + 1) → ℝ) : Prop :=
  0 < κ ∧ 0 < c ∧ StrictMono t ∧ 0 < t 0 ∧
    ∀ k : Fin K, t k.succ - t k.castSucc ≤ κ * min c (t k.castSucc)

/-- Characterization of `PaperLib.ProbabilityTheory.IsAdmissibleOUGrid`. -/
theorem isAdmissibleOUGrid_iff {K : ℕ} {κ c : ℝ} {t : Fin (K + 1) → ℝ} :
    IsAdmissibleOUGrid K κ c t ↔
      0 < κ ∧ 0 < c ∧ StrictMono t ∧ 0 < t 0 ∧
        ∀ k : Fin K, t k.succ - t k.castSucc ≤ κ * min c (t k.castSucc) := by rfl

/-- Relative step-size admissibility implies $t_{k+1} \le (1 + \kappa) t_k$ at every step. -/
theorem IsAdmissibleOUGrid.succ_le_one_add_mul {K : ℕ} {κ c : ℝ} {t : Fin (K + 1) → ℝ}
    (h : IsAdmissibleOUGrid K κ c t) (k : Fin K) :
    t k.succ ≤ (1 + κ) * t k.castSucc := by
  have hk := h.2.2.2.2 k
  have hmin_le : min c (t k.castSucc) ≤ t k.castSucc := min_le_right _ _
  have hmul : κ * min c (t k.castSucc) ≤ κ * t k.castSucc :=
    mul_le_mul_of_nonneg_left hmin_le h.1.le
  linarith

/-- When $\kappa \le 1$, relative step-size admissibility implies $t_{k+1} \le 2 t_k$ at every
step. -/
theorem IsAdmissibleOUGrid.succ_le_two_mul {K : ℕ} {κ c : ℝ} {t : Fin (K + 1) → ℝ}
    (h : IsAdmissibleOUGrid K κ c t) (hκ : κ ≤ 1) (k : Fin K) :
    t k.succ ≤ 2 * t k.castSucc := by
  have ht_nn : 0 ≤ t k.castSucc := (h.2.2.2.1.trans_le (h.2.2.1.monotone (Fin.zero_le _))).le
  exact (h.succ_le_one_add_mul k).trans (by nlinarith)

private lemma exp_sub_one_le_two_mul_of_le_half {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    Real.exp r - 1 ≤ 2 * r := by
  have hneg : 1 - r ≤ Real.exp (-r) := by linarith [Real.add_one_le_exp (-r)]
  have hpos1 : 0 < 1 - r := by linarith
  have hexp_inv : Real.exp r ≤ (1 - r)⁻¹ := by
    calc Real.exp r = (Real.exp (-r))⁻¹ := by rw [Real.exp_neg, inv_inv]
      _ ≤ (1 - r)⁻¹ := inv_anti₀ hpos1 hneg
  have hfrac : (1 - r)⁻¹ - 1 = r / (1 - r) := by
    rw [inv_eq_one_div, div_sub_one hpos1.ne']; ring
  have hdiv_le : r / (1 - r) ≤ 2 * r := by
    rw [div_le_iff₀ hpos1]; nlinarith
  linarith

/-- **Existence of admissible two-phase exponential-then-linear time grids**: for any
$0 < t_0 < T$, switching threshold $c > 0$, relative step-size ratio $\kappa \in (0, 1]$, and
step budget $K \ge 2$ satisfying
$6 \max(0, \log(\min(c, T) / t_0)) + 2 \max(0, (T - \max(c, t_0)) / c) \le \kappa K$,
there exists a schedule $t : \mathrm{Fin}(K + 1) \to \mathbb{R}$ with $t(0) = t_0$, $t(K) = T$,
and `IsAdmissibleOUGrid K κ c t`. -/
theorem exists_admissible_ouTimeGrid {t₀ T c κ : ℝ} (ht₀ : 0 < t₀) (ht₀T : t₀ < T)
    (hc : 0 < c) (hκ : 0 < κ) (hκ_le : κ ≤ 1) {K : ℕ} (hK : 2 ≤ K)
    (hbudget :
      6 * max 0 (Real.log (min c T / t₀)) + 2 * max 0 ((T - max c t₀) / c) ≤ κ * (K : ℝ)) :
    ∃ t : Fin (K + 1) → ℝ,
      t 0 = t₀ ∧ t (Fin.last K) = T ∧ IsAdmissibleOUGrid K κ c t := by
  have hT_pos : 0 < T := ht₀.trans ht₀T
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlog_nn : 0 ≤ max 0 (Real.log (min c T / t₀)) := le_max_left _ _
  have hlin_nn : 0 ≤ max 0 ((T - max c t₀) / c) := le_max_left _ _
  by_cases hc_le : c ≤ t₀
  · have hmax_eq : max c t₀ = t₀ := max_eq_right hc_le
    have hlin_eq : max 0 ((T - max c t₀) / c) = (T - t₀) / c := by
      rw [hmax_eq]
      exact max_eq_right (div_nonneg (by linarith) hc.le)
    have hstep_budget : 2 * ((T - t₀) / c) ≤ κ * (K : ℝ) := by linarith
    let t : Fin (K + 1) → ℝ := fun j ↦ t₀ + (j.1 : ℝ) / (K : ℝ) * (T - t₀)
    have hdiff : ∀ k : Fin K, t k.succ - t k.castSucc = (T - t₀) / (K : ℝ) := fun k ↦ by
      dsimp [t]; push_cast; field_simp [hK_pos.ne']; ring
    have ht_zero : t 0 = t₀ := by simp [t]
    have ht_last : t (Fin.last K) = T := by
      change t₀ + (K : ℝ) / (K : ℝ) * (T - t₀) = T
      rw [div_self hK_pos.ne', one_mul]; ring
    have hmono : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
      linarith [hdiff k, div_pos (by linarith : 0 < T - t₀) hK_pos]
    refine ⟨t, ht_zero, ht_last, hκ, hc, hmono, by linarith, fun k ↦ ?_⟩
    have hcs_ge : c ≤ t k.castSucc :=
      hc_le.trans (ht_zero ▸ hmono.monotone (Fin.zero_le _))
    have hmin_eq : min c (t k.castSucc) = c := min_eq_left hcs_ge
    rw [hdiff k, hmin_eq]
    have h1 : (T - t₀) / c ≤ κ * (K : ℝ) := by linarith
    calc (T - t₀) / (K : ℝ) = ((T - t₀) / c) * c / (K : ℝ) := by field_simp [hc.ne']
      _ ≤ (κ * (K : ℝ)) * c / (K : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hc.le) hK_pos.le
      _ = κ * c := by field_simp [hK_pos.ne']
  · push Not at hc_le
    by_cases hT_le : T ≤ c
    · have hmin_eq : min c T = T := min_eq_right hT_le
      have hlog_pos : 0 < Real.log (T / t₀) := Real.log_pos ((one_lt_div ht₀).mpr ht₀T)
      have hlog_eq : max 0 (Real.log (min c T / t₀)) = Real.log (T / t₀) := by
        rw [hmin_eq]; exact max_eq_right hlog_pos.le
      have hexp_budget : 6 * Real.log (T / t₀) ≤ κ * (K : ℝ) := by linarith
      let rLog : ℝ := Real.log (T / t₀) / (K : ℝ)
      have hrLog_pos : 0 < rLog := div_pos hlog_pos hK_pos
      have htwo_rLog_le : 2 * rLog ≤ κ := by
        dsimp [rLog]
        rw [mul_div_assoc', div_le_iff₀ hK_pos]
        linarith
      have hrLog_half : rLog ≤ 1 / 2 := by linarith
      have hexp_sub : Real.exp rLog - 1 ≤ κ :=
        (exp_sub_one_le_two_mul_of_le_half hrLog_pos.le hrLog_half).trans htwo_rLog_le
      let t : Fin (K + 1) → ℝ := fun j ↦ t₀ * Real.exp ((j.1 : ℝ) * rLog)
      have ht_zero : t 0 = t₀ := by simp [t]
      have ht_last : t (Fin.last K) = T := by
        change t₀ * Real.exp ((K : ℝ) * rLog) = T
        dsimp [rLog]
        rw [mul_div_cancel₀ _ hK_pos.ne', Real.exp_log (div_pos hT_pos ht₀),
          mul_div_cancel₀ _ ht₀.ne']
      have hsucc : ∀ k : Fin K, t k.succ = t k.castSucc * Real.exp rLog := fun k ↦ by
        dsimp [t]; push_cast
        rw [add_mul, one_mul, Real.exp_add, mul_assoc]
      have hmono : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
        rw [hsucc k]
        have hpos_k : 0 < t k.castSucc := by dsimp [t]; positivity
        exact lt_mul_of_one_lt_right hpos_k (Real.one_lt_exp_iff.mpr hrLog_pos)
      refine ⟨t, ht_zero, ht_last, hκ, hc, hmono, by linarith, fun k ↦ ?_⟩
      have hle_c : t k.castSucc ≤ c :=
        ((hmono.monotone (Fin.le_last k.castSucc)).trans_eq ht_last).trans hT_le
      have hmin_k : min c (t k.castSucc) = t k.castSucc := min_eq_right hle_c
      have hpos_k : 0 ≤ t k.castSucc := by dsimp [t]; positivity
      rw [hsucc k, hmin_k]
      calc t k.castSucc * Real.exp rLog - t k.castSucc
          = (Real.exp rLog - 1) * t k.castSucc := by ring
        _ ≤ κ * t k.castSucc := mul_le_mul_of_nonneg_right hexp_sub hpos_k
    · push Not at hT_le
      have hmin_eq : min c T = c := min_eq_left hT_le.le
      have hmax_eq : max c t₀ = c := max_eq_left hc_le.le
      have hlog_pos : 0 < Real.log (c / t₀) := Real.log_pos ((one_lt_div ht₀).mpr hc_le)
      have hlin_pos : 0 < (T - c) / c := div_pos (by linarith) hc
      have hlog_eq : max 0 (Real.log (min c T / t₀)) = Real.log (c / t₀) := by
        rw [hmin_eq]; exact max_eq_right hlog_pos.le
      have hlin_eq : max 0 ((T - max c t₀) / c) = (T - c) / c := by
        rw [hmax_eq]; exact max_eq_right hlin_pos.le
      have hbudget' : 6 * Real.log (c / t₀) + 2 * ((T - c) / c) ≤ κ * (K : ℝ) := by
        linarith
      let M₁ : ℕ := K / 2
      let M₂ : ℕ := K - M₁
      have hM₁_pos_nat : 0 < M₁ := by dsimp [M₁]; omega
      have hM₂_pos_nat : 0 < M₂ := by dsimp [M₂, M₁]; omega
      have hK_le_3M₁ : (K : ℝ) ≤ 3 * (M₁ : ℝ) := by
        exact_mod_cast (by dsimp [M₁]; omega : K ≤ 3 * M₁)
      have hK_le_2M₂ : (K : ℝ) ≤ 2 * (M₂ : ℝ) := by
        exact_mod_cast (by dsimp [M₂, M₁]; omega : K ≤ 2 * M₂)
      have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁_pos_nat
      have hM₂_pos : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast hM₂_pos_nat
      let rLog : ℝ := Real.log (c / t₀) / (M₁ : ℝ)
      have hrLog_pos : 0 < rLog := div_pos hlog_pos hM₁_pos
      have htwo_rLog_le : 2 * rLog ≤ κ := by
        have h6 : 6 * Real.log (c / t₀) ≤ κ * (K : ℝ) := by linarith
        dsimp [rLog]
        rw [mul_div_assoc', div_le_iff₀ hM₁_pos]
        have h3M₁_pos : 0 ≤ 3 * (M₁ : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hK_le_3M₁ hκ.le]
      have hrLog_half : rLog ≤ 1 / 2 := by linarith
      have hexp_sub : Real.exp rLog - 1 ≤ κ :=
        (exp_sub_one_le_two_mul_of_le_half hrLog_pos.le hrLog_half).trans htwo_rLog_le
      have hlin_step_le : (T - c) / (M₂ : ℝ) ≤ κ * c := by
        have h2 : 2 * ((T - c) / c) ≤ κ * (K : ℝ) := by linarith
        rw [div_le_iff₀ hM₂_pos]
        have h1 : 2 * (T - c) ≤ κ * (K : ℝ) * c := by
          have := mul_le_mul_of_nonneg_right h2 hc.le
          have hcancel : 2 * ((T - c) / c) * c = 2 * (T - c) := by field_simp [hc.ne']
          linarith
        nlinarith [mul_le_mul_of_nonneg_left hK_le_2M₂ (mul_nonneg hκ.le hc.le)]
      let tAux : ℕ → ℝ := fun n ↦
        if n ≤ M₁ then t₀ * Real.exp ((n : ℝ) * rLog)
        else c + ((n - M₁ : ℕ) : ℝ) / (M₂ : ℝ) * (T - c)
      let t : Fin (K + 1) → ℝ := fun j ↦ tAux j.1
      have ht_M₁ : t₀ * Real.exp ((M₁ : ℝ) * rLog) = c := by
        dsimp [rLog]
        rw [mul_div_cancel₀ _ hM₁_pos.ne', Real.exp_log (by positivity), mul_div_cancel₀ _ ht₀.ne']
      have hphase2 : ∀ n : ℕ, M₁ ≤ n →
          tAux n = c + ((n - M₁ : ℕ) : ℝ) / (M₂ : ℝ) * (T - c) := by
        intro n hn; dsimp [tAux]; split_ifs with hle
        · have heq : n = M₁ := le_antisymm hle hn; subst heq; simp [ht_M₁]
        · rfl
      have hprops : ∀ k : Fin K,
          t k.castSucc < t k.succ ∧
            t k.succ - t k.castSucc ≤ κ * min c (t k.castSucc) := by
        intro k
        change tAux k.1 < tAux (k.1 + 1) ∧ tAux (k.1 + 1) - tAux k.1 ≤ κ * min c (tAux k.1)
        by_cases hk : k.1 + 1 ≤ M₁
        · have hk0 : k.1 ≤ M₁ := by omega
          have hcs : tAux k.1 = t₀ * Real.exp ((k.1 : ℝ) * rLog) := by
            dsimp [tAux]; exact ite_eq_left_iff.mpr fun h ↦ absurd hk0 h
          have hsu : tAux (k.1 + 1) = tAux k.1 * Real.exp rLog := by
            have h1 : tAux (k.1 + 1) = t₀ * Real.exp (((k.1 + 1 : ℕ) : ℝ) * rLog) := by
              dsimp [tAux]; exact ite_eq_left_iff.mpr fun h ↦ absurd hk h
            rw [h1, hcs, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.exp_add, mul_assoc]
          have hcs_pos : 0 < tAux k.1 := by rw [hcs]; positivity
          have hcs_le_c : tAux k.1 ≤ c := by
            rw [hcs, ← ht_M₁]
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_right (by exact_mod_cast hk0) hrLog_pos.le))
              ht₀.le
          have hmin_eq : min c (tAux k.1) = tAux k.1 := min_eq_right hcs_le_c
          have hdiff_eq : tAux (k.1 + 1) - tAux k.1 = (Real.exp rLog - 1) * tAux k.1 := by
            rw [hsu]; ring
          refine ⟨by
            rw [hsu]; exact lt_mul_of_one_lt_right hcs_pos (Real.one_lt_exp_iff.mpr hrLog_pos),
            ?_⟩
          rw [hdiff_eq, hmin_eq]
          exact mul_le_mul_of_nonneg_right hexp_sub hcs_pos.le
        · have hk_ge : M₁ ≤ k.1 := by omega
          have hcs := hphase2 k.1 hk_ge
          have hsu := hphase2 (k.1 + 1) (by omega)
          have hdiff : tAux (k.1 + 1) - tAux k.1 = (T - c) / (M₂ : ℝ) := by
            rw [hsu, hcs, Nat.succ_sub hk_ge, Nat.cast_succ]
            field_simp [hM₂_pos.ne']; ring
          have hcs_ge : c ≤ tAux k.1 := by
            rw [hcs]; linarith [mul_nonneg (div_nonneg (Nat.cast_nonneg (k.1 - M₁)) hM₂_pos.le)
              (by linarith : 0 ≤ T - c)]
          have hmin_eq : min c (tAux k.1) = c := min_eq_left hcs_ge
          refine ⟨by linarith [div_pos (by linarith : 0 < T - c) hM₂_pos], ?_⟩
          rw [hdiff, hmin_eq]
          exact hlin_step_le
      have ht_zero : t 0 = t₀ := by change tAux 0 = t₀; simp [tAux]
      have ht_last : t (Fin.last K) = T := by
        change tAux K = T
        rw [hphase2 K (by omega), show K - M₁ = M₂ from rfl, div_self hM₂_pos.ne', one_mul]
        ring
      exact ⟨t, ht_zero, ht_last, hκ, hc,
        Fin.strictMono_iff_lt_succ.mpr fun k ↦ (hprops k).1, by linarith, fun k ↦ (hprops k).2⟩

/-! ### Non-vacuity and sharpness checks -/

-- Non-finite Lebesgue measure cannot have an `L^1`-translation modulus.
example : ¬ HasL1TranslationModulus 0 (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
  intro h
  have hfin := h.isFiniteMeasure
  have htop : (volume : Measure (EuclideanSpace ℝ (Fin 1))) Set.univ = ∞ := by simp
  exact absurd htop hfin.measure_univ_lt_top.ne

-- Unconditional reverse-step smoothing provides an inhabitant of `HasL1TranslationModulus`.
example : HasL1TranslationModulus (1 / √(ouReverseStepVar 1))
    ((stdGaussian (EuclideanSpace ℝ (Fin 1))).bind (ouReverseStepKernel (Fin 1) 1 id)) :=
  hasL1TranslationModulus_bind_ouReverseStepKernel zero_lt_one measurable_id

end EarlyStoppingAndGrid

end PaperLib.ProbabilityTheory
